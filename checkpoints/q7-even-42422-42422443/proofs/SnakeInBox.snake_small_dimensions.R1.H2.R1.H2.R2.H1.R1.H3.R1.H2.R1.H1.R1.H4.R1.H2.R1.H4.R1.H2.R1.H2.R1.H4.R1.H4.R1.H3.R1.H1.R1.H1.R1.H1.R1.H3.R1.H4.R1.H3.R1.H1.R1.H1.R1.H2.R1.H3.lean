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
private def s32972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 9445624786226239815748) (lf 57349)) (node (lf 99517413531813) (lf 1117010364661170262) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 9150539916047970631720) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132507057823917) (lf 9445363544462503018504) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1188972293469052934) (lf 3457393) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315234829) (lf 95668786282536) (lf 7315234829) (lf 7315234829)) (node (lf 11953940565910645915652) (lf 954873084648259642) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056371) (lf 7305604284502109274124) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 17046790270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124835161333678124) (lf 131955623329876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272597) (lf 1112496869227397128) (lf 6510272597) (lf 6510272597)) (node (lf 8389500989) (lf 7305703364793423233038) (lf 8389500989) (lf 8389500989))) (node (node (lf 88521357615255) (lf 837764098019508268) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 7084387479601361141788) (lf 12416622745) (lf 12416622745)) (node (lf 15772442787) (lf 1062947929088426016) (lf 15772442787) (lf 15772442787)) (node (lf 141304224686273) (lf 8781442900588476366880) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 8264952087519248678956) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567638062) (lf 8781343808202534502408) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 9150666030031676768320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980582645) (lf 90169349013516) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780617) (lf 756690508633669660) (lf 10805780617) (lf 10805780617)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 2056411) (lf 1112477078286237708) (lf 2056411) (lf 2056411)) (node (lf 14093889002893577470062) (lf 8781713106670514438158) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 1318945) (lf 1080959577409585198) (lf 1318945) (lf 1318945)) (node (lf 138001528627387) (lf 8412670146501176623132) (lf 138001528627387) (lf 138001528627387)) (node (lf 1099008066820260036) (lf 12013928496) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 130852622024736) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218145800) (lf 117657945423896) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268019740704) (lf 9298113870836938735660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856946225) (lf 7231916385199915925512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 131953073193006) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9298276022413756923988) (lf 1925339) (lf 1925339)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 1080949681804935196) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16443220149) (lf 6420223628153316507676) (lf 16443220149) (lf 16443220149)) (node (lf 17114603739) (lf 1112519959240359948) (lf 17114603739) (lf 17114603739)) (node (lf 70927023808625) (lf 96767358402586) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 106113677910169) (lf 1144021520219095098) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 9150666010240467468316) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720617126) (lf 16577495108) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260687) (lf 9445615761434799013924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3539301) (lf 4764852231) (lf 4764852231)) (node (lf 7181131821) (lf 123155772080156) (lf 7181131821) (lf 7181131821)) (node (lf 7121298999747529801888) (lf 9150422825756193669166) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153054011731837104) (lf 8781541966586139164680) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537345157) (lf 1638595) (lf 10537345157) (lf 10537345157)) (node (lf 1071961176731410574) (lf 13423345728) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 806221308240166920) (lf 14698602707) (lf 14698602707)) (node (lf 16980598971) (lf 6493947546356924235790) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638235) (lf 878297596123529256) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 8264916049926136627228) (lf 2023591) (lf 2023591)) (node (lf 794657) (lf 1112485875318915098) (lf 794657) (lf 794657)) (node (lf 116061638510497148659695712) (lf 130852219371546) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 11208532131) (lf 116561655914580) (lf 11208532131) (lf 11208532131)) (node (lf 103916399599773) (lf 7822203205952626606120) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930661) (lf 17181335680) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 8707755012281399296048) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 9445795923012080205892) (lf 286727)) (node (lf 125906229436549) (lf 1080987068958376032) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 9298239969427482083368) (lf 4362592287) (lf 4362592287)) (node (lf 1080994218402152620) (lf 6936615357632695353352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 92919001325701) (lf 3473779) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 13423149096) (lf 33538393350157) (lf 33538393350157)) (node (lf 954873085387358340) (lf 9150539925943575281722) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224480056518695862450) (lf 9445426597056309575692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 864774700667502616) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 138552827412566) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272537) (lf 9127780360) (lf 6510272537) (lf 6510272537)) (node (lf 139105067180221) (lf 7231970431693979353102) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357582479) (lf 1008913530458210348) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 8264979100320919928860) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918533) (lf 1153057305031344160) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303956119745) (lf 103364830920736) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1144046259834699888) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 7084387488397454164012) (lf 17114325167) (lf 17114325167)) (node (lf 132507192058031) (lf 6936696422425988169736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147337511141389) (lf 3359103) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812884109) (lf 123156845821996) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512009) (lf 9372062987713613070400) (lf 13490512009) (lf 13490512009)) (node (lf 16980549861) (lf 6936768482219049484300) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 837755301926486044) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 7822194189957278826520) (lf 417811) (lf 417811)) (node (lf 8389353557) (lf 846775145632071692) (lf 8389353557) (lf 8389353557)) (node (lf 141304358985967) (lf 6493974574551758274586) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293663) (lf 1144021519413788718) (lf 53330676293663) (lf 53330676293663)) (node (lf 9224227824150620029082) (lf 8855401011470265925660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 1112519961656279088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260681) (lf 9445804910420125663264) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 136349643374616) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691323553) (lf 9298167914032467279916) (lf 106115691323553) (lf 106115691323553)) (node (lf 13577380161132323242032) (lf 8781442887394336833544) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 783713206178758790) (lf 11543863340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 9298185957018279116896) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477940) (lf 9445615748240659480588) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 18143888236557) (lf 1134992877333479452) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 7895963154052764991516) (lf 1515699) (lf 1515699)) (node (lf 17114603679) (lf 806241099852414990) (lf 17114603679) (lf 17114603679)) (node (lf 70927023743041) (lf 7231970438291049119770) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123705863938201) (lf 963877535526600768) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 9372062967922403770396) (lf 68723839311925) (lf 68723839311925)) (node (lf 893035) (lf 1153029268759904324) (lf 893035) (lf 893035)) (node (lf 3162395) (lf 140748495257636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354530) (lf 138548935098396) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 9445602264933327044768) (lf 9298023799943902789678) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 111830139851395718072385586) (lf 140746616209416) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295441541) (lf 14362894422) (lf 14295441541) (lf 14295441541)) (node (lf 26941189365801) (lf 131954281152576) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 693629112828510216) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 84671925010446) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813389) (lf 109964250382376) (lf 10805813389) (lf 10805813389)) (node (lf 4362543157) (lf 9150359765465805717532) (lf 4362543157) (lf 4362543157)) (node (lf 1843361) (lf 1062947928685772826) (lf 1843361) (lf 1843361)) (node (lf 141304359002337) (lf 9445804907121590779930) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 136352865214584) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 9371729708147047514152) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788193594314408036) (lf 1153057310131617900) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 140749300564016) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3473719) (lf 140750776959046) (lf 548899)) (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 900815594528817196) (lf 8523341883) (lf 8523341883)) (node (lf 1957999) (lf 8781289765007005958152) (lf 1957999) (lf 1957999))) (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723173) (lf 125355600674856) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 8121131093) (lf 7231844329804901122060) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 138553766936676) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 1071955126732570632) (lf 8120868889) (lf 8120868889)) (node (lf 139104664527037) (lf 7305793436785970806798) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 1080971124496269356) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 9297996768450533867548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 13134604253569890156580) (lf 12013830180) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 9482770506747171569856) (lf 107762877497376) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1144050657881211000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 9150449846254446313516) (lf 35738221944865) (lf 35738221944865)) (node (lf 140203773452463) (lf 9445453616455050592264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 94567463469188) (lf 3473791) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877965025420) (lf 138550008840236) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 745551) (lf 1144052857240010876) (lf 745551) (lf 745551)) (node (lf 16443547829) (lf 8707655913298387664908) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 954848892238331932) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 8389402653) (lf 1112497969007476748) (lf 8389402653) (lf 8389402653)) (node (lf 17114816751) (lf 8781370839695903424538) (lf 17114816751) (lf 17114816751))) (node (node (lf 10625756950164884652056) (lf 1080971125033140276) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 9150593952646429409308) (lf 35738222026805) (lf 35738222026805)) (node (lf 61029808136231) (lf 882808893070671932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195149) (lf 8707655926492527198244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 94568469331996) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 9298276000423524368428) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194349) (lf 8781496930589865377800) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237139) (lf 13087653934) (lf 1237139) (lf 1237139)) (node (lf 105015240155279) (lf 138550545711156) (lf 105015240155279) (lf 105015240155279)) (node (lf 16107962568) (lf 9298276029010826690656) (lf 16107962568) (lf 16107962568)) (node (lf 140754200477880) (lf 9445624755439914237964) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1946378253) (lf 864777999202385950) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 9297915703657241051164) (lf 2023609) (lf 2023609)) (node (lf 17114521759) (lf 12013649934) (lf 17114521759) (lf 17114521759)) (node (lf 70926889590849) (lf 7305793443383040573466) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008894837821505688) (lf 1035935129564659776) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 33538661785629) (lf 6420241649148895789096) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 13288529990) (lf 16040960235) (lf 16040960235)) (node (lf 3293467) (lf 103365904662576) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 4094042157) (lf 95668115193886) (lf 4094042157) (lf 4094042157)) (node (lf 1614019) (lf 9150620984139798331438) (lf 1614019) (lf 1614019)) (node (lf 2007251) (lf 7231763265011608305676) (lf 2007251) (lf 2007251))) (node (node (lf 954848893111255172) (lf 15302418532) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62125695688745) (lf 15034024032) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416773) (lf 806234502379896840) (lf 16443416773) (lf 16443416773)) (node (lf 70926889607277) (lf 7231844330904412749838) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 846764701413228684) (lf 1080956278874701864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362543145) (lf 7084333436405832597532) (lf 4362543145) (lf 4362543145)) (node (lf 6778806307) (lf 1112492472791433248) (lf 6778806307) (lf 6778806307)) (node (lf 141304358969537) (lf 90170691190816) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528894341157) (lf 1008922874092453972) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 7822284270745919422504) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429788193594314358828) (lf 5903588682303826657288) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309867) (lf 8781532987974186729532) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 130857722298476) (lf 1204357)) (node (lf 3154452519) (lf 1135032463510175844) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 9297942734051098345516) (lf 12953575611) (lf 12953575611)) (node (lf 61030076833839) (lf 6936669400828223897608) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318390243469) (lf 139649252048936) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 8855446067257749012544) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389566517) (lf 9445453618654073847820) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 1116976279800709144) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328744) (lf 138554572243056) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 806222408020246540) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 108861181181966) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12819095707) (lf 1144021519279570988) (lf 12819095707) (lf 12819095707)) (node (lf 4228341787) (lf 9298023790048298139676) (lf 4228341787) (lf 4228341787)) (node (lf 134706081079493) (lf 1112518861339328548) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162371) (lf 108862389141536) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 8265096202707324796972) (lf 70922862469153) (lf 70922862469153)) (node (lf 1144046262788341934) (lf 7305649318299359805448) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1216014782356905990) (lf 10201686040) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288719375) (lf 105564793733166) (lf 3288719375) (lf 3288719375)) (node (lf 876635) (lf 9298194957620464107604) (lf 876635) (lf 876635)) (node (lf 974951) (lf 7305757406889440149516) (lf 974951) (lf 974951))) (node (node (lf 102815008776339) (lf 1008892087766876188) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685090997) (lf 9298113859841822457880) (lf 12685090997) (lf 12685090997)) (node (lf 1567320846489042972) (lf 16577036300) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 70927023841401) (lf 90170288537626) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516209176) (lf 109964250529850) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504365) (lf 9371972895929856196636) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407143297191) (lf 891820490371940420) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 8707709969688055742500) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 105563585773596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115288670369) (lf 7084360467899201519662) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175194289) (lf 8781532959386884407304) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147957907) (lf 13087752250) (lf 12147957907) (lf 12147957907)) (node (lf 131404458745999) (lf 123157785346106) (lf 131404458745999) (lf 131404458745999)) (node (lf 16107962568) (lf 9372063014101892137072) (lf 16107962568) (lf 16107962568)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093911069) (lf 1134993976845107230) (lf 4093911069) (lf 4093911069)) (node (lf 1564839) (lf 6862963500321660567580) (lf 1564839) (lf 1564839)) (node (lf 139653010866334) (lf 1153019920428040206) (lf 139653010866334) (lf 139653010866334)) (node (lf 70926621089889) (lf 9445615755937240875034) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1335331) (lf 1135012668542779456) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 9150359772062875484200) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846282987) (lf 15839158380) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 107763951239216) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020201997) (lf 123155906297886) (lf 3020201997) (lf 3020201997)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519273092) (lf 16644137080) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 62126769446957) (lf 17047289982) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839052823) (lf 846775145363636232) (lf 5839052823) (lf 5839052823)) (node (lf 70926889492541) (lf 6936714440123032567822) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 34636831121435) (lf 1144021519011135528) (lf 34636831121435) (lf 34636831121435)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 10737836064) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 7231916398394055458848) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 95119098552483) (lf 1135023667417153620) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 9298023796645367906344) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104127639781) (lf 7305541231908302716936) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211569) (lf 140750105870396) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 129755526299716) (lf 155653)) (node (lf 125905692598437) (lf 1117010368419266646) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 139104396091565) (lf 5682236760618164142088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188972293469052932) (lf 3482023) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 98967321215016) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 1135017069743407162) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859795) (lf 84671790792716) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 17047249022) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333661736) (lf 138552693194836) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885333) (lf 891811141637423112) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658419772) (lf 96766553096206) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615247) (lf 878304193461829676) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 900822190524940316) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 1112518861070893088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224555201) (lf 9445525687243228184608) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1144040762276560998) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 9150395803058917769260) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735787) (lf 9445426594857286320136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 13423181868) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 9298239982621621616704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712114405) (lf 8707601870102859120652) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 878294296783290396) (lf 12416458905) (lf 12416458905)) (node (lf 434227) (lf 6862891440528599253016) (lf 434227) (lf 434227)) (node (lf 1794203) (lf 806234502648332300) (lf 1794203) (lf 1794203)) (node (lf 115457138711704186634747966) (lf 9445795893325266255886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342749213) (lf 1080971124630487086) (lf 35736342749213) (lf 35736342749213)) (node (lf 138001394393243) (lf 8855392004271011168284) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260004) (lf 16577331248) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 140748226822176) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 123155503644696) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115691421873) (lf 9371900847131911159852) (lf 106115691421873) (lf 106115691421873)) (node (lf 70926084202545) (lf 7305703361494888349704) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86871016292486) (lf 10604339230) (lf 86871016292486) (lf 86871016292486)) (node (lf 3154436111) (lf 136351119769646) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 9372062998708729348180) (lf 1794187) (lf 1794187)) (node (lf 2023639) (lf 107761535320076) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 15101288607) (lf 1153019920293822476) (lf 15101288607) (lf 15101288607)) (node (lf 70927023808609) (lf 8707655920994969059354) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863954585) (lf 109964250579008) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 9298239962830412316700) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870067985174806694) (lf 1062957276212330564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293455) (lf 108862657576996) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3359079) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577880981538) (lf 125354795368476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9445602264933595545776) (lf 9297996778346138517550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007733) (lf 9445624753240890982408) (lf 1007733) (lf 1007733))) (node (node (lf 12147990681) (lf 14228217940) (lf 12147990681) (lf 12147990681)) (node (lf 8781505959783715618958) (lf 116561118134336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1112466082901360648) (lf 14430134419) (lf 14430134419)) (node (lf 17114816747) (lf 6936669404126758780942) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 878300894658461736) (lf 10537361549) (lf 10537361549)) (node (lf 2023575) (lf 8412490002516081475612) (lf 2023575) (lf 2023575)) (node (lf 8657838113) (lf 882803943590625306) (lf 8657838113) (lf 8657838113)) (node (lf 116061638501487749844697152) (lf 140747824168986) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021037) (lf 8264925063722461151272) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129722662957) (lf 17181892736) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309861) (lf 8781541988576371720240) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 9445804930211334963268) (lf 548871)) (node (lf 6641602578041397330052) (lf 1117015862219309152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 9298275998224501112872) (lf 8523358271) (lf 8523358271)) (node (lf 1135039063399415980) (lf 7231763262812585050120) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 116559507521576) (lf 59927477755949) (lf 59927477755949)) (node (lf 1026930679425286276) (lf 9298113878533520130106) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007157) (lf 6051252709085342334988) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 109964250251288) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 16577003528) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719085) (lf 7305757407988951777294) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014166282383) (lf 1026927928967725100) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 8412553052910864777244) (lf 12416524441) (lf 12416524441)) (node (lf 59930162274341) (lf 1112485875990003748) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303419248833) (lf 8707709967489032486944) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 1135043454868357240) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 7822257251347178405932) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735727) (lf 7305631303900850290696) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1206988891270258692) (lf 3383707) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 846773498580074636) (lf 125355869110316) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 1080980472224153684) (lf 13490495625) (lf 13490495625)) (node (lf 16980549845) (lf 7231916387398939181068) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 864776899690758172) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482931) (lf 8264916047727113371672) (lf 1482931) (lf 1482931)) (node (lf 8389353501) (lf 1112492471449255948) (lf 8389353501) (lf 8389353501)) (node (lf 17249067259) (lf 6936696432321592819738) (lf 17249067259) (lf 17249067259))) (node (node (lf 35736342732825) (lf 878307492533633076) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126003273486450842) (lf 9150548916650155622428) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008066820014244) (lf 1153018270220443696) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293449) (lf 7231916400593078714404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 8486529189186280128556) (lf 141300197744817) (lf 141300197744817)) (node (lf 1657386792662171696) (lf 7231970428395444469768) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 13423247412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 9150666047623862812768) (lf 5302181903) (lf 5302181903)) (node (lf 1153058410315284664) (lf 108861046964236) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477275) (lf 1135014318951071772) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 8412471988117571960860) (lf 1564857) (lf 1564857)) (node (lf 17114554583) (lf 846775145766289422) (lf 17114554583) (lf 17114554583)) (node (lf 70927023611969) (lf 103364428267546) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454621) (lf 1008911878976176192) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221912093) (lf 9372080982320913285148) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449960547) (lf 1153057307447263300) (lf 7449960547) (lf 7449960547)) (node (lf 3195163) (lf 9445795905419894161444) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966965370914) (lf 139648446742556) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 9445602263833815416992) (lf 9150539919346505515054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023669) (lf 8781713103371979554824) (lf 2023669) (lf 2023669))) (node (node (lf 14295670937) (lf 15033524320) (lf 14295670937) (lf 14295670937)) (node (lf 35737416622125) (lf 136352327729216) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933445) (lf 806229004821676040) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 6051252710184853962766) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684894365) (lf 1008913530189774888) (lf 12684894365) (lf 12684894365)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 17248821409) (lf 1071955127940530202) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002305) (lf 6493992592248802672672) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078370853) (lf 138551888470140) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 7822257249148155150376) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429734148749317144620) (lf 1153057310265835630) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195179) (lf 8781713125362212110384) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 8781713137456840015942) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 1144037459983581280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7895990184446622285868) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574823) (lf 9445372551661757775880) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 131952670539816) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736550504854511682) (lf 9372080998813587701818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121131061) (lf 87970325725196) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1008889888743620632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 136354877866086) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967193) (lf 1112519958971924488) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609606975724) (lf 107761669537806) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671579287) (lf 1116999921515298860) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 130307497681093) (lf 11006828580) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506746634698944) (lf 8707745996286051516448) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144052853146370172) (lf 1384489) (lf 1384489)) (node (lf 70922862567473) (lf 9298023798844391161900) (lf 70922862567473) (lf 70922862567473)) (node (lf 1144046262788374758) (lf 6493992579054663139336) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 94568470126730) (lf 3539327) (lf 94568470126730) (lf 94568470126730)) (node (lf 1062952877763625100) (lf 139649520484396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876623) (lf 8412724220483030745172) (lf 876623) (lf 876623)) (node (lf 16443416757) (lf 8781442889593360089100) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 954870333855924252) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389304349) (lf 9395658764) (lf 8389304349) (lf 8389304349)) (node (lf 17114718399) (lf 9445453626350655242266) (lf 17114718399) (lf 17114718399))) (node (node (lf 87046201075363972919820312) (lf 1116999922052169780) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738222026797) (lf 9298167905236374257692) (lf 35738222026797) (lf 35738222026797)) (node (lf 13208400242012121219110) (lf 12617932860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244301) (lf 8781442902787499622436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3244381) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 95667980976156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557105825) (lf 9372062976718496792620) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192107185) (lf 7305793433487435923464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 12080734260) (lf 1269907) (lf 1269907)) (node (lf 131404458762415) (lf 105565599039546) (lf 131404458762415) (lf 131404458762415)) (node (lf 1835208) (lf 9372063005305799114848) (lf 1835208) (lf 1835208)) (node (lf 2056315) (lf 129751768203276) (lf 2056315) (lf 2056315))) (node (node (lf 4093878299) (lf 1008893187278503966) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 9371702679952213475356) (lf 1564851) (lf 1564851)) (node (lf 139653010899158) (lf 9530433550) (lf 139653010899158) (lf 139653010899158)) (node (lf 70926889525345) (lf 107762474844186) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1008911880453079196) (lf 1080971125838446656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570810925) (lf 900814494748737576) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726115) (lf 16577511494) (lf 15906726115) (lf 15906726115)) (node (lf 3326235) (lf 8707709976285125509168) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 3288702989) (lf 102265185058846) (lf 3288702989) (lf 3288702989)) (node (lf 1630403) (lf 9298194936729743179822) (lf 1630403) (lf 1630403)) (node (lf 2007219) (lf 78074720927756) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519273106) (lf 15436636262) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 62126769446959) (lf 15436677222) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497220) (lf 1112479277041090568) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727732019261) (lf 87970459942926) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 8412499009715336232988) (lf 4362543129) (lf 4362543129)) (node (lf 7181492323) (lf 882803943993278496) (lf 7181492323) (lf 7181492323)) (node (lf 141304358904033) (lf 8707601881097975398432) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88253503491431971867082756) (lf 1008922877850550356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 7896071247040891846696) (lf 139100905971885) (lf 139100905971885)) (node (lf 132507057873125) (lf 6051162634893771505672) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326251) (lf 108864268189756) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 140753327095916) (lf 1335429)) (node (lf 6912548903) (lf 1144039662764933220) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 9371729710346070769708) (lf 12953575599) (lf 12953575599)) (node (lf 69826438291503) (lf 7231817306008113594376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 900812294652502148) (lf 3219847) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577765) (lf 95669054717996) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007083520135) (lf 9150593972437638709312) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564565) (lf 6493992581253686394892) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797321) (lf 1116999920173121560) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880044) (lf 139654083887216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 745499) (lf 806229005090111500) (lf 745499) (lf 745499)) (node (lf 1139548161054703804) (lf 129751902421006) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671546511) (lf 878304193596047406) (lf 10671546511) (lf 10671546511)) (node (lf 8254873627) (lf 1026930676673052700) (lf 8254873627) (lf 8254873627)) (node (lf 134706081079461) (lf 1071955128611618852) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 8707755003485306273824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 96716463925156082222497824) (lf 8412670155297269645356) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1144045712696983726) (lf 90169080578056) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1216014783430647814) (lf 13087473688) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449485359) (lf 13423198254) (lf 7449485359) (lf 7449485359)) (node (lf 1486246157188972610) (lf 9150666041026793046100) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 974935) (lf 103363488743436) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622757) (lf 6862900449926877265948) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846086340636) (lf 1062947927746248716) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70927023841393) (lf 6936768489915630878746) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88521357631641) (lf 1080971125435793466) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 8855473069064303984668) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720846534) (lf 13153894451) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162383) (lf 107763145932836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 828759099802173576) (lf 13423050780) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197695665) (lf 9150395804158429397038) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248952557) (lf 9445615746041636225032) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295441555) (lf 12886040640) (lf 14295441555) (lf 14295441555)) (node (lf 855780697969049742) (lf 131953878499386) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 9372081028500401651824) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 9445795892225754628108) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 774711504212951080) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 7084324429206577840156) (lf 1564823) (lf 1564823)) (node (lf 139652608213150) (lf 1112477079225761818) (lf 139652608213150) (lf 139652608213150)) (node (lf 70926621089857) (lf 108861986488346) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 95509714830349899516968988) (lf 9297933724652820332584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1126030764565946594) (lf 16577822828) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244321) (lf 8707746005082144538672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188963496369373188) (lf 3309935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315234853) (lf 131951999451166) (lf 7315234853) (lf 7315234853)) (node (lf 1459221260487139394) (lf 9297996781644673400884) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2023603) (lf 6493947545257412608012) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 16644595832) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 123159530176596) (lf 62126769446953) (lf 62126769446953)) (node (lf 47834326425623) (lf 846751504722788360) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067517) (lf 7231862345302922264590) (lf 8658067517) (lf 8658067517))) (node (node (lf 17044242358287) (lf 783720902490964012) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 15369789603) (lf 12013797408) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751841) (lf 7305703374689027883040) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905424130211) (lf 1008923973604081750) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 9371810772940340330536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307900350637) (lf 76974940848136) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244337) (lf 108864805060676) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 130855037943876) (lf 286725)) (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 9371900844932887904296) (lf 4362592315) (lf 4362592315)) (node (lf 139104127590573) (lf 6051171642093026263048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 102265856147496) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 8412670162993851039802) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859763) (lf 8707556834106585333772) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 702645114081869848) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 139652204838996) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167513) (lf 9127223304) (lf 5839167513) (lf 5839167513)) (node (lf 141304224768237) (lf 8707655914397899292686) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014166282395) (lf 878307491996762156) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 7822257242551085383708) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 1112519960582537248) (lf 1876069) (lf 1876069)) (node (lf 141303956250849) (lf 7231970441589584003104) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 1117024662070427760) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 9297969755648862617644) (lf 17114325179) (lf 17114325179)) (node (lf 132507192090799) (lf 6051252706886319079432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 147336437276676) (lf 3473789) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304812884133) (lf 116559775957036) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9372026958916594040896) (lf 13490512069) (lf 13490512069)) (node (lf 16712114389) (lf 8781388846397831544844) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 774704907143184412) (lf 12416393353) (lf 12416393353)) (node (lf 483379) (lf 7822176175558769311768) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 1112479277309526028) (lf 14698569883) (lf 14698569883)) (node (lf 14093889002893577470014) (lf 9445804900524521013262) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 35736342749209) (lf 1116999921649516590) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221082) (lf 9150539909450900865052) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1062975421309026468) (lf 1112518862144634928) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211529) (lf 8781713116566119088160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3260747) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 126454038577176) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 8412724198492798189612) (lf 106115691421857) (lf 106115691421857)) (node (lf 70926084186161) (lf 96766150443016) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 95667109314694) (lf 11275427880) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228243471) (lf 138550143057966) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 9372081013107238862932) (lf 1925259) (lf 1925259)) (node (lf 2039929) (lf 8707745985290935238668) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759972) (lf 7084306414808068325404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114603735) (lf 1153057303689166860) (lf 17114603735) (lf 17114603735)) (node (lf 70927023808577) (lf 8781442897289941483546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123708011454623) (lf 954870336271843392) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 9372026939125384740892) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925227) (lf 1071964475467087940) (lf 1925227) (lf 1925227)) (node (lf 3326223) (lf 129753378816036) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160048162) (lf 131951865233436) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 9445602264933595545760) (lf 8265006131814288850990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958563) (lf 129751499767816) (lf 958563) (lf 958563))) (node (node (lf 14295474329) (lf 14228676692) (lf 14295474329) (lf 14295474329)) (node (lf 1071961176664227982) (lf 117660629778496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 806222407751811080) (lf 14698569875) (lf 14698569875)) (node (lf 17114816731) (lf 7231817309306648477710) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861595) (lf 878307491728326696) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361316282518) (lf 8486276978811053899804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838113) (lf 12013748250) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002361) (lf 8781713113267584204826) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15235080355) (lf 125357748936804) (lf 15235080355) (lf 15235080355)) (node (lf 106115557138605) (lf 9150368779262130241576) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930605) (lf 1153051258992459884) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375401) (lf 129754184122416) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 129755660517446) (lf 286739)) (node (lf 8412526040113757855906) (lf 1117015865977405536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 1135037413930598572) (lf 78074452492296) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110512261111941) (lf 3375481) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416781) (lf 117659019165736) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 9298194943326812946490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389599349) (lf 6493974566855176880140) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 1062947927477813256) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719037) (lf 103363622961166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805829775) (lf 1035935128222482476) (lf 10805829775) (lf 10805829775)) (node (lf 16711622825) (lf 8855274910680699322396) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418382426180) (lf 882803944261713956) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 9482770506747171700960) (lf 8781496943784004911136) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1135043458626453624) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 9297996777246626889772) (lf 1581121) (lf 1581121)) (node (lf 131407411994799) (lf 87970057289736) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877965025444) (lf 131952938975276) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 110514207752328) (lf 1135039060915486832) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980549813) (lf 7305703363693911605260) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859659795) (lf 109961632899100) (lf 50029859659795) (lf 50029859659795)) (node (lf 1532083) (lf 9150359763266782461976) (lf 1532083) (lf 1532083)) (node (lf 8389402709) (lf 882803942651101196) (lf 8389402709) (lf 8389402709)) (node (lf 17249067247) (lf 87971265249306) (lf 17249067247) (lf 17249067247))) (node (node (lf 53330676293661) (lf 1008913530995081268) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126004372998078618) (lf 9298122869240100470812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1153018270221000752) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 86871887822876) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744801) (lf 9150611975841031946284) (lf 141300197744801) (lf 141300197744801)) (node (lf 1657395039200722992) (lf 7305757404690416893960) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1812127763) (lf 13087637548) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 116560312827956) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 9298240000213807661152) (lf 7449731087) (lf 7449731087)) (node (lf 1153058410315284664) (lf 8707754992490189996044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830107) (lf 1144021518205829148) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 8486258964412544385052) (lf 1515687) (lf 1515687)) (node (lf 14698602655) (lf 882803942785318926) (lf 14698602655) (lf 14698602655)) (node (lf 70926889590897) (lf 8707709964190497603610) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123708011454617) (lf 1008913531800387648) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 7822194193255813709854) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255299691) (lf 13288128563) (lf 8255299691) (lf 8255299691)) (node (lf 3244315) (lf 9445804912619148918820) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 9150611976940543574062) (lf 565315) (lf 565315)) (node (lf 2056437) (lf 9445795890026731372552) (lf 2056437) (lf 2056437))) (node (node (lf 14295670941) (lf 15033983072) (lf 14295670941) (lf 14295670941)) (node (lf 62125695688749) (lf 138551351017536) (lf 62125695688749) (lf 62125695688749)) (node (lf 696389) (lf 693629117391912968) (lf 696389) (lf 696389)) (node (lf 9372081034554964132026) (lf 6493974567954688507918) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914654638221) (lf 1026927928699289640) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 17248821409) (lf 1112519960179884058) (lf 17248821409) (lf 17248821409)) (node (lf 141304358969585) (lf 6936714450018637217824) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 55528357437477) (lf 139651400097918) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 9297996775047603634216) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314407980) (lf 5239505895649074839560) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244331) (lf 107764756545596) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 9445795924111591833670) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1144037463741677664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 8412499018511429255212) (lf 8523341871) (lf 8523341871)) (node (lf 62129856897071) (lf 6051225685288554807304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 900812293645844612) (lf 3473785) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723149) (lf 136350717116456) (lf 59927477723149) (lf 59927477723149)) (node (lf 12027664488512300269574) (lf 1117002671636545600) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389566565) (lf 8707583855704349605900) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549291054145634328) (lf 1153019920025387016) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445872513900345131196) (lf 8707745986390446866446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014032031887) (lf 1135001673426501676) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124059) (lf 8265006121918684200988) (lf 4094124059) (lf 4094124059)) (node (lf 130307497681061) (lf 16577232932) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770504547611443392) (lf 8781532972581023940640) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567457) (lf 9371810775139363586092) (lf 70922862567457) (lf 70922862567457)) (node (lf 1080995317913796782) (lf 6936714436824497684488) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 3211649) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 98967723868206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745539) (lf 9298185950421209350228) (lf 745539) (lf 745539)) (node (lf 991351) (lf 9445525676248111906828) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 963856091493089308) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716799950966136882) (lf 8265096191712208519192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846489043028) (lf 12013633548) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 9445881521099734106302) (lf 6493992588950267789338) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225564) (lf 1135014320561684532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 9150611967044938924060) (lf 35738222026781) (lf 35738222026781)) (node (lf 13208400238163494748198) (lf 16577429564) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260685) (lf 7231970443788607258660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802173604) (lf 98966515908636) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728433) (lf 9372080991117006307372) (lf 141300197728433) (lf 141300197728433)) (node (lf 17248952559) (lf 107761266884616) (lf 17248952559) (lf 17248952559))) (node (node (lf 1728659) (lf 13087703092) (lf 1728659) (lf 1728659)) (node (lf 131403519221903) (lf 13423296570) (lf 131403519221903) (lf 131403519221903)) (node (lf 1966280) (lf 9298276032309361573990) (lf 1966280) (lf 1966280)) (node (lf 8523849851) (lf 130851279847436) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477261) (lf 1080950781316562974) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 6420241642551826022428) (lf 1466535) (lf 1466535)) (node (lf 123159933796510) (lf 16577052686) (lf 123159933796510) (lf 123159933796510)) (node (lf 70926889525313) (lf 8707745992987516633114) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1008911880453079192) (lf 1116998270033264704) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570810909) (lf 7822194198753371848744) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846266603) (lf 1071965574978715718) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 9445579739234849751088) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267629) (lf 105563719991326) (lf 7315267629) (lf 7315267629)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 9445372553860781031436) (lf 2056439) (lf 2056439))) (node (node (lf 954862087250788484) (lf 16107266160) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416605737) (lf 16644636792) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1112485874110955528) (lf 1761367) (lf 1761367)) (node (lf 8389615677) (lf 9445453619753585475598) (lf 8389615677) (lf 8389615677))) (node (node (lf 18144022454295) (lf 1116999921246863400) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120705081) (lf 8855220867485170778140) (lf 8120705081) (lf 8120705081)) (node (lf 6913024035) (lf 1112496870838009888) (lf 6913024035) (lf 6913024035)) (node (lf 141304358904001) (lf 8781388857392947822624) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88255274378863047984037892) (lf 1080980471888609364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 8265006128515753967656) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104396091627) (lf 6493884492663606050824) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 8781541995173441486908) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 140753461313646) (lf 1597573)) (node (lf 6912598055) (lf 1080990367493259366) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567834670) (lf 84671522357256) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 98967589650476) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 9298167925027583557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564533) (lf 6936714439023520940044) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 1134990678310223896) (lf 10805780631) (lf 10805780631)) (node (lf 1080969475564880040) (lf 138555109113976) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107586587) (lf 1112473779751305228) (lf 6107586587) (lf 6107586587)) (node (lf 1153060609204256956) (lf 130851414065166) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12819095695) (lf 878307492130979886) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558541550665754) (lf 1080973872201596956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497435301) (lf 1112496871911751728) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 9445624766435030515744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 13423018008) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96718788228421268288241712) (lf 8486457131592242069548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430770703) (lf 10470121500) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794243) (lf 9298239993616737894484) (lf 1794243) (lf 1794243)) (node (lf 2040055) (lf 8707709956493916209164) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 1026927927893983260) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058213) (lf 8412426952121298173980) (lf 12685058213) (lf 12685058213)) (node (lf 1567320846488993820) (lf 1112518859728715788) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70927023841377) (lf 7231916395095520575514) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677910173) (lf 1116999922454822970) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 9150620974244193681436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365720846502) (lf 13154803780) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 8707745998485074772004) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802157192) (lf 116558702215196) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 141300197695649) (lf 9297969756748374245422) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175177905) (lf 108860778528776) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147990675) (lf 13087801408) (lf 12147990675) (lf 12147990675)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 9372081032898448162936) (lf 14430150867) (lf 14430150867)) (node (lf 16980599019) (lf 9445804899425009385484) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813403) (lf 878296496611885096) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 900814493943431196) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 806234503587856410) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 8781541976481743814682) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 319523) (lf 1144019867797536832) (lf 319523) (lf 319523)) (node (lf 106115557187765) (lf 9371720700947792756776) (lf 106115557187765) (lf 106115557187765)) (node (lf 1941613) (lf 15973376110) (lf 1941613) (lf 1941613)) (node (lf 3277089) (lf 8781532981377116962864) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188972292462395396) (lf 3375473) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094009357) (lf 138549069316126) (lf 4094009357) (lf 4094009357)) (node (lf 1459212463387459588) (lf 9298023803242437673012) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056419) (lf 6936669403027247153164) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 16912572540) (lf 5838675991) (lf 5838675991)) (node (lf 91882494649641645491191848) (lf 125358553464916) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134471) (lf 1112492471180820488) (lf 14430134471) (lf 14430134471)) (node (lf 8389566573) (lf 90169483231246) (lf 8389566573) (lf 8389566573))) (node (node (lf 34636696870927) (lf 878297596391964716) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 10738393120) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 96767761055776) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413499043) (lf 1008923977362178134) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 8486457129393218813992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127639725) (lf 8707493781512778776584) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309873) (lf 8707755023276515573828) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 140750642741316) (lf 155655)) (node (lf 125906229502117) (lf 1026943873429831776) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9298167911833444024360) (lf 4362592303) (lf 4362592303)) (node (lf 1135039063399416036) (lf 6493893499862860808200) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 105564391079976) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 8855392020763685584954) (lf 125907571875973) (lf 125907571875973)) (node (lf 1728691) (lf 8781343810401557757964) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 711652313336627224) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 12013600776) (lf 8120967255) (lf 8120967255)) (node (lf 141304224768189) (lf 9445525677347623534606) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10805829787) (lf 954870334929666092) (lf 10805829787) (lf 10805829787)) (node (lf 12953526425) (lf 7896044218846057807900) (lf 12953526425) (lf 12953526425)) (node (lf 59930162520133) (lf 1153019921635999776) (lf 59930162520133) (lf 59930162520133)) (node (lf 141303956250817) (lf 7305757417884556427296) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 1135039060579942512) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735783) (lf 6493974564656153624584) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147337511018500) (lf 3539325) (lf 147337511018500) (lf 147337511018500)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 9298276011418640646208) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114357) (lf 9445471633052583362572) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278472) (lf 878296495806578716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 1112485874379390988) (lf 16846119067) (lf 16846119067)) (node (lf 14093889002893308969022) (lf 6051252716781923729434) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 53328528793625) (lf 1135014320159031342) (lf 53328528793625) (lf 53328528793625)) (node (lf 1126004373065261234) (lf 9298113862040845713436) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099004218327990436) (lf 1071955129416925232) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227913) (lf 9445795903220870905888) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744829) (lf 9150593961442522431532) (lf 141300197744829) (lf 141300197744829)) (node (lf 1657395039200723052) (lf 8707655911099364409352) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 95668115988618) (lf 13087604776) (lf 95668115988618) (lf 95668115988618)) (node (lf 7449468943) (lf 102266661453876) (lf 7449468943) (lf 7449468943)) (node (lf 128657491771530) (lf 9372081014206750490710) (lf 128657491771530) (lf 128657491771530)) (node (lf 13872528070710259515448) (lf 8781532961585907662860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 7822176177757792567324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255839) (lf 806232303759261710) (lf 15101255839) (lf 15101255839)) (node (lf 70927023743073) (lf 9445525683944693301274) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 106113677893785) (lf 963875882702389312) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 9298275991627431346204) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449976939) (lf 1112519962998456388) (lf 7449976939) (lf 7449976939)) (node (lf 3277079) (lf 130852890460196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965370924) (lf 136349911810076) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 9445602264933595480224) (lf 8412580084404233699374) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1007715) (lf 130851011411976) (lf 1007715) (lf 1007715))) (node (node (lf 12147957893) (lf 14362435670) (lf 12147957893) (lf 12147957893)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1112467182413004808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816699) (lf 7305604285601620901902) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914386186381) (lf 109962438205480) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515577) (lf 8855211860285916020764) (lf 1515577) (lf 1515577)) (node (lf 2105569) (lf 16577151002) (lf 2105569) (lf 2105569)) (node (lf 141304359002353) (lf 9445795899922336022554) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1017911383462019235) (lf 126457260564582) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557138589) (lf 9297942731852075089960) (lf 106115557138589) (lf 106115557138589)) (node (lf 68726792429613) (lf 1153051255569834092) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457321) (lf 130853695766576) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 130855172161606) (lf 548883)) (node (lf 8412490009117514285188) (lf 1135030260728823904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 7084333445201925619756) (lf 4228341791) (lf 4228341791)) (node (lf 1135039063399366828) (lf 8707502788712033533960) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538124849165) (lf 123156577386536) (lf 33538124849165) (lf 33538124849165)) (node (lf 1026937276495052932) (lf 9298239979323086733370) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121131109) (lf 6936696424625011425292) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 963853892469833752) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 1112518859460280328) (lf 6510256153) (lf 6510256153)) (node (lf 141304224653501) (lf 8781496933888400261134) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819112095) (lf 1080958477897957420) (lf 12819112095) (lf 12819112095)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 13134604257418382426148) (lf 11006271524) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 9482770506747171700928) (lf 7305793446681575456800) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1144050654123114616) (lf 15503515783) (lf 15503515783)) (node (lf 35738356162593) (lf 8412580083304722071596) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773485231) (lf 8707583853505326350344) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85771370446980) (lf 3441023) (lf 85771370446980) (lf 85771370446980)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 647235) (lf 1135043458961997944) (lf 647235) (lf 647235)) (node (lf 16443547861) (lf 96766418878476) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 109964250284060) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466531) (lf 9297933715856727310360) (lf 1466531) (lf 1466531)) (node (lf 6510256157) (lf 1112496869495832588) (lf 6510256157) (lf 6510256157)) (node (lf 17249067199) (lf 8707583863400931000346) (lf 17249067199) (lf 17249067199))) (node (node (lf 53330676293657) (lf 1026927929504596020) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 8412724189696705167388) (lf 1548349) (lf 1548349)) (node (lf 61029808365639) (lf 1153057306105086000) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178765) (lf 96768029491236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 92369446043676) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 9371972904725949218860) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419363565) (lf 103363220307976) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5570256915) (lf 11678081070) (lf 5570256915) (lf 5570256915)) (node (lf 131403519221927) (lf 131953475846196) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079625) (lf 9372026976508780085344) (lf 16175079625) (lf 16175079625)) (node (lf 136905708437688) (lf 8781541968785162420236) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537051025421) (lf 756691608145297438) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 8855193845887406506012) (lf 1515671) (lf 1515671)) (node (lf 17114554527) (lf 1112497969141694478) (lf 17114554527) (lf 17114554527)) (node (lf 70926889590881) (lf 8781496940485470027802) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 864779649745649816) (lf 1026927930309902400) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311901) (lf 8412670147600688250910) (lf 68723839311901) (lf 68723839311901)) (node (lf 909419) (lf 13289021510) (lf 909419) (lf 909419)) (node (lf 3277083) (lf 7231970450385677025328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 94568603549726) (lf 3288703013) (lf 3288703013)) (node (lf 581699) (lf 9371972905825460846638) (lf 581699) (lf 581699)) (node (lf 2007267) (lf 9445804897225986129928) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035399300) (lf 15301959780) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 1112477078017802248) (lf 14295916741) (lf 14295916741)) (node (lf 2072701) (lf 6936696425724523053070) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 1035935127954047016) (lf 12684861581) (lf 12684861581)) (node (lf 8120639541) (lf 6862972507520915324956) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 1153057304628690970) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 7305649331493499338784) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894308389) (lf 963886881576763476) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 900825489865179176) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788191944845590572) (lf 5682227753418909384712) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260715) (lf 8707746011679214305340) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9445804931310846591046) (lf 1138821)) (node (lf 1368103) (lf 1080989267981631588) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 9150368781461153497132) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574767) (lf 6493947543058389352456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511141) (lf 138549740404776) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736546106338197510) (lf 1135017070146060352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389566549) (lf 8781370831999322030092) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768329) (lf 1080971123154092056) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (node (lf 1549304248956256280) (lf 1153057303420731400) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153060609606975676) (lf 8781532962685419290638) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10671579279) (lf 1135014320024813612) (lf 10671579279) (lf 10671579279)) (node (lf 8254890043) (lf 8855301932278463594524) (lf 8254890043) (lf 8254890043)) (node (lf 125909316706469) (lf 1062947929356861476) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482761497348356702400) (lf 9445615759235775758368) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (node (lf 35737953509409) (lf 7896161321232462676012) (lf 35737953509409) (lf 35737953509409)) (node (lf 1144046262788374702) (lf 7231862342004387381256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1215997190170861574) (lf 3277185) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 876611) (lf 9150621005030519259220) (lf 876611) (lf 876611)) (node (lf 1040503) (lf 7231970430594467725324) (lf 1040503) (lf 1040503))) (node (node (lf 120407194837147) (lf 963877533110681628) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 8855392002071987912728) (lf 103916265447589) (lf 103916265447589)) (node (lf 1567305452923551772) (lf 9396215820) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 2105473) (lf 7231862351899992031258) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516225560) (lf 1144021519816441908) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311931) (lf 9298185919634883772444) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143526599) (lf 1112518862949941308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 103365099356196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 102265050841116) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197728417) (lf 6862999539014284247086) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419363505) (lf 8707745983091911983112) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537345171) (lf 12483387450) (lf 10537345171) (lf 10537345171)) (node (lf 131403384938639) (lf 116560715481146) (lf 131403384938639) (lf 131403384938639)) (node (lf 1966304) (lf 9298276037806919712880) (lf 1966304) (lf 1966304)) (node (lf 8389615675) (lf 140746884644876) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830093) (lf 1080971123556745246) (lf 2214830093) (lf 2214830093)) (node (lf 1466519) (lf 6641602571436743295004) (lf 1466519) (lf 1466519)) (node (lf 139653010899102) (lf 1071955127135223822) (lf 139653010899102) (lf 139653010899102)) (node (lf 70926889394241) (lf 8781532969282489057306) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008911880453062808) (lf 1116999922857476160) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723570745373) (lf 8264916056523206393896) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943843) (lf 1112519963132674118) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 13423067166) (lf 4094009381) (lf 4094009381)) (node (lf 1859779) (lf 9372080992216517935150) (lf 1859779) (lf 1859779)) (node (lf 2023651) (lf 5903651734897633214476) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519223940) (lf 16107724912) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 62125695672361) (lf 16913072252) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151175) (lf 846751500763291656) (lf 5839151175) (lf 5839151175)) (node (lf 8658067565) (lf 6493992582353198022670) (lf 8658067565) (lf 8658067565))) (node (node (lf 18144022454287) (lf 1135014319756378152) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825541145) (lf 9150368772665060474908) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 1112497970349654048) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 6936768493214165762080) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414894044026257412) (lf 1135023663659057236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 9150449844055423057960) (lf 139100905906333) (lf 139100905906333)) (node (lf 132507057873069) (lf 6936606350433440595976) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178801) (lf 129754989428796) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 9445804952201567518828) (lf 1138823)) (node (lf 11342766243) (lf 1117019164512288870) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 110620845065368920025317422) (lf 8707556831907562078216) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171595) (lf 3391869) (lf 1171595) (lf 1171595)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 963880284776317062) (lf 9371954901322555981888) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852433461) (lf 7231862344203410636812) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893321) (lf 711654512359882780) (lf 10268893321) (lf 10268893321)) (node (lf 1080969475564863656) (lf 139654620758136) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1794259) (lf 806232303625043980) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 140747018862606) (lf 2089087) (lf 2089087))) (node (node (lf 7010483411371519295630) (lf 109962840858670) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105016045559963) (lf 1135017067730141212) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705543946405) (lf 1112497971423395888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 129753110380576) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 116558433779736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 96718788228421268288241696) (lf 9150539918246993887276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70926084202605) (lf 9445471630853560107016) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9961593105864873598982) (lf 10469531676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 61027123601455) (lf 123156980039726) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925315) (lf 9372026969911710318676) (lf 1925315) (lf 1925315)) (node (lf 2089207) (lf 8781496932788888633356) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1035935127148740636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 6346436651858344083484) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101288663) (lf 1071955127001006092) (lf 15101288663) (lf 15101288663)) (node (lf 70927023841345) (lf 7305703371390492999706) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954589) (lf 1135009370007896122) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064438813) (lf 9298194926834138529820) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108012517094375590) (lf 13154312260) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244303) (lf 8781532974780047196196) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (node (lf 3959808045) (lf 117658213859356) (lf 3959808045) (lf 3959808045)) (node (lf 141300197630113) (lf 7084387489496965791790) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248952497) (lf 8707754990291166740488) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295474323) (lf 1638539) (lf 14295474323) (lf 14295474323)) (node (lf 1071953480082833550) (lf 138550948364346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 1466487) (lf 14698586323) (lf 14698586323)) (node (lf 16980599003) (lf 6051225688587089690638) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 783718703467708456) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 7822194192156302082076) (lf 1368215) (lf 1368215)) (node (lf 1056865) (lf 1112479278249050138) (lf 1056865) (lf 1056865)) (node (lf 70926084087873) (lf 129752707727386) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 811043) (lf 1144021520621748288) (lf 811043) (lf 811043)) (node (lf 106115557187741) (lf 6641611585233067819048) (lf 106115557187741) (lf 106115557187741)) (node (lf 68726792478821) (lf 16577839214) (lf 68726792478821) (lf 68726792478821)) (node (lf 3326241) (lf 108863462883376) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740061028098481635332) (lf 3441009) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315365933) (lf 94569274638376) (lf 7315365933) (lf 7315365933)) (node (lf 1459221259480481796) (lf 9298023806540972556346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056403) (lf 7231817308207136849932) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 16913031292) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914795126824) (lf 126458065109076) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108003719927611542) (lf 882803942382665736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566525) (lf 7231916388498450808846) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551816850933027127318) (lf 878300894926897196) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12416622761) (lf 9297969746852769595420) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 16577200160) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686305) (lf 8707655924293503942688) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229436579) (lf 1080981571400237142) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 8855392010868080934952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104396091621) (lf 8781280757807751200776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326257) (lf 8781541999571487998020) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p32972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd4234436d9d6a0db446d4f0791f21ce44804eb58ace06846d78eb508cd239e28588e69d6b36b446788bd07d60f7c464825f11ad36be04f841b21e136b6050809d029a055c73d439d864a04ac1ce4dab864a0e72416c0a1013e1c9e1a7834b033d1b2e050809f1b5d0dee45588a886db159c0bd875511ea0b1626788de85871af41c686ca83770d6c234417d8396119a0bdc09f1e0e36b46d5817b118606ec0be88cf058a0b0c1639113117a06fc2a489010a8e1c9c47388a9115e22ac4498821101e1c8445c80fd068e0dec1b688f9110a234a390c0a1013e0414071819f11a6108c20e88d72046236a220c89b105905f60bd88c3037602847a3809d1d6a027c21382db06be067c0df8151117905ee0508f47013e3c1c0bb8f8302f605f46d6809d1d6a36ac3908151117a07240e588b911b60dcc22088251042224c455880f11520d1c10b82c3119e0b7c16d861108521c9c480472181423d1c04f8f0702ee3e0c0b984c32246155c40488d7072a05ac7ea41bb813e02840dd872111b636be20e8469069e067a390d113013e3c1c0dd8f83117a02846d68f470986421c4808553081604440cf8423084e235c467839b072a0b1c12f87211faa232445483f11156234c41090228377448c0dd8daea25340bc3d74daf9b5e23ac45c85130a1e23e447186a50d91449e236911d807e447405251258a2622e2891d1131179448626e84fea23f11b4053911d88fa446e3dc881f1069446621382db222f0d7c0cf51159076222c3df511381423d1c04e81511d6944462a488c2a21f132c03080a9206602e2872c09f21c9421e0d080a1005600a400b801f013e443c2a8842b033e421c47581af1171443e46181a911d5443646181a5117120164498804902b22ac40a49078352241a4a9c1a5035e254a48eca0f035e247287dc22105b60d2c12a4627917a43ec461425d8d7e189c12e510b91b623e43a28900a21308942df4803883644123cec79d10060cd2883d0df06694416110830b05b5440e35e86caa2031af436645ff8d5217fc38950ff883a11a2877c6bd071a1b32875c4290c69438635490e0a1cf0e1420f831708c5423e873908ea08308f41a390410fc9439e87390ea90131094877479f8f3e202219ac323066943f646d875b11e943ee0d188daa1f3072c863c0a1013a431a87bc0a1013a009c00b80f101ea0fd40b850f591562232879d0e304811f9e44187e6a1e311a41a682daa1df028419686e7075943b63018718a1d727743ae8a12a1d32094448c893112125463548716834f069c4a850e78e861d144e550e58c560b7a867c0a1065a433a871c7e711062252870c5ff0e29437e865888ea1bb0414215819ea1b7041420e819ea1b306c486bc7b121ab226c3ec50d38d5217fc2d0867d0e2543463568716904f1e7c41350cf88320e92434c88310d1221635e86a707061b2a3d0c7a1110a19a2866c5770b7d208e41190cb9142200a405c7a110160d1a431c8ab10c5432611686290b8122064418880a18f0fbc0b850c58d020d9221dc8210875430e36d8713053e1c5a860c6e10e2528be19686bf0dce1a221a2c32b068928ae13c827b1d6127565158a2f0e7e275285fcfb105023a6a596c2810b9217b2170c6db0e690b7e16f835905c12ca6596850d165142f60f082308e3b0cb41d3867506c91c6638e866d0e3142ee19686e1075542e635e86a3211142de354871b216719f42d15083865a0e925fbc6bd21652fce355871a97e31af484145ab8d8208a42bf85bc8b4b2fdc5f9850317e111ae2d2866f0b55119e235834b08cd42d65fd8bf50e862fda859c38d0d4a1b3a667cc9f199e1d6c66950b18716049c1af8258a15f0d2c1ac8258a15b328466b873f19b142ae35785a0a1530e2c12d50a7809a41c2852c12702d305a485050a381ca428604e804b015d427e093818f06c942761c381c1024d116e22d844b06c902c604e82a7009a02c2438c871105f222c417509b870a096c84cc35908c5425e1c486d0909720b444d884a8feb013c24542cb85960d1c3fa8893101d425623984a0a1231af48485093813a013c0585091871a1b42847ca2f14161d2c4ea508d8cda19fc279508b853202c212ec2250b81095e12b834d04b942261c686cea10f04140818555098600ca842c38f0da1420e1c786cea103027c062507f8ad2156283ec22d0aee16f283dc6a30d9141e601e8285014e41de17f90758f62226c3fc5073813e030c062809501260444213838b205141c604e80b0a0df22643f4506d86fa1192835c7b520d321e442a47f188da162c020847e8f371e6c3f85067806200a4832c5d1098d418e32e84d6a0c30104236847f03ee417e41987e390b61f8a82ec51f0d11416e32885d10c111fae44d87eaa0b30b0405d5057817640b681687eaa0ab168c32885bca0a7148c26350518b9e0aec13246cd8d421b32827c095012641361c58254a0970e1c23450499142221a41bc899106d411e32085eaa08b17242f55043868e2004820c8ab101540fe1268094a07b1fa444c87aea077018405d50398ca2135281bc0bb206b12cc13250338f5e40c644c87baa05f22643e4502d91361ef2815c87510b61eda3f0c88b0fc1038606b80e1006540a6360822506c9409e21286e7075118c635f86310b8708b42e15025844a16f2811c369076210f2810c56f0b65) (ReplayFast.packedGroup 6 0x455e26e8688a2ab093c0928090910f221c3345149896245228a5d14b0265454e025816301a603da8a8c023041d453e011820aa29b1e2c5b3514b801a09a28a4c3d9026240bc40d5147818e030c31787a68f5321e43d4448f88e2123a8a2c5610a6d450e57484cf15c1450608d8080a27f046c0d847a7804a131a041c88b0f4e02060418001010144f62768536a27713b4893513986b611823fdc3030f4e222c3fd513588e244d284ec105213944de3da9087037144d6029848ea267088416e513188821f621d3c32d074d1f263e488990fad44be0319080a25b010c04a47df903e1f7a895d125098d44863619120a24b17642eb8688a24710c40da51199eee0e543f787cf0261444e108833b06c9443613a85eca217157c29a49dd8ad62772882c66f0cfa1c6a87ec625098d43e6350871aa1eb1b841d350f188ee1a22872c38708c13dde2598f76a1bb41bc43650db8ada239a84bc1210125423e2b384d68f73207c3dc508790f21f72811c7f906011fa63f488990fed3f5644d88509f07147c27fc6c309fd3e0683485389eef0e541334f29813a3ca27a3c1590a713cee04f8f2980c6030a6d6c0371b593c1e01b80a69b5b12cc4e34a138d861afc2ad4a0b86aa1a142de4a01849e025a4fdc03700f91f3e43c87ce93bb1cb42ab49d98092025a4eac7070e1a1a224e5c069094e42524e3c91d014d2606380829502b617b44acd02b0151254e43a885688bb113422e836492530cc41978032923b40ac2f64919847207ca3fec85b0ff9062e0c68554831306240c58364922740ac2f5487590b621d2487c38b024d242626085548c47188c26349018daa1adc39d86170e4505ee196817a91cf195426b48a993aa22a44ec873913b922a63a2875114651b3e35e86ce909302e4416c07b0f771eec44c87a29013054474646cb80b20e9605387b111361e9403d41bd909212ea0bdc423074900a601488fd02f6072c0e681c50d96230c45e80a1013a005c01381bd11ae04ac73d80ef067a0f9479a8279119106f600b802711cd05ee47e81bd02f623ac416873d0ea60e2448088f51012107c87288d708c6233c45483eb04be2322473c3dd01dd234e3d9807d1173222c3d3482d91f21d3c47548278d7a425a368c6bd0da11dc63b88929078224923b8c3c307ae26020dec02908ae433c262809d11fa235c36588b9037a230c3b883bd0782234c46482ab0562081c303878711f220b441347719186115c36584c301423cec41688f90ee2155a45cc8eb11fa22a629888bc905b115c36588eb219e235c09588bd038e4492413c0a11e811b2e86788d70142072c0e288bd11860f0c0958f3a8053131404f882d00521b2c3c5882705be106c437c2db045a18ca413c1a7013e3bb42628637104d1b2e0d380a11e5205ec36584671b5e21bc23484191186233c46b812b04be22f41f588c890df20b401483891e0e23f2014c809083e152401488c2905b20b43b98809083e00a60d380a11e5202747468029002e027c46b839502563ddc45e83eb07ce232412f8279119e3dac882820a905b069c04f8eed11861b2c2a887730e5a209e46782c71f0106b600b801f070e0e1404841a7834e36b445e41a7835a069c41381a10ee623f41f7876b08cd209e0d681a721f223f23b9c4c30aae254c2a941ad834e06b447e4721a1ea22a2366c7bd0943226c43742c5813e243a0d6c2c50342128441686cd0ee60684050809f0986154c088819f0846100c47588db1202235c0d681af0d6e1b6445e88b90e4a22cc41387208ee71cdc880908e8d9b069c47e86cd094206842a3882d058a1dcc0bd877b115723e447388b88ee71cdc880910a8d9b0b1448084a10342028404f8105033e108c46b86d90d6e069c47e840306ba1b3439288a91b5a22ac45e88210e411b3639b836d22151546050809f2231128616284a111b605ec0d384c30ab624043a286c3221a23e41b688fc89430b1426185670aad0b1616285491f050b1625085510ace069c47e817b0d7e0db416290fd11f1154626b82c5834e0684050809f058a1d9c3b989d9141e06a448e90dd12b1128688688da858b0b140bd8565210e272a1b6c38f0d99069e1b685511212272c843855106da24244e581a1034e135c37784c3014200ac00f809f1426244c39f882d020a067c0bd855306ba0d6432a84a10f2124260d0836d034e135c050809f12121dd486d891386da130c2ab4909834e0e1c0d08469083e3d1a2a8c919034e0db437781a109860284015801f013e15444168105033e0d741ac872f083a154c3c887930caa128609386cf0ce219bc27f85bd09521282483c57721551546461836d0986155c1b681a9138e236a0d3c36d120e24242a881a71226271e3ba84d69227244c48cc56502f5244e1b688ea921f3c0c1638fe69213241c1b681a11faa242448989fb121e272c36587710a16282a487c36d210e241a484c9071faa06841b689c7121e421c48486cb0ee2141c48c49c7920e06bc2b285130a1205ec5008771138d3f561b684c30aa9241e1b684c30aa6241c1b681a10986155c4a9c0a1013e1074088819e920f0db437781a10986005c01381a7105a154c36189070f221b3c35286a701e9241e361817b0da2423a0d3c1a71396254c48941a7834e241c48441a7835e069a7c1d08711b53d1e1b681a109861b2c2ab4eb5883e)) (q (ReplayFast.packedGroup 6 0x35427352578b3a45d292ad2552325445624b9115207503e6276847d106a1ee492b40f381f20064079526d850a08e4783926ba30227ea934c7bd22fe499e13980a6a4cb09e405345f98bf2131a931c2791e0d49862928688a4bf01f43d2917f24ad49768c080a6a4b7108440f52598b9e2032905c0532415495e1398f06a45f174414d922ea4ab4604783525384f23c1c928c7af249f40c48e0524d91421eba925d17f015522de3db87af0f3640c445b5249801202ea923c03d03b602ac81e9050a48b227c3de917f0151490e009923ca4830a84849523f8dde181a91ec7af015548ee02a859d091d48e62bb85bc8cd3163c42d8668a46f40d48de51c1899a47021a3c869068d48d681e8264a467030c0358364a4631744917c6530c1147e626691f8a45b4774427522b8a3604ca914c7b90149489e41c917f014948963558716a44720dc3d15221905e47aa90fc009016d0a660268299015948760348092a43720bc23e52198e5a154a1d4c6eb0751485e085810f006548563e787c10171484e05f902d04c9484637b86450be1483e0ed8264a41b1abc2d1520b89d2123a904c6f70c8a17b28e5c2b923961ef405d51cb8fd6172415c91cb1021481e41b8494a40b0ae482b91b6a407001423e5201802a030a8fed1fd04c947fe8ce8090a3fb1fcc0de51fb809e02ba8fcc05920b147de2608632a3eb0544054484d909a21928f9c15d23a947c601f847ea3df0b1c13251ed807e47ae276847ca3d3078401951e78a3604c2459c4ef0d11206640c88b2a3cb12e429c51b982ba46e28f1c5970b3e1a224eec52313b947863968792a3bb40bc28d91dd025d477e817851b02664776007880ca3b3011c8ec51db80b201ea8ecc24d0121475e1c98268a3ab034c09f51a78892469a8e9c037014945ae090916aa3a30b5484051cf807e11f28e6c5c91019472e0088264a393016405c51c7851a3c1a8e2c11d02460d928e1c2d5018d470602c91bf858e02ea8dec059017546ee03780c8a373034c07851b78b9246d615c8266a367155c8d8c6e7084a0e9a87ac2c12075427e00380b8a11700b407750738b8e0b043105055849209441b2504180c21252810c06f018536b602c87af206202ea45bc0bb00120992450d031113f0ae481d489b89ea125244cc05911270ae405d488b806e4102444c105213d221e0319072910715dc82a4879851a36b242fc26f1455217604e908a90531ae481045b58d7216d22d9c6b90b6511f6236847c890311b4240447b88da11ea23fc46d08fd1b1e35a86c68e4b1adc39247238d6e1c8a249c46f0925125e237849686670c8c199449588de125240fc32d21e9206641488188f8f224c3e347f3903e1fca3e9c81f0fa51f1640f87c49023226c408485b9106217a426c8a1110d211e450889e908b228442e48179142205a40ec85b1039040643c8100908721e445b484190f2213241dc88b1075203644c880c802722640094669911219a225dc845097520fe42184ba9023210425d480f908e12ea406c83f09750d1e40883468f8f203c1a34799901a0d1a080c7c70201004e3cc8012a077132c81d51098092122a1b6c6bd06d9439e3c388269203105448050cd8d824422170c6bf05c1432636090c8a1131b0486647758eea439a842c6bd210941ee35e907aa0fb1af484450258d8241f20a0c0a1028104f6050813c828702840a1414581420512251c47309451276239849c8193027c06443ad865a0eb21d5c32d07551cd635f8734827f028409f44e788ea139a059c09d016502b604e80ac8d931af436445bf8d8216fa2e1c6c10b8516ee36085ba94171b0481245bd8d8216f22e0c6c10b81127e239849e8b0711dc2c1448d88e21232245c4710915079e19781e6818f027c06340c3813e030a057c09d015d19ee33d8a0aa35f1de487747f588e21fd28d6c4410f4946ae166836490f7216c43d51a985aa18d23d8c89b0f61469e22c919ca34b014410751a380c211bc3d287bd107201ec03e80b90176125407e8413043241023d8c7b123414676032919ca3430a04053519f88920b4c18e519d80ce0d928cdc5c70c4141064fd807b06ee41028ccc2810155465e43885ea8f5b141403d409b903e1eb204cc099002a026a8cac7010a71464e02e89faa323046c2b081b8a29301748b25049868e19a4824880ca23308541799148842b12c488c420d842a006c10640c5813e01b416b80c4a31f06441b2518d801a04ca8c5c71915d946260b88a50a30f1f640da50f98f361f42409c3471052204a3eec79321f21e523e5c89b0f951ea63d487dca30b0e1423050d5896215848c24851a1aa21428c2c53910a2046c44d87d9037112262388488a2e3027c291819722e1460e7958e8f029a39f2795c15702a23caa8c0c7a522ff226c3d8517d88722b828bdc20304ad45e621c86f715d945de8a18ae6a2eb11c402a848aa04f0cb4813485590aa21e441851738a1e14ea8b8c13f0042030a83ac7010bd9302e83a8302980f302c6038743181945be83a8300a2db018c8b5c045012143f604f90fca2d3119c52c43a9865a108c1d451678f62226c3d29165823601ea8b1c15902b6054c73b51618e022bb2473c56711cd457e5778ae70e862baa8aec5630a7143f606180c7004a43f28adc32d07514566218830090cf224c43347ff903e1ffa8a7c015229d) (ReplayFast.packedGroup 6 0x20bc23d540f82ae4a9e9db80a880e301c4953540d809e123aa05cc470a2230e2a04c5650371501e20f93fca80b0e9c0a1540388e6131aa00c56f20914ffe037849ea7fb0e1c23253fb821213fa9fcc35b0696049a9fbca6714ba140c52f52b3802a4aca1d2c059006e0e929faca670a1a29829f9c05101ea4fc60168210a7df4acc04853ed87662b229f5c4cb2081020e04187b2a7d30a3c05553e78d561c4a9f2cefd1e26162c78d40e981d2036c01953e3a3c64f8602a848e983b0f2c1e883bf18f10eee60e83b516ae0ec45ad43b5983a0ed41dd8c1ea7bf0a6c9b74ebd850209f47fb4c2984fa09fc7424c1d96b230741e38c289d3b3af474e4ea9850209fc75453dda7ba30cc61283b118594f769ee8c29077a307a9eec3b7079230729edd0270c6d040e083810300654f6601d807aa52f00fc053482d80b220b405d4ebd851a3af27dcc64f26dd37e602c80611bf13ec601f92969d7b3af47e9828f1f613af614482851f713a7674e8ebd05063a8a553caa9154e141c55753d7821600ca9eacea10b163b4a9e9c059016d02fe03084cb017d3a76146828705163a7297dc69325f54f46448887ea79f205444e511f807e447a9e6c4c127971b0435f8632a793016403e53c780a203ba9e2c0d101dd4f0e25e84c306ae01d4494533780a203cc078832b266d4f0632a84d0a77f065c79d53bd851a19042f653bb82e6155298ad3150f69427e84f812ea44348843d953b982a2146c09753b7a0d614da9dac51b0a714ece0308496a763109c16e521f84ea0ae418087f90fee1fac818921f26094ebe0a4828d01514eb60a88a60821f043c0828092a75700fc9ac504d81260254110904ca75341a429e52c3832e4b0c01280c2a74f010c97553a5850224729d1c29d01654e863e8879b04cd247648e80aaa73f114c18d539d8a46061c2aa485590aa14ea9cdc1631e711166091845903ad4e66276939788fa215429b53959f6e0a747d75393824a4e4619c80eea71f1724134538d80ba12529c5c151271300fc05253878a3614d29c2c8850415050629181408dbf00cc494822706c91b7636e86df098d105620a8722a70700540118212a7030aec133537f8db236aa9bec41922b54dee0e583e708c94de60379080a6ef1b5439153758dee3e4a9b9cf9f0dee3e8a3b3c767085218ac17053718c461cd29b7c5d10c154db601e8293014d4dae2739282a6d3203443685ec90bb013442e53678fce201a979d2f323a94d963968794a6c71304304536189e222ca9afc52326bb058c8ea535b806e4d660ab80a4a6af05449aac51b0a6d14d625d90690a694d4e0ae818723a94a0630786090dba4a02921c27903b6490a9a8c18d01854d3e15b80c6a69b076c0fa534b806e17ac81580a6a693146c408534785023aea9a2d0310fed4d0e2bb909494030494500512b88e644aa9a0c82b20624c6299fc27500b246dc15c879b0f8602da99ec03b23d54cee13a84cb24094ce62e88636a61b1ac4986533781a20d9299ad2d3060a04148b65333801201f2998c3a70dd2131a97fc2bb25fd4cbe4069316a65b010499452ff8b9206f43e987f325fd417e82f81f4a65700ec994c4ed228a215423e5327a3564c960cd80c2a64715dc34452ffa5fe04ba990c5210a3e4b9298fc813112d4c76020858b09014c6e28d9144a633018426580b8a62f213c8a25315a0d24512989c4ed262345144278853205e20bc097800308f94c3e220847ea61b081c1a2530b8b922042984c19d1e514c1e16080bca60b172413a8264a6070ae4980c5c904c94a7e0a1929f027d221e0349095110e127a97fc00d04c941662669058a5fb1bdc2b1853ca5f70dbc36352f9858e40ea97bc6e7084a1cd297ac42d06394bce2118142a5e3415c8f752ef832e3ca2976c8470e054bae1509070a5d31ea40d852e78a4e149497252c3832e148c06180c7098e008416892c302894b962c985990d114b8e83484baa5c31f1442c52dfa3de40b481d52dd8a02125296dc177239145162769144a5b308a42bf81e6a5af162c82352d380c646ac82a92d2a5ab1ee405552d3824a45b2823c5c7208d212e23e884b0a294b3603192cd23b146ae06191ab21014b4621083a685af0b5c16c8364a3b3018c8ec52cf833606741b252cd81864204092811f2357109c8d552cb808e018c81f44e389c613fa964c0d302854b1e8e99148a58b131c0a192c38dd20e9a8e9c7a522fe474a960c0d509fa139a95fc2810bd54af60ff8032a31f173c1324195832a463a95dd283098d4ae68d8855a8f93146c0bb812f0f9206c28b3c05922cd485628d8177242a04ba95bc46f25154ad6092919ca567008c10852b1a24a414a957d18122914ab62399064a55706c484387c0a553047c1b252a780e60d92952c061099605dc0a49033817240cc05252a3858e02f2950c5d120a70284829529f8846207a94ec59d245d4a6e1c08126a533046c8ed5297a50a029281bc2b903b640da94ac043015d4a4e153804d01594a4614280a6a51f0114049528d870a0952945c4ed22394a2607786b301e14a1e0c68f3aa50b446c23f52838baa4a062e98688a4d30ae4934903aa4ff04848ec527d892e0adc2d68634a4f71ff417f527984f247be2e781db23dd49de13985cf1e0e1ee40de40f9806e03e293ac471098d49ce029848aa4e347e43dd8078a4df))) (q (q (ReplayFast.packedGroup 6 0x54479355498ca2181aaa3c4ed223d55160cb80c2aa8713a49535541849e0242a9fc3ad08424202a9ec03f244253daa9dc0d302ca014419e80f6aa73149c930553789821832a9ac18d018d54ce00e8031041554c619b820caa5f1ac41a252338cda19f42d34189831248caa96c6c302220d92a95c3fb026a1002a94c31906360e1412c53d780c6027c82a808d27ad542e35485a6a85f047c8b6505f8082417a292c15d0a49477e0a991dea4870a54a175215807a490a902c14d24291f260a687c8a25309d490250f984e243e260ec15122510ed660e83b4a677018499d524784e6491aa57c03b22c941ce320907291071b0444149198072246286fc36f21bd510e28d9442a89f0534a2749f1828e27c20c7c56b031d00463a694ae801f00440075393808a4e4a9e1c35527854dee1be937aa36f09d48db45818b02542aa64c41d299150e60239438a93b102ca4e53b389964ecaa4bc411292d549e35286cea6ff10449bf49dd830e27728cbd19708fd52a61f494a88213042489055258d460b0aa91c65126dd548619e820caa3f173c134551d963e2bbc3a88b20aa37114c18f551980d212a481f55178ad2418aa8ac4a909a9544e21c8300aa2309cc88f550f86fa11a2294c5290bd1543625494d6aa171ba42ed5315a62a4eaa8dcc045024246e2915c329064a48aa875d0eb0c65542602284730142034ca2d8032941715dc505543d80a250f2a83c04f015954162539108a96b1e6ca5a55038956442248cc327064624629ecc05d27b14b5e14392d6aa03061c2918161027d53fe1549070a9fb01a42549097808a425aa7dc56909ad40fe023903ea9f30e3c88154f7807e499aa7ac7ad092953ce2768281223d53c606c8032a9df015c8b254ed82ae44ea878c47521e153ae04d9148a9d3015c0b980c2a9cf058c8b854e58d4a1b22a71d27d0f45538632c84d4a9bf152431c53538a464d4aa6ed0311125536e0a892a6a9b3129426a54d78cba1352a6ac049094e12221d4c4a509a104ee09d83a8a0bf417c23f5037847209bc02c8039206d534e0698144a9a300dc94c503780fa1e8c81887a50fd640da81ac2b9206a224a0e1c1c30125533e32c94cd89561352a65c06323a1043e0318f3b021e44baa64c1c127f952ae1f1925aa1bf52ac86f92fa8303057408e81810a4947a6239807323d1531e2b684d6a98b18bc26354c38d2a1b5c2f08702a9831a7419a54bf814202748c1d163230552f610e8615105152ee26187730382155aa5cc68f296f0de4363531f81f64c7a437c4c5013e21bc16f54b58f6e029aa59c33d042552c621082daa95f1a3436354ad8d320cd2a55c693066552a61be94a78d5a0d12a52c77d07124402a51c105033d528613d8e94a93f0dec9bb54938142524aa4ec73f0e4b1b54392549b87fa10841d65499910a424410854378d42430a8c6c0a107c642ea4aac14d2881253e4a782fb12a9099e837902f04ce098c25c918c8c43133431051298a3650dc89480a8a92f1b6439251d3806e01648e9807ca7bf194c9ef524b806e492a1c1c6a70705283e507812ea92b107423252378f5e40c43db879b246d0e0e1c186cea9230e0c3538344a4fb132c93e4a0f896202e24f8d491141e14cc4f854938842420a922c27324895246a48852f0a6227daa48c9310a5a2522a47c47308ea4fea475c8ed11d600caa46c7652201043e2138093012a043c092822106c9522e3e2889ea9131a945f8418f8e5e063c2ab50f98a360e54a2190f92701521e8489085012152161f58466a907055c054548185fe0dc4180547f83b64142948c03d252151f60a480a4860708e41428302a8f701bc84a40cd819a03ec097405b80b601e2a3cc06f006551de0b180aca68b224c9a282fea8d30134a34547582de4282a39c163214151c602682a320e14eee28d8395288600349dd546f897e18eaa36c04d015d51ae2188159232151a615180aca8cf01b416e54478866511a9c0c5cf270151960b980c6a8c715a4269479d8f321a743ce4a01808e2802310c6210175477e1ca85cf23bd518625f8032a8bf0b549bc51f3824202627f7cec504fa3fba292c0d323e61494a2ed28909e603c28a8c01522a118863e1887b0c41516e01185ab212951662648496a8af12a40349094a8ab133c58554538aee16ea608c2c7182151460259070a89f146c0bb8130a89b010c838544b8f4646fe81891bea89341dc05454478df60f6225bc16b03ad12d61398ec4801f12d400784b728860e543e894458f3609a2a21c39502a604caa20c177036a1f643eb87cb206202f405b84b1000e04baa1fc159224550f619e820aa87705948b85439848e0784105543782a204baa1ad06b015150ce126831ea863166c2ca8688a85f1c042e3891ca85b0c9420788128b6b086c2b785b4a0830fb438c4669899641022e6c5c70b9a19a293ec061206220dc93e80baa857172413f83950976203c3e7879b026600349c75429855202caa13c51b029a04ba9ddd02f20de04c4131934f82e64d3a820c8372062018482080b909ea4eea24bc05d092d509611c807ca8470a3405352c7806e055c9635313829a12c4989445d81860754035806d08b9508641988750bd1507e0ab932aa83b1294244541b82ae48a629c922910b150662b3865b09a14ede9db80aaa82f054489d5415831a4082a09c8532823) (ReplayFast.packedGroup 6 0x591c8f6826d007e58cc11981811c5a4f243d287a3088240c423f8585246247047d041818cba11e4229831b2c3e08848578051067a556412583f90e12108417283ad0ba24f2c0c0963aa15f1974229831b044242bc12c838b067203ccaab86ab09e61a0c17285a7246158ce32e826d2a3638b4b19954ea3db19741368ef31aa23554229951b063608848f6833d2ab20fe43848421075a4714abb5647a9e6399478d803f2c8e08cc8d693c8ac8f53ccb234d9984f23662b28c1511e5d46b68d6933cac9f055c945542782ee509ab23c26d08f258c4b23564d84f23dcab25c83501364592b24d4f32c8f09e47e251ed84f23bf2379c7b3105e47b21cbc6f3072e0f6295ac045012a4ad404c5645ac7e0c6418f841b08b64ff296ad2d501ed590e20f8636ac770b3cb1d5327a64e0d3c1a592d2ac030a5c01f84792c62585c0a39600ac8305948ea560f807e583ab1cc047049a58fcb0b943d259a15ecb1c563f86560cbc105563d82e64c62b1dc2d306c958e633585a0ac6f12b426a511380a2567c011806b222558d637b8b2cabef0cacafb5633807e585c19e943d0b0a00b423f93c7106a045404d91daac63014419e9617287a00b40f190ab01ed58beaa888370f5d58b686b80a4ac570454abb56298e3e457c3a2874b1615574625694e0ab6b1be4ada5531852e54c296ad2d508fd35b62c595d092273c1c2e389129ad735ac6b68364ac4f1bdcada49138b16244a25dc4bb2c4b41a429d56239a16341c1b256218cf213ca2f4c5c70c7e17a2424c0591091586e19e961aac3f0cac19683f8ac3b073426b561bab9e50f297ac14f25e958662b484d8a5eb02ac3db881d247a0e5415b92f507b156d631f95b4992b1cfc39c8c94a487114c9215221a44202aa96ac835028e4b52b0bc2972a4158563dc82811e0d0b2626680590f5e1ecc81888b9017202ec164807aac27197ca635611852e5562b07c4cd2c1b0b1c45bc8b7014d582e2b684d8abe3029c3db87af0f3640c4af880baac1305cc0e95607807e13b40ad85aaa4870a5c18f488b82b6490a164c0fb08260b24445523d872a053c133923cac0b08ac36f560382ae457637b915caaef0cf4abb54f580ba53d2adcc5852b71580605585852509020e11c8083252157fe2da949d0c391eb6aa8805d0f5957f60a481b0abf70e5413355f98dee24720dcc4390371544e23b81e3006541de32295128e431c8439145cda0ee508a2e5c5cb0b9957de1be8364a79b4f3450955f5a6f208b49d855f389da215499e55f180124c02af7c0d509e557b61ca9380abd700348fe55e9831a0322af3c9530be1579619d80f2abc70adcac555e1808247aa9b4c28b0a364da2aefc6c30d7e1562aeec2bb0b9e076c8fe5259a4b220aaaedd3531cf5576638081530a71575e3b582e0abab088412a55d38836118aae8c47f10e217baae7c02d278d57362e384c910194cce01d87f10b160a1c11c883520be026c99955cb829a572628d932aab8f1e2c23353698e024da2ae2c15327754ea69d48830ab87131cae0c6e9075556fe2dc84a2ab7b110499e476388721bdc3b1458383c6160a886c5c9221955e615d9578ab7708cc108484b8236212aadcc4e927e556de1c983d8ab6b171c2f655b38e621bb2ad8c211005a03daad7c431057609c418052c982c64b22ad6cebb2a763a0a9a6d34d10655636092958ca40747f44159202ab57000c8179426ab5341bc98255a78b163dc2425c4ed1095569628d91fcab470f2486f51978b16465aad0c7eb2601567e195832f04215676198832b01e9566e0019426ab3305bc056559786560cbc33986850b420842acac045023e03440784247849e091c1b25593872609aaac8c16502852f8e2c2904485d70bd41758be2ab1f04141b2558d86764f1a8acc28b22b1108e21183fc8227047c0688112ab171fc4419879b2b13172413d920ea32f171c8cb531189da146c0a69310a857146c0a9942aab0f108416e557984e255e28aac04700c6066c8aa55738b9e55ca8aad15506c956160a59122a69b0a1c43a85c9269a4112ac1c28b20e9411613a9044a69b1e6c3f1934d05e2483aabfc51b2afd560642b887524214da62e3864126d155fe0a68536a5af0aec13a92d6aafb21d42f7557b89421fe2abcc43102960e5418082670fed1e6640b8798aaef034c0b293c6a5af463c86e92d6a9a7148ca6955758b160a1c2f553b1a0424ec49bc55738576187aab8c41d08c155be0aa81b4aadb158c21a81b4aad7027c0318047125155a6031806f09594af616880c7083a0c6a104c2092579559e195832f04255596125833b0419558e04f847300de40849bc84c7204a458e2a684a29e57028c8b18f2aaac3534c0b8555fa0d602aa992c06b2649557628d81510a71556e06480210289556619e816b2aaf114c20055558982182aaa9c06d235554b616880c6a7af1b04361806f0945446e0ad81511e9d221e0ad8f8c89bb137427945ab8156446c23e408d811a4de416882cd204211cc031809f008a50bc8b68929024a4b4ca9686c1094502369bc82d12042532c03182510b56023484a849f0cf6044481445ab84a24de416882cd204211cca658063013e24a4443952d09461b042d593d6a31f076c8c7555189924e32aa7c2791ee155361069383061a4202a98c24b2a614c9e0319326aa970cc419681429e4f)) (q (ReplayFast.packedGroup 6 0xed464f8b7b07662df264fc3c507722e023a3cc9f0e8e326c3a48cd28e8f1d1c3af8ca8993f1d6c3ac8741193d52ce02894b2820f041408380c2ad631ce457656afac522c3aad0d5a10f795ab6140831aad571bdc4e356a9a102109c06156a78a82131ab52c59d00aa083ab51c15101495a8602c8177240a000c42441b98ac606e28a5ca93150e0bcc54047f384e6520a3e9c7d30fe6452a165c0fd05955a7e16e9080ad3b0cb4198818302ba04f2b4dc6730d0e0cac198969989e603dab4bc00520a15a2e3398687008a13ccb4556878a460cb41989686ad2b0cbc195805104215a4e0b69428ad2309cc18d568f86a60b6ab46c2731b4151e604f832f066211cca3c568b82425672b44c32d0656114c14b83f8ace30d541a496712d120a6c12d5689865e0cac2ce8210a31f463c6ee5687830e05123f4c7e905fd5a1611c919290d321a440356838a36550a943c09f250d346e68c81771a35355e15d8d56ad030a941fd4089811202140194d578572355ab3fc055054a59c2b3ec43111b959ae1a4835706560cc4b35567b88622612b3cd02d2b1159de08d8a36aceb0cb41958ac995922b4c1de8aecace70274238804f1251360e1498d829a3705cc19683311a36148c0a2554b8a46552ab38c32f06561674109566f872a513a6aec24d1ab9596e23980692cb54a1e031928697332e641de8b80acdb0d241ab8126acd7049c077565b808a24a2b1cd02f288558ce078838101ed4ba69748080ac2f40bc13f963323bd564606983a32b214b2e0ac92ca8b7b0a54ada457d8afa16f22e5c7b520d2158429e44eb8f5e1a6c27585cb1019581e0698170ac0313d493752af806e4abc8d0508ba11650f2af1c387024d35de0258d76ab4b09fc98052bf8b0a4afaa8fc79b2601542e29181970aa9532e377853ca31f18548c754b587260512a17c523032e04fa9f4c2a128a14cd60cb94d2a64f034cac852d58a3605348ae5155807245522f4c6f70bd14b361bc823ca5971c0429e525d895a134a8aad14905264972046d155259612ac0468063013e4b548aa824d008e4b34987d63f0536565a96ad2872279455696a91550cee19ac255950329ae168a96ad155011b02346e05155811a018ca65809f22aa4c9c9438dc4a5a7058c8fd5155811a018c04f9327250e36349698db908e64de449482b7006a010c8aa8d2ca5a7023404f8063250e363423784c9008a44bc15b85cf03b64b4c69680af20e2058c13695a51ac54b4e15b8d8d007a455613c9154a50f11c40248928a44300f49f451d990da17aa8d5c5790bb619b42d14a458a1629128aac5cf296a483a89ec0490956043a798c27b05023a7a6dbc97f03de262a610cc2117ae07bc6224d99856e463a6adc1db2a3d094614a82931f69023612891d9024a047c046885d1ab535de14e959884a309446cc8d911b2a35dc8978f3b289a0b4499a4d99abc644ba128cd77225e3ceca2682d104a237646ed93349aef35dc89782b7011a562c7504d7784a202347694d5f88ee12fc305950b0c113576023963e84a34e9c0468d5d04a24c946ad4d5da74e02348b6942f024a356e0318d351a7246aa33cc67703cd0236943808c8367182c30785d30b4d0236a798479008a02340d9824d0cf209b4b1c963f2cd64b3233cc1b3049a023402294f3007e58047c580ab0f6620bc23f85852b3e4b34b038db68367023489782d129e64c947988d831b324b4a046c045011a3cec0b9912f05a20b3401f84792996027c32e90630aba48841368d5d23b20934b1f8115024a455418f866b0cf210b42798d5f292a4efc2a1833d2c2e50f4a998585005a131c23f80f70b8a20ac4188147210e06cc6ad8d851aee13248ee4d5f8cba48841368d5d049a0c7c216912f008a58fc16882cd1e7645548ec811520c615740b9803f08aa1e0cb2d860f02ae06cc2c2930f0fb13576831855d007e4efc99292d51e4e44f489782d11abe357496952d584f2488289ed1eb0a3620c4834913ca4431974022912f05a20b3479d803f08f23cc48ec824d053658fc0929155063e19ac33c84f32cbe525419e9617287a161401692d49e6300fc9df8f3124423c9e0ab8f269e63532c89793bf056e00fc8f58833106a1e6c3dc918f0156055c0a88f30acd709f46db566984f209f47db4d8384f2365a6c0cd811b060d92b33d48f0aa559960a2813f02c20e9a81ed03d231d431633a90c4acc719bc2ed566187922daab2fc56720c559760b5833d07f1596e13e8d70acb31abc27986830b4d3d360ad81511e99050e2918142acaf0fc407a424b849609141b24f8b82b6055c7c556558a3614eab29c0690952127ab24c6df04560d92aacc34d2ab1591e551831515c158ce1ca9556ac1f500c256555986960b92aabc4b10966452aa8dc15702b63bba8f6c39329a5474e0b5845303ad47061f7831e83030604aa350af88320c7218dc5cf2c1d092637d853c830309f4a768181049206047c44249a9e6545c7fb4181a9e60604857824d049247040b5831aa38342bc126954e863709b40908453039e075cb24865d0636109c17284d50ba248c425490890a9218ca857c26d238205ac85751c1808a09b46bd8d7f1f3e197418c831f0886113c8ff811f2a9e0d94113943ca15f0484229951b0132133c0eb41818302051c0b58e2d1de6474c7d882330b0a07b4b0b8f708303) (q (ReplayFast.packedGroup 6 0x364491888c9119a294455686a9098e414c36e864f1e721c5c7e493b907de1d7c550414b806a3ebc32985d11b2a3644136923126de1bbc35496690e1243c48298f392772157483140359b2a36440a58f7102be06e4750848123c222f401a90a51e72146c0eb85d124ea4c842ef80a904da183432786ef1f723f222efc5d10f6a41a429d8651247d075e8528f390a36057c0a58f7103723a848f0803514ba22fc17384af1f8a0a340548a51254e1ebc3da82b50aba2034834853b0dde177c37b8a631f921abc396845703ae2fc43c850a582963dc40dc8ea123c21204238815f05ce457201ac14b1ee206e475091e1006a20ac8529186a3c305448c3d3531e7100d6240847103723a840af82e7006a3ce48aed0530ba20abc1398a50806b057c45e84e9090206e475090a50f5e02a4b51828d006a3f1424785d1119649d2852c51b02be22fc45e848108e206e4750814b1ee212bc6ca8d91101a1714263920b0b0a4c847e2828d01521edc43a921121b63f22240c1b91d42052c7b884af1f7611b401f93531e72146c0a8938b0f5e1ecc3da880d105e41a427685c5090214ec2c286ef0bbe55247e241b982be052c7b884af015e4a548fd80151c763eec9a88efd00b24cf4a6e882a82bf052c7b8815f03713ee62af93b8953f15ac8f048cb9b2a36442c2932123e23eea0afc0a302be14640a3814b1ee20b9c13980a90f5e232c54f816b05552a7e0af814b1ee219446c88d950c9e1484260936f0c121aa40b587168c9f147c29084c10e5a193c7dc86090c661c2c99148cb895e3f1415785c9119620320afc14b1ee2051c83f90a502be3a8413980a90f6e239c26b88751f9218f432896351f89057e173809d02be05b42638f391f6e1744ae0839504e20ab454f50a5829615a47b8507f88e6009423884bd1f864d447dd8efd20fe15a4334507f8f5e4e240dcc1691d41052e8528fbb08da0b9c0dc8efd11ce3f2421c814b2c9e3a820a5d07f1f9206840a58fc50dee42840b7915c837342947dd81b9095e13b48868e3b09523f0c0309187106a473c23e8ea1000600d405792052735461e0dc90a51f76443471d84a929163f0a886d33d00760164b2550a5837212bc23888e709563f2471d811b214a3bf4b508f3920a617142e890771f8942964738fc9087206e42528fc309560b9c04f90a51d4243548c38fc4a14b38ec08d81a1095e424c8fd90a5290a464451d87d701ca421441b8ae315d6140c9c648438b0a44d23b1c04329fd06e6473903909a613547e48fc50aba18f437b90d51d42172483b910d1dfa21cc852908720d2210c0dc853d0a221d8a8aec71908ce2bb286ac28d29061edc3da887520d2482425c9602895f4354b5f84af1dfa13347e390d529c23ebc89e8fc909963f0c23984b30ac610e415c90771f8a174482989551e7144f62b393c0a0ef09d415c92092af641da87ec439243d43562578efd09963f0c25484a51c763eec02c803b21aa3a840b48f71235a459286ac4af1dfa132c7e184a51f7643547b89353282e3ce286ac4af1dfa132c7e184a91c7612947dd84b1283d42960a6907fa9ce3ce243cd505241a5352257c4af00de12c4a0a95451ee23ce482084a91c76053443c5041a042134c794c54727fd21e6252932b1f7512be7e1932520fe3dc42648fc71e5219647d786551f9218f42578fc509621bdc43c8e3b277e3ce40a6910d12a6457243cc4c91f8e19547e48f710ac63f1437b86591f5e10e431e807710f23a8482084cf02362b8451e8387214941065738b0d08ce41041f780b2a0ff3f0c2648fc71e52063406390fd264a18ac28f84ff20fd3ca679494fb1ee13ca67e184c91f8e12bc7e2928b1d4213544738fc90dee3ca471d84ad212647ec0a390d5087210d49ca4f299b2a3644794913d25de05cc7dd93131e714a2e2578fc5096236546c8815709ae159c7e49603256e21647dd87b9227a4d6c71d44af813e5b347b884af1f861324b608fc71d42461e32885d11b2a364426b855d02ae4adc7dd847124ea414c9908f390c0e1bbc9dc44afad9a3dc4b638ea100de551479c902102e6052404f84af2da2196c32e928b1f923ebc21c96cd1ee2158cb649186a51717ccab144af9d423dc403795451e72052425794d925163eeab68d2ad0ca25b3e2a184d6ad8f01bcb6696c71ee15b36b6694151f855b362648fc72d9715a4b6156c9a2fe5b2475093ab26b63eeca818e3aad935b047e1806f2d8f052caa28f38ad8b051c85056c1813e13247e3814b0ca2174479c84d5277e148c93a960ea7730544aae884f10b240bc3dc93892d463eec0018037277238ec6ca8d91227a12ac77e81772d7f518c7b8414b82965b04b5f56c38ca2135ab60c2a92126513428d8fbb265638eab5fd4511f6e04a404f81a105423ebc21883952d7a119c46e8ad32b870eac37595c2ad7b196c847414b828e052c0a48fb728523a82b5dc037015551a60b394688aff08a42bf85bead7305dc98c56b781521edc3da887520d257768f285eea23b09bcaee44eb82a211b49c5911d09d63ec2b5ac08d03015ace3c39102ac431e2488155a38ea2568a9b3c33326ce08faa02c0d32b1a02846548c9f211a011c8ce940501d6047c1b2824703c2084401986af21e15016069908d251255dc27984df280932a63359620993f1a1c33984f287771674a8143b58776) (ReplayFast.packedGroup 6 0x94aa6ec2ad20e1532e3e98876a57711c499092baa6bb05a47d1533182de02ba3e4c7d310b11ea60a687c902ee000c0d887a925314b26291935d25920664a349330a92713bc2789280a9174c849b143d1a64217ec93a43cb8ad2063499280c709ae0f2c1e884fea44f00dc91393b2a8ff174493a542989d2532aa12c05308e212aca8184890d5e4c8427792baa7a3129492b53cf8c6e18cc11685bea20f21643dc96a2984b014c972848a983f12ac81c455584f647ba1e8c67f0a3e3f0c2ab43cb8aaa15642908fc2878f0f1c1e583d707a231f21e5c3c718660f5460f43c787960f3c1e38c24a1d34f443264dab8dae1c0c9e78daaa17f0dfca534f33872a3cca515c32b06fe0d924d0c3d3078231e24c7c693220e4bea4bdc43d21d24bea4b8ca2b217d257e4bd898f12be0bb44b8498f85ee0ba44d0497b931e256c178897a98f70ecc1e683c518f5507e1a6835f024d502608d92e8a7d3393c9edc23900694efe2c580349fa709f47e953bd80aa59c26afc4711abd41ce2669072a77709bca3f52f387125aca960c0d325e5044e28f92c080cb019408944e38d4a1372008c3790021043608684e2a347132c8d152c581424b128e5c2752395481e90387aea7731b8c26353ab91ce3fe29d0c25714fd4e6e2b092a6a72b05dc9c5c56109da146c8a293972b56213a8b3c0d325e65012408d16726b5098681896b882670294054851b000620441308132a64700fc952531381a6058c2918173027d4c1e030872d222b18dc31982b70b5a445297ac46f2b994bbe0a884cd02ee47743d793590002000c9024fd3850209cc7e950358002001481a52c3a6a63d22951c03928494a2e34185a2a4f30a9c304523fa1d60b6a918d1f92b7a1ef290fc4391ff148462e393bc8b9713b40ab85cb2755482e3db879b24f1480683d94e5226947c6029941ca3cf133498351e18872046ca04518d8956134a8c3c629204945be01b82810d954576140960ca213060c9008524a1871bdc3808ff8a1770d2c16d50ad85f629fa0e1cf3b00c6070a855caad1562178455543f987f2100437083ac839f04840b581cea14b400c7ec8645200d41fe0ad92209f9300f40534fc782e6051c0e84fc5a1561abc34184f29f8718ac21487349f770dac9b34fb98032008404a401b8046006c04a4fb7ad520b727d7c68709fd3dc6a8e8fb7215a3dc47d74fb78e821d2439d8ca69ee31d6c3a28f709f5f1d0439c8ca29ee31d4466d4f3986160e14ae94efd9d8201847384ea1861a575271dc0450a4936560b794289b2718b4116857c9b231ee49ac48798a4e5642253d505094e01a49a188789b1f1614a064add8092442424486af0af2168a3d6c28d057257c2275d561028112be29180a12805062e816826a829740c482c4035895e00d47e3814b1d42173c6c88e3b006e364c6c78d9309d63eec56e84a51f8611bc0a58ea11b2238ec01b80351f8e1eb47e280a70f5e1ecc41b95cd1172554428c914909ea3dc42b4818a8f5b364c0a58ea11b2238ec01b80a71b2238ec2758fbb15ba12947e1805d02963a8401b80351f8e1ebc3d98837117255448a487ad00f614242858f710ad2135c57d8b0b0cb653926c9cd911c7613ac7dd8add094a3f0c02e814b1d4200dc14082731f8a3ebca8b8f7122ca46049ad4d9189d63eec2558adc941701a484a8a0b0129363eb068efc95bb052c75080351f8e518c26984d51ee2159c31e8fc915ba3ebca6b8fc50502520c815962695bb0aec13987f3087245ba275c14b1d4211b401a8fc7095e363c6c984eb1e724d4cb278f7089d7146c27548d78d1213bc27348cb8956518a45fc01500e648e4245464f8c021352164c7af206247e4164448182ce45c20a5d475006a3f1c7db81692142058c7b88f3909023bf40bb814b0f7a1f2cb374481a142058c79c804b20e209b40a380351f8e12040378fc308de146c7db84af0b9e0e542efc7d303791206025907104da42840b18f39028e3edc01a8fc7018642040b982b70b9e0e549d091e683af55140cb933500da561c06341b98b8e1904ac1414b895e4a8a01ac0352d8a3a840ab91e11ee100d601a8faf02963a8447386591f92135c2b48f7127d23f146bb86f71f6e1c6421a8b1915da209c58e874116421ccc2a293fd1612142c525414b82963f14a798fbb050202a43d988b90372075c7e142cf832e155a0ebc0351f5e1964a6784d71c7615a401b91491ee106e67e294f31f7600d47d7815f8cb253620a5c0351f5e1744329815f0c0e16140a58f390142148c93a8fb11f75052e01a8faf0ba2194c0af860b053e3edc09483950296235ca4993da829700d47d785d10ca6057c305829f1f6e181c0a5839501521ebc3d9902f105e4eec8f38efd02ee3dc483f88cb098d057e0a580351f5e194c377815f053e3edc0eb81b90e161a847e480a90f5e0b3c79c90bb072a4ee456d875915b90b3e01a8faf0ca6174429192c328063bf493e8fc2837317446ca8d91059e3ce482990f10e0a06e2167c15f006a3ebc14f8fb703ae052c32985d102520e5485d88d90dba1c5c39680a90c6e1ebc15b826683af02848c688d7072a3ce20dcc0351f5e057c14f8fb70dde052c32985d1095e430c38b80a90c6e18cc33e87af056e0b54167830520623bf42df80bb08e6000482992f51e71057e377814b006a3ebc32985d11b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x52fc49650c5973e2e0c1e08b5c937f182caaa936a932b107486247718ee226544df83bf12914756043898689cf139c3768688a3871afc20f95f6a19f106c360822d2bed43160a1819e940b107422481412305261e0e681268f4f4f84256471d84fe3ada32bc7391ff10f5e5db8b8b07822d8a125c229049504e61c084190272470c1a2424b845e432a118c15905221c043d3413988320e0419580e323aa0e9c33a8139233a427209dc5330a622bea09cc13b219e0e0420c83a7218a4bb423080e323aa420c09c80e723d20cac33a824b0dd219f48d893fd0e3a08c41eb83150cae514c8d243d78c6e16ea09dc38108320e9c86292ed08c21ba48d8881f01c6475409d93fd0e3a433c075830704560c3c865860b2cce1e242a3931f07ae27e4502850314590f5e47d9413130e27d41eb85e51fed504e28188e8a63f24dc4998503128d35c614a87012d6d34ae6b88d2102b234aa6b8c15702b635c2976c1c1038e475620c92ed23aa420a976c4bd2a914b6603680c2a50b036407380eb219623ac472948f2457140447451c38cda0e9a8b9d13714c214b452e513794d22c0c2978b0ca22b126427f50e996c22dac2968b5e8e3b078438e4209841254ba86ec38106560d94111821f2197039ca7842d184460b4285fc8470d1a1b5c85cc27b0e0538ee36b841126ee22b413a92ec882b1b641bd82bb0829226e44d939c9213048471d4811806e2042317c4c10ab6242431784290ace1cd2859c5d9098d36466c88858a0cb134c824c4d50ace198280ac4e923e13f2e28d91732ab93c8e2af86f72ab937a627893e29bcf196c7fb4d5b828e4d5241dc4cb27d64c1c27a84c124311f460c08eba8f9b00ec9428f068dff174416a80c70a9218da37ac06109964452347c6c920f61a8430345b1a6b6055c89b45af840242fa168c21f00650b3634786c684d31724a22426389da157c9cb41af8ca213420bcc09f20c904c62bc85a10cda176a067c1af215e1c0402592eb28e63d7c02592eb015e051c0d790af02d241c48598fcb202a076c1ca826d013a1bec28d86ff0dea033c09887d10f9a1e6c41d8d5b04c609a486582b70b8a05e479193b30b5a18d4847901e82f3135c06385430819033e1ca826d02e605dc0ba81791e46023406380c323860adc18482d1059a01ac13187ed0fde20ec3e794432456033c8478de71bd23794736901f06ca51641b385af0b62412280ac26d0a3642e40b981770df63c8c06390210612423c80a4f2396223c8a85ccfcb072a04c43e8879b1ab61bec85c90cb8cbe196480f50b9a11e40549c594d920113f2e42e86fb16223f2a859c7010df62c447d350af9aee012c0d792eb1fee1bdc5888ff8a0fb11cc23884ac9f030e547a94f3389e25032797c66d216515ee2bd81e69adb3f5425095dc9623197c8474b098b92076c2f790dd04d129f6b12887294973fdc1ca8f2e90cf13b4a09853c90474de4166956920420b542a38543094615f4a0147a78fe21e5441884b91f011e560208d6c8d6f146caf946658d0619bc279440d8f4e42020d7c40d035d192e41194c08843159c38c440d9aee012c97587190cbe1034210864b0ed2135a325c5670f29108638c877b09ad10366bb804b25d61c6432f878309ad0b2e44088b0846b01dc09341af8c962c7402580af20e20b9c04e81af163208d454b830506222b1457683750eb62c6447f82cb162a089420688951102193430886170afa2c84263854109ad103636392fb0d222b440768b028597087430a8664846b2bdc0d78b190c962c7402580af28e641c46bb92eb10ba0b9c0b4809d04660de411a8b150436108456f832514960c1c5628615081a199439b87411642107c232834f05961adc53e46658c9a21fc43388910b6619943634a4b9aee51cc0d7823308422b7c3258b1d16322bb43ad88970ace1e5a44bcff9072a3d8a210d083084242ba11ac235112d06be3258b1d11fe51cc6bb809d035e570c56f4897a5b20de411986b511fe0b9c58c80351612225c1af834d06b208bc116908301c200cc562831d21022b7c52580dd081a11940cf832515a21cdc53e931f25f5225e44b85be961323fca6c849b08d600cc58880dd03de2b4244bc03511fe19bc2bb8b1103de2b4406e834500660df424d8aed0eb6225a11ac2e7042e08645628309060e2c64576875b006a08d444b84a929b23994ac58e54912f42242e08b110c2243a4a5c464b8c962bda43ec1ef0069192e42e8d7729222b44025907125d60b9c0b48897152e0c4c182831117ee2c645628aed06d22c2458a861521722c44a0694bd10ca218c865887d2982193432584352b4e3e42584c38d044a096425490cd0cde41f244bd49115a200d40f78b1108d61a8c252848317e22c0c07a8a4b021a141458441af809641c418a8aed0cbe02bca398d7702d22bdc2678b0d0eba3fe479983b1035e2b440718a4a8d6f51cc0258d7721062b7c47f80af20e221740b4809d1632135c2b3889715da1adc7fc87490eb62c8458e96a70dc6424439a862f0639225e183831126f64ff42328ac5152e2b4452583670712086407d8b1d0d6a50b444b92fb0e82142c590854516111ade1d88ad101c652445258b1d034a1d6c79942cb9632067c26b80b50ace15242a3949529922c84584836714961adc30b82caaa93420c1d380d30a4e4b12a73c3590696) (ReplayFast.packedGroup 6 0x3ac530850d14b908060e6878308cd07fe32b80e31762195c07180eb03fb2ecc52e4087859604e48e1844b0cae2eb40ff8201029e07f40438121056a119c32d878c83fb038c075865708960e04093844d1965021e0fe80e306ba03aca5d808706850b2e10083810d4e440c3c384d6810f021c52d420183fe038c32b844b1292470c0a78139039a27c423387370f12294c1c080eb08064c3416583c117722e845da8cb507ae2d2c10094e7011e2e6a1e0c3c114c90f5ea5b888d06f61c921e0c38101d6100c98682cb14d6178430b89011162220432342cb97222f2c5bc8ba7176e2f0c5e386d90d36185c39188af112252dc5a88127011e2e7a0ffcbad01c6195c4a491c3029e04e40ff858507822dbc1eb893b039a27c4233860f0e6e105416585e71fa63ac2165cb6d16ce185c48085e10596192249dc0eb29822dbc49d852d082b2e4412f8b6a87af04e44a48657175a038c0a791c303fe0f04138865701c629421e0c0eb1fa20f041eb8b6b16be2db45ac8b5516d21ce47fc8415113a14b4a618b6087af0f5c7e84b739fa209d47fb4b6394d229ac39c8a668ee30ba452743c19fa216141c086a714a209d47fb96b30c1d07fe5d680e30cae25248e1814f027207fc7e883c10d4e52443b8820525e60f5c5aa8b3f05e22d9a1e0cfd101d60e041e0877197162dcc12f8b62878354bc10283c107af09cc75d43c196d62d7c5b68b5916aa2da459f86970e72105444694b683ff038c32b844b027203ac1eb94c103fe0734226893b110a14341e041ff870254bc0ff80eb0272195c071877108960d748e18381024e0d0c04390c487832e3c5e383c116d12d868a68b6096df2dbc5bc83c116a932d63488697178d32ce52e888527e92ece2868a66975b038c8504bab978e2eb42818ba692772e2449d8bb295b33fdc1388eb093e30734ae346578896107409c81470282195c0e69183028e112c94a93f88caf051c225841d0272195c0a089f123052b5656a852f0a6232d256accb30a663322273c1e30d110d0e1a180d901ce0cac8659513097a12fca4784e693e3051c32b8381252a049a09dc147027644da4cacfd102b6054c73d46578272470c225841d089a221407594bb0ab2523c32b8531132a1b7486849959606143458e4657910a2b645858b0f0aae14848688b0d0786195a225c381029e112a4a4c14f0702106c225c4612bee07340e095de868b09f491e4299883608acafb4243838226520a7c2990896133c1c0824301d654bc89a80d901c642844f8814f02720d14a64844b061e0c541c0824301d654bc89a80e3214227c40a7813920c6031c98f8a630302525249dc3c116c1112e1c0824301d654bc89a80d901c642844f8814f0272112c1a2c45f024e02344ca808d26d65ad41a287d0926f01ccadf444b8702090c075952f226a52a4a4880e32142053c225893b126224dc22493f91283401cb5a8ed69277107c49bd61d27f924c6a29874d0e722f12225c2432922038c0a78a668487053c0718243110a24c42258a669263038c0a780eb14b9116e06c80e7060e106c86e444b8a1a112c0a780e314c1112e1218885070203ac0a780e3068624dc14c81cd130e475404788bd2196133c4984243870203ac0a780e3068624dc0f480d901ce0a64173845f024e01dc04780870706112c22d878b0f0624c40198921128225241bc801121c6090a498c0e701d607f40f096450d864fda22dc44b070203ac0a780e3068624dc14c845f024e021c09c80d9011a265419589312196078422d86c315a924c6498850d1271112e14c838108be049c043838301d6053c0718343126e112c1c08343126e0cac5d289451762432c28081e117561b0c22d444b85320e0422f8127010e112c06c80e701c6053c09c87890f161e0c4a28b8f178e432c0fe8b6921ba0f046da49379266523c49b85030a02251cb10893a95ab470c2ac4345868a3a4a502c931128a140c49a49f182720e0406c80e302820704a168994829f053c0a3813902820704502414f95aa051ca2c8ad513e20a648c1844901ce0364090907d268e43746da8d67029e34e286ec3812bee4374b028318a68f2b540a3865d268e52e674181531d754d1e7a6815b268d516607380aca827078410753ad829a3b8a56ac3152c3a051c50290a1230528160a3813907020cac06c90a1140a34acaa495f693e3028404e80eb15aa460c0e689f095ab028404e94b92306117c8318718853304e4a2c80e3053210b452d9647077e2b521a2ce7328263a0a14cd4f101c60e041a281392b0e07340e0845f02823fe414c8ebb1e96157c9d65587870253c409c9459068a038c14c83150cba197c75d94c91d7a05048c18a50ab0713348aec5c722b94d1e75d8f4b268e054452855638fa23fb2a78d45901ce0c5407180ad027253c475d95630cbe5322ab1c1411e96054452d54f1a8b219ac35680e7062a038c05680d902720e0419590c5140a57dca78954982820704aa98994a9e35164356813901c6039c18a80ad218a460c0e684d2a9832d7c5c283c1174d52e60e69182a92b4f54761545989b2033c0e680e301b204e41c08127011a26540a0918314b54dae7a98fed1f223c4c7c0936aa8a72f0c5e3874117955116a218f89029a3d2aa21c15902a63cb2a16c08d024d504e1ca936b82ee2cea98fcfed1d863e0413e8b58a5db)) (q (ReplayFast.packedGroup 6 0x140c66341e586c201c41f48a33146a0f9462a838101ce0364121864680531dc432487770f1601c42238737039a04f41f283e7075e104436c852f111a14c439188ad102e4dfc0a6815104960794afb80290442039c31c80ad1d2d079635886771a420cf414c402980e20fa41f2878b0eee111c22a8029039a0e041b0812700e20cf406c80e70eee1e2c22381cd01d604f435883e507ce0fa41c0832b03ca087c14c82430c723a5a125c7770f1601c4223845507020cac3609029049514c61c1807107d2185c30987890a6231d48678cd48f1301c41f48381162a0cac867902917cd1dc632487770f161cdc075838300e20f741f487890ee222341bd88810a66336ca4b8c8e910332fca4b8c868f13335c2998cba8ee319243c5807101d60fa41c087710f1214cc5ff848d19551e263c58c09091a32b23b8c07107d203ac3c587710e6e52da3b8c6910d1a32f2324c071075e0f9c39b878b07020fa41ee83e5070603ac3bb86e50c922f045e28bc30a5e223434694b7169e12345ce4649870201c41d783e907ba0f9c1f2838301d61cdc3c587770dca19245b48b6b16da1a3436b84110ee222341bd87231202184c5aa90cf16c91dc65b494b7167e12345ae46498c920e0403883af07d20f741f383e5070603ac39b878b0eee1b943538bcb0e4a22343b88b51091a2e7a392c6d908220dec12f872316f2184c8678bbe8d4f1b5c2f28703196a1a345d24649870201c41d783e907ba0f9c1f2838301d61cdc3c587770dca228c452889111021a9c39287710022097c5bb90cf0c911dc6038873701d60e0c1f383e9178e14c45d3464985ee00442f28bbd1792184c324472596d200445b546a7913a0dec195838100e20ebc1f483dd07ce0f941c180eb0e6e111c3c587770dca1c943538b6d167e10449bb90290c262d92392cb51179640a420886d90e46184c5df46a7913a0dec1c08071075e0fa41ee83e707ca0e0c07587370f161ddc372872516a61a9c2089377219e184c5a64725870201c41f3848d14b51b965ac8b8d17222e4c5c28b8f0bca1b5465a8703114622440088b43091a2e0a353c25f1681092eafb822f04951a6e17b83790a6222543f388810d36318c8678c8d0436090403b89868d370bdc30b82190c9209ec966464784be31da298c691296d14be1bd9496891b023c4c3444b8912169a10fd48f043d0a666ca95070b51090e20d82990dbd087e2388477137e16a20fec6e520b904f6075808682730ae44aa408b8b9241da043c139043e01c419e808b01ce12341f283e7015a525403883e907ce021c0e680e707ca02b4045848d067a036410f83dd0702049c09e8243028207f47488e7709da2e845e7812b190907f657e84ed1cfe39c40a68177167906560a093270486065425e81fc888709d44b84403808602b21ebc2812c99087e1c08531039a049c045807107d20f9c1f2821f0a62073409c83dd01ce036419e813d0486050452d81571e4e0a4cb28421f956229442998aa4827b0234031904d2101022e1c1807107ca0e0409e808b130e191a045c13d043e01c41f283e707ba0fa4047808b015a14bc0e69503099e12a406c83d7011a0c640a1834308962494493845a87af0e042348403083e0f5a09ec13d0a6204e403883e507ce0f741c081cd130e022ca269503099e12a406c833d12e2110c046869b028623bc1a1844b127a437234dc08d006a52540c08293200514c603883e702770fa409d408795aa021a09ec07107ce0fa409e81cd027514be87485310a5e3122298c5330a6230e209ec2e7043e01c41f283e707ba0fa41c0812708d2039c06c808f0806107420f841b015a04f41eb83430ee2294a10fc0710702115c093808f043d195e993887924c114be2978c408c8f2aa4557850d1549087e03883e507ce115c07380ad067a03641ee80350286087a014c02910de257a125c0710682036407383e507ba0fa419586c1219e57dc114852d0c8e1bb4878824b12be00a2323c4c528c114b626184bd00650f5e5588aaf156629fc346873907ad1136a508e8a889735fc6e08d391ace374c9918d54882b09cc4b841e588ee0cacafb919d03ca00ca1e0c1cd2535071e19e81e7219504e61c0807107d20f741f383e50272470c0e395370c1e365419e93270cba095401a821f843e0d0e1118e8302ae3cb20e3c1cd0382071a115c3612aa504e603883e507d2183c32e8138844705340a88e92827301c41f483e507ce0e04075813883fb01b40fe41398c1e0d6409c813b827645ca10fca4f14c607b452841fd86b20d840fe4201897e18320fec09f0dbe42020e3d5370aad053e01f926704e6302a09cc1cd0f1611a2043cbb7174214b45d74071829e0e04043835908c2073403880eb043e088c07380d9070604e401988eb11f21434471413980564a12038c381029e021c1ac8461038e070409c80eb065607f41a194a701ce0364038814121422652038c35908c207040f084630f021df43b581cd06c208ac1e0841500e208042ac4415a97600ca1e0c8f711a20bc4463422b86b20d84115886f11d61b7c472839d8a1a23ea1a1c1fd0702053c043835908c20734075813a8597103c1ce41fd8706053c043838106b211840e381cd01d607f4530420189fe147c2ab41ff925a24bc01940878702021c35681ff0efa440a0ffc14f010e08040ff80e30cae) (ReplayFast.packedGroup 6 0xcac62c8c5f077a1c6c6344455865a0cac22d8371091a31746318c7518e60ec43498454891b0dc4196832b091a31c46308c5b04360edc34c9366891b0cb419587512b463fe41db8c5688b72f7c5f295a317cd115610d936688070de420880472c7e18042c2863d054635446ec84031a690de609e863d06aa0d24119867b04b6515c1bc444b9aae369c1638d4886f336846ee8d5106f2373a223c2c1099a4d12208c0472b3d052e030814a881f0abc1fd43c1a5ea1eba1bcc06109960b049a242fd86de263a14cc13d0c7a0d541a982bb27760b745e88be920de180c3fb8be70e7e0bf209ec6510cb204f20cad0450d9a224a0a7c58b1b7904f632a814f1b4251d409e413b827600d209ec6730d021c54173834906a6118c6f0813d1b65053e32c8da1053219543288659029e18f46ec819506f208cc223840f05720bfc3fc87f722fe1fac81883c086f318f40a786590ca2195414c81951bb20cbc1958379008e08442c28411088f350c68c8d1f1a3643f2208c403081f356486a8d4686f300d431e814f0ca20a646ec86730d0a168ca818d351aa236f42c58402832b37643428673032a08cc1bc85a32a0634d420787b3105e00d43f88dbc881f508c7e4803f1b190656340867306a60d241958331008a0484077814702d61c4c2318195081e350c09e8d28881f0ae4a244379808e565c25591f285331954328829906f23762201d04510da21dc818906f0f720f0681a942286f308f469a91c70f6e21d42e492091bc10b2e02a959e829f053c14cc6591b41053e328814e84971fac907414f85ce0d541a4824b0596053c12d95970531053e165824b0ce60d2432a910305ce027c31e8063225e24a431588cd120623ec15795971bc234d46de82330e8a053a165c6730d0a092c2d082e706aa0d2419582cb008e09541578a7f155621f454e42cb8ce61a1412585a11bb20d241aa82e704b618f46838d351b7a3c1c2e487b710ea55d4b4a803484970d241738355250e096c12580550531092e9438dd90596172412542cb86920d54173825b065e0cac108829984820abc53f424ba50e18f42c28d07269634d2121c16d23f509069ed823d86aa0d4c1a483572c45085e026959e83672b441d88ade832b35646a5813d886659d209dc2b92cf2227a073c599257501c631a8734805309d41408eaa802301c41f380eb027607341c0813d002200a410280e7091a1352073c31708d20d6412a402980e20f9c1ee83810656039c06c81b3032a01c410b8d95005207341a141b3870201c40e680eb002206cc0e380e7067a04f4358835d0cee11a4120844a843f148c9934217836603ac09e807101ce0cf4267848908d506ce09e86b100e20f941f48381067a06cc4c38217095611aa10bc60b095615e42d341b381ce03ac2448071067a04f435883e507d206cc23541e58e722a62014c02900e20f9c1c18a66805301c41f38381039a00440f281c7083611a40758029124624845a3850316921b0c22d402980e20fa41f38383039a03ac10f8381002207940e3802907ba085c5c88bc3047a24c45e594b70e4a223211ec5451755085e03883e907ce0e0c0e680eb043e0e04008841b08d20b9c0e390cf07ca0f741d7832b04861afc8e185452c76085c39a86d3047a1d345d18503175108f61bc82e7075e52dc44a888f0fce211c85c823c84870de410f8931296e1b9444a888f0fce211c3538bbb043642fc11e41e580e20f9c529802900e20f9c1ee81e4848301c41f284cf0631087e65a868d174d079612f8a56805301c41f283e7005229420e3c41b061e11a2014c07107ca0fa455885330051021639c8ab2805300440e680eb070601c41f283dd075e0e045ea8c3f18560de436b802918861ce404282cb26fe2f340a68151083a3a646bb8468810b205c4569496805303ac03883dd07ca30ac1928383187e1ad41d791c30a8a152410b8c37179a103c16580ff0f3100460e680eb070601c41f283dd0e6e11543c587770c921dc40148533010a071c36081e517aa310c61f8c2b187a00442088613293e22320f2c53307ca0f741f483af0bca087c6d282412aaa4c9c6b041c7810a192401485330ee21ddc038844708aa1cdc0e680eb07060f941ee83af2bee085c1e0807703ca179410f8241038e2fac644801106f243ca0e3c2430d1a330c0e3937f196e205c86788ad120231aa121c6d70e0636ac45184111122330c0088c04848305340a88e8d1b2a3dfa10fc2f705da30046028beb17c21a348678e3b0c262ff20f2cbd5188630fc615801106f21b543468411111a2254447837b0fce211c39182410c821c0a042c1cd0702049c1c08071088e0cac8148649005214cc0758aff00e20f9c1f2840301b2039c1c0848d0656192401487710eee1cdc0e680eb07ba0ebc0428195068502162018533010a2c1464081c78822184c9bf881926ed02160a681511a4100a6038844708aa03ac09e83e9070200a44fb89f903ca300c10280e701b20b44afb82530cee02140e341e580e20fa40e680eb0e6e00a41ee8c8b0eee331429787e5070633041f28c410ee2111c1c082f706f2049c03b8241042e086cafb86c1197100a63b8877700e21cdc1c183e507ba0fa41c08029185a324464981e50d362fb20f2c07107d20f740148381091a320a014c77700e2111c1c183e9005233740f295f70d86))) (q (q (ReplayFast.packedGroup 6 0x157422f86cf0f2d08f611e85310b7a005c2f285f1865e09646d08823095917960c08da08b7b418c6d0453184b219cc343832b06625a646d0832f06920d5c298959d024e0724831453184b2327a297c5cf099206f2225cda1019e112a22dc5c7099a06f2134c27f03b6162c2e487f10f2a418441983bd04d10c6e13c831a88ab033c696432f84b20cbc6de440da4fa1eba197cda12d6a0b2a190c0cf1b41096609b94cd04b236841658471026e0d541a9834906ae014cb118035006e4ef46ec8321013e24a426b80570ad20a046bd916523021032190cda104b200d49de8dd905960d241aa835706a6588c01b8cdf0642354411e84a51b9e1ec48d1425984b23682186c293254d0966165825906920d541ab83532c4604dca7d8d51102235ea12cc1e9059604dc342867306aa0d4c1a4868706ae0caca6c84d709fe373c2df962304b21b3c1978569024e35ec8aa811b061a376451c8a47146e1bfc0f5918e881b5aec0a4814722e23592197c79b0f6e15a49ad8d7a86271cb43ee430f829205dc526430d9626291458342cb819e34d214cc3550692096cacb424186560cc4b3680f4847b04dc26a41c5826e135a0a7c1c5018504de0a78da1026e09bc01a823d0162053c09b968d1a6908f611e814f026e09b41aa834904b6090211ec14f026e09b4b46944d1a69053e09b865d019e053c11e827b1a7508f609b865d029e07a46c1414f819e19cc32f86810cba04dc136832d0656053c6cb8d3b04820c5c13e8ff70e260fea0a7c65f0cba1a043398713019e197409b826d065a0cac11e8241062e0fec140814e84831a14339832f0656082c10680550b4108f606781370502348a10bc29329e636320a7c27f1a5104de09b85f0827b00dc4e341378bba053c04f8217026e04f43428681047a0c249bc865f048237846e78d3508de0a6414b85db1b6610342de85192b9a21b214cc23d048200d469a814f026e0c249bc8dcf06920d541ab8353011a588c8aa95351af509060678136847b08f48498298847b053c09e867b042e171c2ee809f0c7a1a143408673047a16142d084710a5e176c26385191b9e11bcae691d8847b0d2433981370cbe440c0a7808d06aa0cacaa68259048208f46f04241989a2f6443e8c22847b04dc0a7808d06aa0d24195954d04b20d4c340813d0cbe1cd411e8c4f184e21f45ee423d826e053c046835506920cacaa68259042e171c31e87390e8608f4196832b006a34d401c8c21123a4cd42b48342829f085c09b813d0d0a1a0433983530692090432e865f0cf61cd488182cb1aba51342d195030bca37840a78c4b189e313430d8745182a0c3c61742cb826e19746ec821705960b1c6a842cb826e0c4c18a8309048204f433d83530d02197c39a865d00ee0b2c0f482970ce61a0438a8349220636cc22a845a85971a1433985a32a060b2c0a7c14f00690b2e1a486732206319c6368c6f0e8a3782151cdad1e0d09061518217026e04f4340867306a60d24196832b0cba197c39a9103059614c402a85f11a6a09046728d15061a0c2418a829719f21c5437c82c718d231741d88c62861b085c09b963f061a0c5c1638c0f18361d1460b4241826e0b2c29882410b0a085c2f885c70c7a4d2a2f8c1370cba3762298c1370cba0a8c29885e5a006060469d4531854636f4225d4f31a690b2e09b865d0546085c31e82cb06aa0d4c1a483571bb236f4b118d35122600d2165c1370cba197c1a98681027a1cd402986730d0a168c1ab848b091e133c25291212786154a151c1370d0a19cc1aa8357053259cc03a885d094a1fd432e85a2853336f409b865d0532085c31e8041232e376214cc13710ba00d2120c05505960c4cab34217827a377209bc13d1bba0d4c09e821706aa112c1a9813d042e0d542988da1026e0d241aa825b0546090409b865b1bc20d4c340813d026e196c39a8da1053200d2151c2a32b3d14ce85a8c070e7e1d443ab8cd2826f376410b8353027a0d5416e81372762031c0b985e51a6a146c0a8821706a604f41aa82dd225e36842f885331a2117c66d0813d238e1edc60e879b001a41446ee45e5827a085c6d0813706a60d5416e912f2102005431e8d35065a179499a8cea8bcb0d541a982dd06920d5c19691c70f6e21d43fe90450b0a179415d93351ad51796197832b15360bfcadd82ae826f085c04f813d0d0a1a041aa835305ba176c2068dd9042e0d4c09e835505ba031c8408015015e04dc28c85e48a6714cc68145e5842e0d4c09e835505ba420400a80af018e051c0b993b11b4237746e78d650a6711bc26492fe8a630b74897452f894a51ea225c0152d3d085e10b8da085471804b1f42178546085a201c0e501310de6783902b208d0a8e09e867a842f0de409e863d06aa0d4c1a483570806112c32d8ddd1aa2588c6ec82c1099a47e402c93450f7a1f0c120917f09421ff41808f071a6a085c02685852c7e17c489482a3076e36ca225c403027a14bc267835506a60b8c31e867306920d5c6ee8d512c46440c6f0844b00b2173c55f8ac30e861882297c13d06a60d54171844b1575100ea2b8403027a37746a88dcf006a12369dd879b0f8643d2208c2af1535100e1bc835506a604f41718349008e1044b1f8601080637746a895971b660b04255848d08b647cc230448d865a0cac55a83b1156d116e3408673065a) (ReplayFast.packedGroup 6 0x3fa259ac63d08ee00942398b352102030c8e884d70b86152480b8b3791e6184c4814b3588e611c4800881903023b42184c0250611206656f8b351032237400e9071015e4baca424819966a206415082a916712cd60678adf166a00740579071290a237259acb35166e51c47fc4b3790ba2cda59ac0cf166a2ce659b8ff8966b007459a9598966f3fa4218935c966b033c598d47505592ca600e907107d602ba58ac4bf053e208a56fc56915bd2c4e0b680ae95bf11cc56f847124b92b7e0b48ade960f0074012948695bf3b5c2389007126605ac56f4afd89da1a0256fc5691266051c00e8025024202448489351007e00c400e8025005e060414480ab0f6620bc8e7839d873a23aa507c5030a222442499c471003a11d4017812128b9070e26781c28dff12b4a6b4657801a00248179031141d0f8604f8521216506ee1a781ba84132e641d883c9172108165ab966116b5062603f9232827f00bc09f83e1028904a62e886fe80ff167476184ed1a7234d42ca859b0b0a11ec4158831206241a403f8e930ac22bf409481891ce6081410481591d7656b432b839f280a224e8868dfa8413028406985611d8613b40288d391a6a14dc25885190f2e4b040b991c91bf65014ac6919d126603dca9d8208840b1584276847b106241a4415814702ca219c29b8ebb0a321bec76b94190ace44343348dfb09523b2a0c4c5611d8645c40a3816510ce3aec37d93351dae159c8d882ce80ff167476184ed0b0a11ec41a809b106241a4028859b112639cc57f8ed70abe2b7c102807f2212048c6ad8e82824703ccaf780ee80ff08cc69c8d35022a04840918dfb007601fc02b96a9210208840c44adf9a7234d456f82a5287a2c1401181e12d52471257fc65b298d224e2ce8ec309da161423d8835013620ac81888330f36545c7578aff1daa1744328927d1d9653f46fd803b00b24f248ed8233022a224c5828ebb26a63a0c15c82711eed2c16028833d054a05ac8454affa3f243d46fd94fd1d952bf6741834326a92b7e75d86fb26a63a0ca5c9654941f05dc5074ad5958616ea568c51b24512b0e49790890c652ade2909430956b3f74552c2b91e2d0a267fc82891fd12a7678181811e2529ae8568aac94cf0d642df90ea94af09cc3e64a459102122a51cce89029a3a62519c7330c6d223e07a888f2921282e1fb92248b9b169c14d85a0888f19041468447058200042e645f1871617c24fcc385062e3ad24fbc217038a09646b949f18d4616824eccb290a1e144c61f49bf84ea3a3238dc71b1efd26564d3875113490b3e29182ce907f504441f498f89061abc26fc4df09e5102620e841b018d03ee07d8409101525c620d830b08d1257e3bf90ec8b5f0fcc2d74949a7724dc249ec027002e03ba49dc69d03de4d9a402c805295924c61be83e508c51c9e3939570925f18cc11686368f5b1674304429d853a51322bfc57f0b7e11dc01942498ac60922132c28d05721eb42e4800500020994816889290bf0ae47ec444384da513420ac443082a217c751492d84fe2dca44ec0490911225644e8894924b146c0a982912bce14e2491c5c9138d1bce01f86f3284517c611085f089cf1c24388923b0b3a13bc27387f69243332c66687511931244e5868b0b0ea22b9a480c457153d17062e090c9045e4202471c2b920f11b0636186c1093922c6329936e914b16dc2c148a387f64f747e8489d913a30cc39c8c30913b1d1439f8c50912b315461a875118a5223eb2b80f091034c84a3f484786fa0e1410848238fba182a40cc01d20e1205e3ee82a504011fde15294b28fd31aac27947058e0a1c2c87847e7857626723eec7090e2243c23e1d4e723091eee11c80390d991ec61ac834b04b51e662e886510d1d0c2618490808f2f148c09f4789858e09ec96f4777894a41023b8c28d208e21b443b90310f7241640009422889b012450543d787ae1132392c71b04e23fda38dc26d04e63a541378f73009a566238ac51f098d16e6328963680e701cc2dc90948dff194431b46e58e024cf427693a88daf1fa49dd46cd80b24f243dd90588d97172413f90748d6b0a049a546a78b3a524c91d469b8cba1bfc831468da9c601f2343d33d249e20aa342c2732d2e499a340c03f02a219de28d93968c93014c247811301cd191e5278a6505f62962310c3230812410c2f24617867a0144ad845f1884e563a2f2c69907920cca2dec6a529f114c602482d113b1145e1fa90d0826b04d40bd445589d2363a225c0f101ea0cf40b842638952134210bc1c504b2368422a8259065e071467f803704c636846e181370d0219cc10b8db10e360a54380815b01561ebc3da90692d0e358c28d8f231f963724365845f153e35346e2941525ea36e210bcda108a609640e2832f19fe00dc1318dc30ad2474c0b581152d12074c10b818d0d963532190c6ef2451098ea8b8da0838b368406781c51b42112c69d9517038a0d5c1978349024e0c842988d1f023613b412c86730d0e0cac27980f3267a15844188b351082159c28b82631a8514c60e2832f1b42033c6704263826e2cdc34086730e9a1d6c59c8b3107de1c5a11ec6070536169a0e2c44b065e36841aa835306920d5c11e8d0d0302027c13181271b02046c51e85f10389098e0c0803f026e19cc1a4969d1ad213b40a8851b2be6098c9cb86ef1bca)) (q (ReplayFast.packedGroup 6 0x6247ec84bd005e0e8c79c8fed08c6426c20e84191e7605141828f8113350e8e2388dbd1b8212fc25e801d08ea2c4c15288171d8650c437683a307be3d4c1398151124d26560c484711fb236f46e0813f097e12f423a8f9108721f9c233846906b2106412a86ed2862205a3f3c13f13be276c39c86d113ad0f6e238900503123f6409f899507b63e444fc84390fcd0f6e0c4899508e240147ec83db031211c47ec84731ff60074012802f0eea2c4ca8095e91d863d4c789815124892656214913287b711c401283db058226521edc13f0da20f6a4b0c96f08e2009420d841f083a25844bc946f0192186c55249758e9a25d242fc47708e643342df822d12c211c40c4802510be26568408f12929b0d3484c4943897e11dc2398a66927f0734077481f84060952347c38d16a1185635f86db21e117961b485e48b9b3ce43ba946e838f12fc4fc8385038e18ea1edc9951339062632e8188877f2c544bb423d88ee11c4018801d270a072635185a6831328840e4823d097e0624304860705360a841ed826d077e08f42388fed200a00d47618b4b02b6185481e922087b712fc51081c9047a062430482a1053609b423b84730b7611c40128fed200a00d4761815b244224fc3db95170f3605c48f795451e2508f62388dbc831312fc09f81c9047a182c6af83bf144211d4a188a3903110efe2388dc0831304fc0e4823d1abe0624144c031003a2214a92820a831312fc09f81c9047a182c370847308ee16ec51084bd08e200bc56f8189141e0f6c1448a3113821d6450a8fed200a0efc1dc8f810c2a25344db81451352109c9bd43db943e1d04511428988e2184c8024189827e072411e8adf097e182c3708d5f144211c400e8a25145226ec3a2874313a6282412f89a308360c2ca99907126f606241448942847b11dc23885cd0c0a1a8c4118b53168e08f4182d005058e3c4a11ec9a3134a1d344d341c9944204fc25f847108e6194c9e5868f1b7a0c140e48ac3147208f44a588230d621abc20f84650396073407941c9860a11c43478dbd08e63fec5108fed097e194c9e584bd08ee00940178609245e181c13682a1294e00d43778ec316960a2491087b70f5e207481883db039216fc1ac881f13660f647c09545028a58f478941c984da04fc25f90eb0c6a18cc40f8307039226cc3ac89d6860b11c43478dbd14423fb425f8653279604fc23b8473069a16fc31a91a90c660adc789823d16a628e43568609245e09b41508307060a00d4761839103b60a249109237024a39525a9c4bf0c160c1c411423d897e11dc23890f10db608f4305468f897e194c3474b51897e440488186a30c0d28e636d8950944311c46e0865d147127464e88a20962b25943a8897493a3287c3a889d093d3270c4f4875113d528e614f82e708e200742398d5f162a27dc987832f19fe36e4119805d25d634b4935935a839312f400e802f0db646c491289b301ea03dc4e681c914712d3636d8a0e969709b409f8a171696274c5a68a250e8a28a436d91b121a226cc4d84b4da9221a844d890f10dc226ca5a5c311295225cc0f789b0969300dc783917f2345208e4118a27144a1d444e94b47804a0c1c84049bd8a7223da4a5c9bd141a28443a68a08928f252c4a1874d128d26f64de8a270eb228b24dec7530e9e28924d9c13f0762260c4dd87490eb62704a1b89bc87b71bbc09f897f07b626c43a4875b136e50dc4d94b438db6283c514874514492b7e4cc89910e82264a507ca0f0e921d6c5184a5794ae1d243aa8a3494af28a439f8a2694731524ab04a0f93be1d044eb48239046276c3a689d690471d6c3aa8a2c903304fc29cc8fb0e9a23fa184d55f0a710a2625e8471005e051c0ad929f02a23d2209fc471200e206476b8289026e2b7c1848a0f1fd2295c09f84bf1f4639a46f18a3920350a265078a57027e2b7c25f8fa31bc2378c80d882305112cd61399254941f11cc52b813f097e11dc012901b0302197430590812d521a6c47b82e10b86283a52bcb3514ae0c2456f847116863e5c9578e5a968753cc59a4a5788e6404251cc2890fba18342c28a5692e3132c1324941a7d613d495c428985123fa409f8adf12e23fe2184c941061125c6233967a92832064238897112823fa24b8c13f15be238446684cf11ee0be417682f711ba2344463838512e10c261848b07117711d423988fb0a26141c45d93fb11d10c26018801d004a00bc475413f968e206456f8e99168613b42398ed111ca04fc700803b235a452209fcb4710322b7c74c8b4309da11cc7688309097a11c45a588c1147204fc9608173280a3a9c020847d105640c498c8b491ce92d2e0a381651d124e2c9ca81731e7639d25a4c197027d2d1e1369547168504fe25e813e968711c48034b3d8a364bd2507cb3720390c26507881908e2250483e83090c7a135259cc09120f920b601b882c966b206476b4a0f9ff2206456f8fe908ce2cf41848adf08ce3fa459a8ff904da59f456f84711f2e4a5c3d988b90f5e40c431e84d509ae237417d82f32326447c463903b1c62424477a8f3b011e23ec2a38a0e86132ce47f4830908e2401c40c81811dad2cf6b3e8e9896733fe456f82e708ce23742188fa2966b3fe456f84731f3a2cd459c847310323b44238900103020c2618488f6966b2b7c2398f9d1ff22cd459cc4672cfa) (q (ReplayFast.packedGroup 6 0xc1a0bec4712005059e46081890e320fd41fb8031003a1a840f582130e261b6c2388999136e059c50d85e302f907ae23b84710b41059e35081890e261b6c460871907ea26dc1fb899900621b1409f8471003a1d8451488b5200646bc7ea938512f23cc40f58167276a3cda188c6a103121c4c018871907ee1b6c09f8471003a1d7c3a589991452400c8d7938520e23cc2182c50513fd07c601484b51fb507261f4906c838712fc0dec41b2c8505f60f88fbc810f1f7c0de4071831204fc238801d005e05f45948827200601c404381c307ca24fc269893320f9070e0c4817d00e2114c238900316520722043c45308e20fac1f781cb0052264c4cb874f131101c60c4847100e2400c0be8b29010e0fac0e483eb07ce11c48018b29062e54cc79888cc810f0624038817d1652070c18a80868387062423880712006209c0be8b29027e070c0e4c0291199070e1f283ed003a00bc47d88ff0e72240c07783871d6901c647b817d00e20fbc1888b29031211c48528453010f11c40e4900280e3209c09f8539097e0c440be808707ce209c5948189027e11dc238802508e6289c512830503861ce42d0833f018628a433690cd1006107c03841c3827e209c4a58a27144a1ce42a48a28810f04fc4138947129605f45948471003a00bc04383dd03850c161828990810f0c440be83ff08e206240be833d08d60d0400e802f09aa16340788087023e41f22c6c47108ea13ca188c82702fa2ca409f8471003a00bc1f283eb07da252c4a381c381de07340e18ec2860f3cc48014305944e285c018801d042611c42f38ec504f23ef20bec471060a05f400e831520e206241df88cc82fb0624182847120061984183862b2ba60e240be8fed1fb20a2c15888cc82fb04fc00e80af02fa1c6430d430783120c14183801d004a12fc330847708e625342df863b083e118c1c3809108e2400c09f80311fda3f6472a86f9118e23fc9ed86db21c2211a183c47708e643342e683170cc10c160c484bf08ee11c400e802508e61a3c18390cd1e720c44840863520e20efc182897c860f04fc0c4847111ee135c347801d004a11cc8018ffb1fda18fc802894323a21a4c789858d27fa132c15b8307012241c472a85c904fe3b0c01b88b68d2711c400e802508e6073404895d08d1f062423890a511ed163625f847708e6250c31a869308c90efe7f782810e390cfe23b84710062007423585a1067e082a0e4cec303860a0449341c388e2055c7c841898b1a11c46de8dc1077e070c1198189027e194434784670fba07244de4693869a16fa347c01d004a5b0c81c81cd167116362c68471200a1a3c3498f1305822342349c02521021a3e2388dbd1b820efc2c681c30466062420d868f05ba0d344a684692d263b0c13986931caa4f6c15288cc8d27007479d81c123fd1a3e0c482de8c37186c3478a150e722842347c7430e9e28d230dca2d14621cf4506414f804a053a2e1c47708e618a42e143bf877e23722c6c18908e23f620f6cdb703d607b44d743bf831211c41df8fd8886710cc51a874b142110ce3ab873f14290f6e3ab875d14590efe09f8439077e11c47c883db0ad210ae40b8a2d0eba28420e4c4bf08ee11c43058607054a07221edd085110a539400e802f01e90f4ea72908501e90efe0c4813f08e237046de8fd90fba10cc7f643a38fd227d2170c42b05c10e3655a82c705763bfa100c2011f9e10e47c24201886610d47bc41c3827e0e8c0e1838d077e10b41c48385040225d44bb43bf827e208c347897312ca1d544bb438d83860e8c42f818908e23f646de8dc1027e12fc00e802f0fba3fb421982010c86401431986db21a248941c68965071603d21c6c01d005e0e1c07a420192e60e144e941c3831211c47ec8dbd1b8204fc1ed81c30fba180c7f687e7086626120e1c3db038608041c6823daa4a08f21c6c13f08e20e8c47f820108ee11d41df837f06ce275c4d589850e721d3c1e989df139a3fb41fd8a2f0a8a1abc37643678ea223ea0e1c3db07460d9c42f818908e23f642ee813f0c02186c1c6837f13a2070c51689db143226d434984330ade16320e1c3a307b6180430d838d027e070c40b89d70e9e273240bc7510eae28320e1c13f0df604fc1ed885f0746180430d838d13a20dfc31e818908e23f642ee8fed054a0aa401a82571d86238c78981c3139e15bc4d583670d3216320e1c18908e23f6409f801d0872070c7c8461b87460d9c42f818908e23f642ee813f12de0efc4b2897712da2214219856f0d2a258c2c6c58d10c21e7c19a43db87460e1446343a390be06242388fd91b7a370409f83a30fba3fb421983db0c061f9c4ae8985131a173479c8775200a25f430d89988fcf11c46de8dc10fba3fb40c482711fb10f6e09f818908e23f646de8dc10fba3fb4219910107b6274c4eb8a0f0eb21b6c4e692250a8a1bb64e2850313910f6e2388fed03123f6409f84bf097a00bcae984630c6a107420c9005028a190c7c089ba8747217c0c484711fb204fc25f83a316a2182c303894b10460f6c1ac881f12c10f6e0c4801d005e11a449881cb127d0e8e4638651031211c47ec8dbd1b8204fc00e83db132a1bb41d187e708663fb458982a5102e3b0c144827311291bb60c48471200a0f6c7ec813f1d42095c89790911e260b044d389a90e7226921d1c471132a) (ReplayFast.packedGroup 6 0x23dc1ee890280e31d7447d403186a20d74230402f88e211d41d1402b8ed6501a00ec08f003a11c423a87e911c9009623b8473005616ea00ec0fb011e11dc018801d08ea0094017814f027e070c35f86db083e071c475821311ee01c43ac86890d4223ea109c08f0db61afc23b8475026e1a2435088ba838f071c18888f6838f023c0e1854511d2107c0a786db0d7e03ec23b847500e21a24350850311f501c6038808f0692071417382f708c60fb446641c3829e04fc0478903038e23dc3a081c2838f053c0e3831111d9071e09f808f0e86070ea5288fa829f023c018801d004a00bc3c1877d073903ee0478031003a009401788c701f60b24481814f11ee070c3c1877d07b5070e047813f0e8243bc47d414f811e0b244818781235e04fc47d88e10e86133c47640fb918e023c23b8473038604dc8668781235e071c09f88fb029e03ec30a414f920651bc3a18803029e23b20e1c8c70056070c1098385011e12fc23b802508e61dac234935110061012109c4bf08ee11cc18b830b080903fe13e8fd081f7023c35686a90cd60c5c23b8473219a04dc018801d05921dd43b38611075e2ca41f687dd042610544c6897f12fa262c1b7821d066a21a4414408f91fe03fc047801d004a136c04880770876523c29780fb0f0a1e1c25a838317e21a2c2b7922b12d6281c4d689cd043607bc29c456f811e007401284db012203eca4488e48a730f247dd40fb81f623ea297c43b01fe23cc23b84730caa16ea07dc0fb011e136c018802f003a00944758091291e141c474450f9cca1c0472744f38b163f9226dd07d11c105f6103817c839b073482544b58d46007401284b4805712fc00e802b004a00bc239892f0afe18ca25ec8c711ee0bec46e44b597e202420bec47708e205f221dc4d701f723fc2b380fa880f1c8497d408f811e23fa202d0cd0c69023e047908f01f5023e47f80fb0ace023a1fac34f06be096a047c0fb011e10141fa843a880b101c5fb84b51222101448644b5896a101428489f2896b27f428789ee880f12d420389fd0a26280a25ac9151236141c488443b897a11d4239843389fe04442ab408f811e134a215c0770959101e285850914191016282850112290fd63b683e780620074012802f07b722ec475408f811e41f21e6c7011d1d07b60a981ec872f052432b437184e257b219ac69f06690d9e23a8714867f11bc29741fd8d7e07f2199c387130d0c961e689a086470fdc4af430589562272164c41f2bad03ee37780fa851300dc164423d89964c1a10cd02f2b8907b6837961683d701b488941a5829a4e520c4c27f072d059e0ac956c81ff23fc07dc13f01f603fc018801d004a00bc47d874f11d503fe47084cf01fe04fc3a688f681ff03ec40c8a2481f7209c07f80fb02ce270a07fc13f01f60cfa07ec21d11a103ee09f80fb0e7e23fa07dc13f085a03ec4f480fb027e10ac21684cf104503ee07d816713d503ee09f8757066603ec07e843303d63f0c33682c301fd03f607d8333031206940f684cf0b8627b42a28fc30cda1b4c37394f9058625a44f089e51216278c4dc89e706e2086c34b80fd0d76136c1928405280107b60d2813f0eaa11dc2398a5713ea285c2a286310d2e27fc50e90910d76136c2b78973110a26c419181ef0bca200440387a110b61bc42c741a5827e1d5435194f9034a295c4fa89170a8a0c1207dc333027e03ec0f6854914ae133c4f641ed827e1d5c0f640fb866604fc3ab80fb03db07ac84880ff81fe281c0d2c1ed047903fe2c2896b00620074442821110fa26b207dc311066604fc3aa847708ea295c4d189570a8a101c4ff86bb01fe0a2450b95250d4625cca7c8a2f06e2086417789171376069419283b701f610ea144c13f0eaa42444b9888506e208644d881ef0c4107b63008366831311c423a81ec82cf2c1c83e4071831201c40b38147003a00bc07b85bd01dd07ae0f58a270ebe28420f5c7550eae28220c4c88500e323ec1ed8189027e01c441181eb085506260388189027e11c41f3828913b50f9e03889d707b70f6c0c48167028e01c409f8471003a1c641f9833d07ce02b4183874513090f9e19586ad0c2a11c400e83f3067a02b4183899887bb1afc36d813721e10f6e0b38147003a00bc07b86ab0b190d9e23b847113e10c4626788e082cf23040388189027e11c4018801d02ce0c444ed871907ea0fdc1b3820b04261aa486995250e262d344e9436780e20c444ed81890e320fdc1ee8984867f208c4eb874f139a133c4e141678622059a199c367027d0c460c4813f08e20a2637b900282cf23040388189027e11c4018801d02ce0a2438c83f507ee0c4410986a921a62d0c389431183121c641fb847106220c1c4664311831205bc38c428982ce04fc1ed8a11027e01c441181eb899e27a20bec6b10b51059e0b3817d210a11c423a81eb03db1a9427941eb803a00bc447417d831211dc23889f100620074a4c4167806200740b38289110a084a0b3c167132e06241ee41679182062409f84710062007438c86a10e261b841fa83f7062207ac109816702fa262c0b7830682fb0fd41fb8031003a1a840f5821308e205f419f897e82fb1d241fa83f70062007435081eb04260ebc1b4869d02fa0f744c88983235e25740f683330b9220042f6881510e64dfc83493b487bb11c400e833fa0e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c7a3accb170e8a2c6a3a8cb19162e1d4457442f38eb21d7c65342f185e22e5c5a782ef16e90bc643482f305e22d12434cb4105f62dc2430c92110c233443ad8c9c90c31d543a9874d193508261048b7b16fe0edc5be42c9aa3a0b24b588aea83cb2a5c0f28a948b5700fc2d5485f8a4256ca42dc1b31ff20f16b14951c87730f141dc93ec878b2b1c1e28ad2907f2ba4575874115dd18de49782db0c6d06ce56481b3076e0f245634829a972056c0a88f4a90470144acf8211005a0784077958d2551207e7fc815b103d20863a38ccf19961d1464c481f82a63a2240dc945126a142c482432590364f741928c7d077231fa40dc42d18f64f7240cc0d300a2459c07b443b89da10ea40bc6eb074d20560379379204218a48b141ef94aa298c0f78a4e9013012ca3b480780124a8a0b3c6fb02ce10d40b994b507b1200e9a98e1c90031f643eb87cb2062427a003c00720651fde02287228fd3521453247e78672095231cd0890c711f7615c87ab872a1eaa08ec051067a05ac08e93c48f5709c40a994472bf6206a3c7c15b02a23b8a3c3c2d104a9149628d8151276d061610c87ae82bb011c09091b902ba14940c294048f0b014c3b64781a28a4ca442780032c711df60a88fca8283060c0a045e58cc617923bdc4390ac606d23bad6a326b23cb23b6d361091d1dae274876782ae4e6a3b0c0a102e24bb239cc6db0ed21c5a394c8c511ea0bec46d47238142034c01947218b7e48fc31a46f1854e1bc238ec0a125ce127a38ad3e91fa11c162b0811b16651a3e02880f52c0e1a3a37cc359211243aa378c59d20b51bb69a98f648dcf028406982e704b2015414b833d0d8e544c2cb938282671f2c8bf815102651b860a88e1c81ff09cc07f46df84e63f4236ec2972c611b66b0d8fd08daf0cf40b593c68da74d4c7a946c790f24d84a9d4475a47613c427792830b3a11d2362cfb721011aee0b587f7067a0484ae746b982b6054496146b38a36576200cc01927e11a2e2ea868a8d5b174c2c146a5853e4e7a351c5c503b648540658145060e475a34fd2232aa11a7614094828d2f0a045a44693a49a4a42348d27b0f550c4e33183128487424c12182ac8a5b13bc25f44e589ca14b2310c6211e8514a625085288d1f579499b45298b9214a4985468b8a42127a1eec15307b91a16233863b15c10ba61748c648ccf0a94a9046638a42176424f465788aa4b2a125c24b113d194e9af8f348c77179c7f484351fa118c639f8b1a86e31fac1b8429185221c040ac8d6c8c4704340a2462181a61e5a125c26f0572092c3de461b8e023d1a249c6b90d76124a30ac4e92595184e0b180d32582131a307d40d1e6622ca306c2bb260917e69af8e148493056412445e78862487a2f2d3cb20ba127a2f1c159275917360ac814d1c31170e329829f0e124dba1f0c393028a3cb200ec01d07c116f600e85f88b5f00744a445ad803a485a298c01d0a6116a600e964881130074044458f803a4b22168c01d05a1040e00e81028b1b00748654179803a05e22bfc01d254115be00e96a68a730074ab5452f803a5312074c01d01d1149e00e892889cf007436e44db803a1b7a263c01d258912fe00e92b0897b007482944b5803a188a24fc01d098d038600e80e080670074019447782a23cb223ac2a509ce1832239d17f0fd61a121b7c36f23fd11c613b91ee887b460c8c4443b90aa11ea213c393043d107e2e285ea88170aec0029304880f173c15d827121f2146c00795ea85c7109c88b82e2880b1bac1d543e7801e50aa1eec5cf0a360e543e9833e87b709d439243b38b3a183a1d1c03700763a421cec51b107d0dee0ad919486eb51cc796436f823e0042194c2bb047209bc36b420f841e08340f186b30d1105060ae8140864f0c9c194801286d7174c93a8664866b0284293912a862f1abc8ab43118e022492185c55d0c7a135a166c51b04324c5a164c73f0e8a2c72117c0610996481400192a4843b0e547964213803a08a41178032838f055c4048f2c82fb129424f88bf0939053e04f82de827f00dc46996ba81fb1ca43c740fb82de3c32047c34f227101c628d91ca805f0dac49d4025a63a21c4aba401d91c200742678070803b009409f801d011e237447b802f0eb623ec350861506925232017c025027e007446e88f70e92240a012c071011e12fc23b84750e6e1dfc3b4814f004a16b4319821d06ea03ec19586ad01fa23dc4818b37081600bc21e8ddf0e0a1a2436986e10e46236445783b311222334166817c805f20841bd88251122053c205821d06ea009404780710efe1cdc36386630d221c8c309802e81fb03ec0a7808f00e21dfc00e821281f701c404787691206087401285ad029e01c404787690efe1cdc20580fd038e03ec36c88f711aa2cdc20340fd843a1cdc16488d501fa22bc44892fa81fb053c205821d06ea00942d68071011e1da43bf873711ee2cdc46c872325f625ec333888d078a218c46685b3295603f2164c14f0816087439b88d506ea0ec44bd421d80e2023c3bd88fa842712f42d781c6804b01c404787690efe0094479417d82fa23c2038c07109ad03ee04788d911ee52ac17988d080e301c409f808f0ef20f9a038c01d01f6237403888ec81f7023c35080fb11d9071e46682f911ed070e1458724829f007446e40fb803a2374047875f0e96) (ReplayFast.packedGroup 6 0x10427695e11d963b5c741882b0abe146c81893971f8e02fa4dacec309da009476941d59326075475793531fb226cea0b8f4093630b042668035050a4a4415187af029639724d6d2531c89267632d960a932707544c986eb119626b401b899d26a63cd492896a2935b23ac7194993806a264c4658dfa873b00dc4ce41d5873a26b40ea445f858e0a8a0eac035030200f42b4951726a613348018f530b8e0a4c28d815101561edc3d7887525ea4774b138ffb02e6401ca7e845f1caa075408a83a4935b26b41ce45e992a617a24d6c8cb135926be2cc84f1226926b69a9951729f6518c31e865f094a26bc01a803d202226b480649af806a00f44d79253007a399437085c7052657e24d7ce690c323d8a4d6c5c705265aaa1ced5170a6a13349a98ec31da65254741846d09da171c1ce49ab9d960184421ced31d063aec41485c711d114d629a880f894a518a29ac4cd26a653ec32f8ed71da63b2c741855f0b8e1bdc237851b101e14d443a84e9108617a2311d39d0c46155a30cc46f099a146c0a896a3244e1ebc818880d0c3246f22aac4cd0aa926a638089a78efa01ea4d2c1730179268e0c08e54934300dc424499da7b61b324cdc1811f21266614a80aa831700e402c823924e102f626685cf058e076c0c580bc88070ebc0d0817714e21c9c55c4203a52a513425583052a06080c20149978956535a2aac2c720ae15524cac565151d264e3dd8eae8c474bdc3114789806a1e24769499190661e6c2aa498d8072512c94c40258c8200924c5c0690952024ca2d80e0931346fc415498782e647b24c2c8eb1ef918867a181630c41260e0b286dc92ff3f4437d8fe888f713b423d485582b213b442a451589da145240cc165103125f67ff80611e2d25ee331936092f305dcafe4977849a47ca45bd483116e001491a497580a60394244480382a2200a0cac2b9032a41124b9c4e90d1d201ea388f8883eb201c0fa496f872a1f4a4b6c26d05ea541c0a3919092d7148c24f496985ce105415793db274125966ca8fb492c70b9c9ed8257152525860cb90208b9b510c2e68e2892bf06046fd4481813a1a2c0cb8481266a4b440634007800e2a7a4aec151224d255e1ca827f2aad186e2e4861a909700ec425494d852638e205dd5a10175252e3318929082d25260bb92ab25b5251e3958792928713a491d461b829a146c13f861a927f2cc48494417a7c6478c278841726c124ee2a68933abea128a498c7b1226524b6a3a8fd0801f054428d800e924b38741f38e4e8f9745fc3e5959b26b1177e70f851b1bfa3fdc70f86e1001f173c13e8395001e177a005c5c7058e09ec0ed91fd0016484a40bc6c1102d0ffe37483fe902f16644924649874e1ba440b40f181e258cca0f888886d71a2c324836b26c124a62778112924f4d2441c4925a5061c72490c281254d246e74083e71d7122969a98ee88f930a54452461b8f92186a48bc16514b5245627784f1097d184e29186128f930e543e449119f0a0f9e13f83e68dd700f4905926487ff1bac24f439f867a0a94a9d8165103250143329539073e1c441ff4819867a2062486c64103720b0443b87ff22b12156380858b263a215441984b92af9215642a931c8833106420e94d29217018c04f9309225e428416e913322da089c07044eb8a4613aa3e2c7c52c79241602382470121036606c8018814f0a3402f80a68e1309d47e98ad880bf1edc02f87ae8c171c243054903a10a2214848907b27dd20861c68820800f115c7e840038502054460e8003000d23fe23784cb285523b602088ec91d31c04237851b2692203441c884f11d123ee377890082c3061c0b081d291ef0e4c8db44b7824212da479c4ed0b55116e28d845a91d70b0426685cf04e611cc45b87bd11d5017e3fe887b2062017a478c8012b0923b62c5934d263900962e38024832b065443680092b5123ae000905888b7116c87a48e1a7b637ea452c15b286a0dea3b8c6712515187e08d83a4888f0a1c4704417a24a22921a3c1772b09017e14686410b8e0b042668771088e416483990f523ce520430f821b0b6a017c20b834691d31acc96e853a91c3238482348e582ae491a471c38317ee0842470c86d20de4eea46ed1e708b71f1422d48d982421b5a1d9c29b07651136a82844d29a923563608dd691a700f491448d1857609cc2399022919b00fca0d482185be2b0233ec6fb0cf91d6e4ec875a8e8f1d1c41088cd0eba1d2c66c48cd90421d1c65287431941205e40b90830142127a068c0d10dad231e16c8a32918b4f6c73341c78146071a443c157110d11d6b3f8474862f1b0c18b422b86aa08aa356c5950d59230604e88bf896a18ac45dc54f018d22d62ee892c8897014422548b38aee2b5244ec27b161114c60338530889b120c226422b86be08aa2c7c0a10b1d0f2ea0a83ca912b0d6403a489181ba006233ec15b245119be337867d0e2d0bae1a8836104b50ba617582e917e9223600c93c6810b2abc0428ab0866f0cdc1fd485f9d9606047fd4637837a18da1d0c5d10e120e8442f475ba8162caa3a8c751111a1d543ad8b1c911b2bac3a68aec8ea7147c55b42f38ea60bca43ed15f2c525abc3ae8b1e90e3011c23090e52a8121a65748adb076e2c6241fc8db11920be447a463195d218c458c475f967e2d9c17d8b5a8eb320fc3ac875b0e92)) (q (ReplayFast.packedGroup 6 0x5f401b80032b063e7a0bec143014602d405f82e713ee000c0be83bb0536197467786a682fb000c7168143014602d405f828900aa0b9c4fb8003099a0934a8c9503060a12ac00d903f0b2e026402b80e501d6082c14b817d1afe3e247cf8f990b9e14a44748f2c82fb028c7958d2b0a51050e067817d028609148868ec282fb106c920817c883705f4165865d08360a6c69c86a6883713340a1824500b2263401a4245819e106c0a18059000613341228e90883705f4920862282fb033c0be42918e0205642b0803925321e947ea829108aa14f21b1d1e322e905f60a18623221a3b0c20d814300ee000c2668623023615841b7817d1d060d6e373957706c60d44093417d8286106c31184cd023615841b782cb00aa18441ad84a5283a05f48ba8597062e3a0c06984af098e1ba4a69435b8836050c311856102360d6c3394075814201d4391435b81a6028402a8077099a02d43088523093e131ca6985810c921c8c1ad8894898f148c0b981990ce2051c26346a58a4646cca69467382861334311811b0ac20dbc7414671a556472220dced3028601642aa803486df05344a44249a596186442980052435050e124885d1bf602d412482e7028607143088047049a19c432e829b05cb0c7c18c841b2ab20b941b0836f287119c6124824d0ce221740a18479034a19cc7418983016a1f42339c249028621743388ed30ac213b4965885710a61e6c417847d000a0b1cad2467184922174311c0031d251866965827f2a3e215a2efc21f0f2e0e4c4d2456d8ace3a2229ac5671ff109260678143016a13b405f8535034a00d474195e10a46597c05088331062127c76b879b20d217141248ebb058e076cac9821e8a6b13b401a8ed3089b264498e4143889a21740a18ec288b70a6c3534143889a21746fd828905962174028824d2a32540c18284ab077602647dc801b0b2e0394075820b052e116c294835d0cea0e9c0a14529a56a54e4960444d819e3b0c067844d1bf514461b380e6896f05340bb922d2afd11360678611089a265c3c48eca88b713344d544498d6605dc916416d816a0a6c32e824d28660c64224927f00ce0b92038c16d2745000e0b48002801f06e43808a7c8007068405a807111d602d40d08071001e000c0c084ed007e02fc8e788350136391402c913b223e01ec4fd814702b609b408a82330db10346b568e468007068405a80bf00e2000c068800f834202d40b4800e873f11d41cf445980ee258a005c4cd00150f1e9d3890a840b0f1c1024335808e240a0c3c67f030d0c561738e9c85c30b9c38442898ce60c52115c34d0455059e0ac8166841f1e4442d41d3ab3e083a0c3c675066903460f493531caa36ec6df8f53006e0a24b51400f80e223ac0388003001e06049a989b2801f3f6409093530ad213348e98f53001e558a038c003017e01c40688ec3246237ea068d4fd2d1615a430880d1030e148c9ce839d0aae04340c7872b2cc903462b482c101a23b4ca7d865b1d0601fc76b86bb0f563aea068c121099a171c69c8ecb00c215b446c84b7088a0344010890480e3000c05f89f700e2074a122c9892679074e26681d31d5637d4236933d1056173c406851b2bb5074e9a99517099a074c23682451bfa3a1499e851b24b1091626685c705c2146c74141d3aa2e15a46978ec51cfe0f9c75b845302d6474c36e81d308b2091444442e188da2034415933d12bd01c6a7e80bf1d5e15a4266951726a6048493f91d300ae210c48d8ecc800702fc03882e111964d4c001859d08b6144401b91f90d9a1ef4119917f0cce20a4052445ba4ae12949a988cb1c8a00dc29a8fde80074d4c465856900aa184422d84a5283a1b048ba84d10b2e04dc33093610e5614842ab817311d61334001803723921ef48bf91a12d463d0a001ce470006385a22dd353119607a422d8e45006e14a429ac6191e8114a6266915d1fc1116e22d8e5d1b9a37448068289238d116e87a87bd22fe116c01b91c70c323d7a22dc46f1cca116c70e451191d63912170c07105c202fa22fc4e70e250c5633586710cda37a2170c803099a15a4a8b94fb28c64d4c31e865f094a480417093e10b0a167c294845f0abe0c5457d8b0b1552144475e89a108a605acb0445298c7a4d4c2668e690c46157c29a85df0a063974732846f00c21254294883885c318f49a984cd0c2213a4278862308be157c18a8aa91d7a114c0b5961110fa0b840e94315852e0c54876891288bf00dc266845f0d4a114cb0890c12cb91a9640f8ff9014a222c3d791df1ecd117e266826d08bd188e9a98e690abe39747328e1d08de171c37b93868bbf1b845d88c4702d60a042ef4535852e24942ef4103a9ca41ec9f04075820601d21b8c2c7105901c605f80710a6a0eec9a98d391d5e37ec741847523f23aec1b887bc80e33b4c46593530a6a13347578dfb1d060164038456d9d06188c75d45358c220b2c29a829b247619741d987ad0baa418c2b6922524861a9412282e506ba1a9a401c4ab12ed188e41488e8873b061c2918622854712a40349508817f02fc0eac6eb006902fe05f8e92829726b401a40bf9326075405f814b073a5a4414282c1099a0a8c72a439d873a38dc401913a829700d43dd8dfa817f02fca7e8035050a551c94887af02963fea05fc2c10ad200d49a994fd024226d4a7d865b1d86) (ReplayFast.packedGroup 6 0x171c05f8005099a158427684b700be37bc6748ced014d017e00280bf00be00042768561003602d4160846d0c22034c0b288790f2e05cc16f88dd14a62afc55e852b0ace4f9c56240a7807e029a05fc01b000202fc20580051c8e4a540d281631e85102e00084ed017e006c205944d252a09b40b78fd10b8e158438092cb10ae21d4ada85ed1fd218f4847440b817e012c00085c70036069c6d08479000a000c266861119ea158425b8e1702c64d7c069852301e2127c84683718cca176a073d19d0fed02fe05f800108f2006c0688eb10ac213b4073844d1d35039e26685c7096e39ec29188191fa24b2c4279031058e492430c40d1a9da000205fc001000a006c0688df4800302fc07380011b2a0bde160801b0006184405a856105be2afc2b385e705ed0dae6ca861285ef119c55c40e7817e000417b800501ce0eec4758dfa81cf1844160836b01ce00d41b8848d1d950dc6472803481cf0c1427784ab2a06515c360867b204a267c073436b8582006c308836b06e200144d88dfa86e3014c252941d29b21b0424584ef026e039a1b5c14f119d02fe0008005099a02fc1b583711cae4a540a3816302de3d547fb81770a361584478437186d602fc0008005121a395494a816f1fd90dae05f8001058200141b5947104060dc47fb856108620564a20858f1c3d0dc6101890d28e20014727436b86e202fe00080bf05ef3b0c4758000817f0a44a818585017e23ac76942e58582006c30880b505be0ac41708a9a8523158416080050036184405a82df157e0a4456086411cc90a462678aba80bf24346fb8cf719f60a3402f9482832b05dcabf92e123cd062e160800a817f1334320819480170b7c20a84108003001400d8001001636547e880bf1c82513494a82a702c63eac79e8471072a1fbc3e7944e817f02fc07fd44d2a0612ac327400b8002001400d84cd0ac2002c7208fdb252a171c0a3816302de3cf42248fd08017002c10180be8017006c0d3800b252a540c18284ab02c605bc85180ed01be3f4404c85311e5e42dc12a928d0696456c0d9400b800a006c7238e3325a6385c0bb851b001502fe00d80051c890006000801b034e368400280bf1a4e3aaca128df4817f000400d8da1000a133430880b5017e03fc7208d9d071a173c45b92ef04fa3cf41cf8fd081ff13341dd8cf508ea03fc2e782c7116d02fe00d80bf0dd63eaa05fc01b034e368405f94250dd6362a0a5c4ab034e3684a128d610d8208bc6cf40bf8036052a000c5610036069c6d08005099a184405a80011d62349c7558df50b8e540c18286af09d213bc25b8e7b0a46127c16f82c70af21a2405f86c709ce3f441588ea90e02306205fc6112355000600d81a71b4200140c580bf05220a240008e471b4a3d0ca818305045e4bbc2cb84ef1fc217143448521280502fe00d818b017e006c6d080050c2202d40008e471b4a540c25585970d8e0b7c1588fd31821062e002801b03163f642558e4485233f6c79e85c725dd062e00d81a70c223f64029848b0912105427487670a3246ac24f40819ae23f42002c687010200140c587bb08150016148818b23f21ef42508081000a000c40381b91f3d0a460c591f90f7a1284040800500061eec7b981b928ea3db20c5c0050287006c0018f7c810300140a18622800b1334148808105ca47e43e09087000a062c153811b2d4251ac20d418b800a0b948fc87c1210e046c0c58081052251ac4b2400585ee0b948fc87bf11724a6400287c1210e1ef43f5808128d651c43068ff685ef0b948fc87bf11724a6400287bd0fd6046c0c582910c1a3ef2172c0810522046c02c801b099a5a841728f3d10120dac1538faa81030a4408d81430036184405a8eab0ac20b048fc87bd0f7e1fac45c92990102001416f8abf1576414426782f71041106e6ca88091e910dae2668611016a2024136838d25e10b9600d82911fb60b9408d84cd0ac20dbc79e94691fa20564989867085cb0a4402c801b0aaa3eaa148c11b05220b941b5818b081702c401a436b85220b9408d84cd2d42158400d8d9508350b96148811b02860b948fc818b0f82421ca3580351a7211d475d429186d60a4425791f90f7e22e494c8005023602043e090870f7a1fac20544af82361334b508561003651c420dcfd102b219c40b9935f1e810a461b5811b052247e43de87bf0f821fac45c908725320204002840b92da4142148c11b00361334b50892d0ac2046c00d84cd02b219c40b98653052218821b8c01b127d0dae0a182e523f23b4c3de87bf0fd622e4205929885cb050c0eac01b1d5d050e172801b0006261205fc0011fb5006e05a814300360dac05f89a2838b071467f40bf86d6075400d8143017e0dc42528e5d02ae158400092f91cca1ef491d865d07663f54a14437183aa0dac00d814324ae0004732436b82860b9405f4363894a13f41b142e5823613341b8417d823615842d840bb8f2e159c7b1401b83aa006c05d8143016a18440be8181200505f6173832f053619740be401b849a050c05f84cd09560eec00d85cf058e22dc136943d1d7902ee0a18001899a0b1cac18281000a000405d41d583aa050a14bc05309161b04990876106d5091614f860a817f050c00180b5017e266a0bec051049a0b9205fc143014602d405f82e713ee000c0be829b0cba35fc353417d8286))) (q (q (ReplayFast.packedGroup 6 0x6c25291f100a613bc123848a84d7204472b41c59022387a040c8111cbd006e00088111cd5000ea7681c50036000c0408fd90cb209ac1178ffa84d712a403484d90aba001408a928e810307140408f52800702040e2800304a3044472a40038006386a0e2c01b0102071412894cf034e0c14a81825904d6165c14881a704b208bc6cf897a852312ac360894a84d70c1427494cf094e15840a4822f0a360c347d64251a99e35840d3830509d2540c357825909de071c8928561093e146429092a723c60a4c79a41c580360204128826b02ee052405185610a36001408a8281183a0714953426b852205242b0822f0a360acc7218e3304d647c2159c149023600dcb1689788523014c2b0822f0a36001408d8291094a3972148c48b09121dc42748247129a1d9a135c2932a85094604088111c39091e357865909a20964360920d224a15dc31985450939006e040800100363d5c00081111cb207560008561045e00147ff8115095201a4947401b80360c1427480011ec205242b0851b1241050e0008f450222392200dc01b0d3a158405187af0f661ed481788b920d2050c00294272afe04540e2c0cb09d2112a0a1c00129a2388200dc00100361ed483487af206200042b081432d720014abf811b032b13a48f88e60828700047b041118236158400240d1a1b202a2040c0d10102050c0ca81c51b3a011419780d30ac2055c0ea8fd105021f24a4184b10a321edc3d787b5103a40c484381671fd2159c39692190aae04440b98199263206c405c82471fae045402b84a9012d0756051953b103207c427485190ecd07160ca824d2a32260c14080d329061edc3d787b5103a40c484381c50d4a05cc98c8ffa838b148c2b38fed02ce401a0cad4cf2a06165c2c2832f0ac2055c6b88fd11b461b1a0a1c08101a2050c7ec80a308d619642b08157032a05947988a5114ca298c2f08a6907c6087a0cac0a30cb20944159846b2156108455441438956028456e896a81030344000814301023f74a8c8fff05020266069800102ae520c88787b70f6a05cc40e90870a4659043528ff10ace059c8054081865e540c2c28597013236a4363856102ae020204cd5030b2e0a24255824d013225d46ef85288287034400090050142540c8d5896a81a303440018e4481a303440a1819500a2034c05080a30ac2055c40881c51a020a04a4187b70f6a2074843906903aa05cc0cc81930362443c08a8e532aee47a4725836525960cec4b941d58a46034cb2086a51c96159c0b38e5a832b196412c835b030e0a24028856102ae204414094830f5e1ed441b9069031606543d385850b2e35c47268cfd0996018424a84f5039b034c05085230cc6235a0cad4830f6a41a42b084e909de4b2c67e84be8317055c24484d109d24bf49658534830f0a2425291f1030e1b042778416828700040a180031cb1050e1ad80010ac2055c4088e51052a35c4a4185850f6a4f84834861481cf028403a84bd0cc6175c9b040d180be03444088e5481a3096434e80bd1022055c2b080a1016a1ed483480d100eb44d402980d3097a175c2d186b101ea507c2bd807481a313a427884ef0a6e146424f8d0b224902f625291f10d82245202fc0011022399a00dd36d26b638f2002c1770f961f644bc4003823645ba000c0010006133402f82c1017a006c6ca8005252a058c0588f2d0a3603fc068846d080e44747b640d19e5a3e143d596bd1f2d006e05e805f0582000400d8003099a001494a944d02c605bc1368f2d055a146c10180d108da13b42038ff70b8e473490140d192223e4a002c001000a000c71640bfa52a012c04e898a817b000c000805f11d63a4a02fc0010285009632d84d68003000400d8561004a365430880b505be000c16380be8003017c000856109da06540688e8301a2062c000805f058211e405080d302ca552c0e693930a46087c4b58797258220641c985c502e6479c3de87eb017a09ac69281d901cd0736308801b016a062c0b282df01a603442b0805f0582001455f8523043e1e5c2b392c1072605cc70080bd087237cc55c81cd2aed062e17b805e814f11b4997405f800213b42b0801b00be53b4266831a80bf062c02f801b1b4200940008479014e0e7c654953a814f006c00084ed1fa2029c0ea418b800213b42b0801b099a062c148831b9cf6173c25b4291800213b42b0801b0d020c6c79a418b8036034c0c5816501a2177c74d418b80360b1c2b080030c2202d416f80bf86e22afc2b3863a80bf006c000800529da37d2012c05f004a02fc160801b0006184405a8561031651c42088ff68317062c02f801b252a51340b782ac83170a4405f405f804a02fc000856109da065402f96911d09017e0c5805f004a000423c841b08163fda20dc561017e0b0400d80030c2202d41d7841188620b7c1b8cabf15720b962b38466831702d4308801b031602fa053c159224d017e01280bf00020014b488dfc804b017c00080bf0b8e11e4002801b000613342b084ed096e009448682c10c2202d4053929502de0b7c55f808b0a69029e05394710b1e3862053c04b013a33c46798e150bf238d40b180d310f2148c0788371093d017e00080bf0b8e13342b084ed096e017cb488e8280bf000405f805f08f2006c05382e50817148c40c42e58582184405a800a814f0b9405f405f8002) (ReplayFast.packedGroup 6 0x1dc8508a3b01c64fe48ad81b31fee3fe42b2864522ed0346034800305ce02d4068861303320716233808f0e4e19543968567227a15642ab84e1222a47da0ccc0d1033201a400181c50bce1c642878aec838b027432a856706250666034800305ce239c2f3846703321584573419980d2000c17388e708ce179c38c86130d0a5134473809d0cc6133c1d582ad15a60cd43a8889683130284a5f8171125503f60229597233a0cec1e9839081a301a400182e7017a239c23340bd80d2000c47385e705ce0622045c1712306296203ad65b00e901a6a3a80030ac201a407e808b02ae239c05e8261038a05dc15987cb063639b205ec1570ac20b9c14690d5015203443da90691022388c117957f202a398a045ced3000601a407e88e7017a0664045811b0ac21ea474441999bde38040bb836e817b02d406981652a96087c3cb80bd072605cc073933f19c503f6001806901fa09441ad8561038a0acc0cc435b82ae1584130c2e704e60342128c1570ac20b9c14680d1051a53b4128835a81a3034c0b2879714a205cc157962b01a10666a768e5681fb000c03481990116239c07e41999d8a44346fe40fd9c024434764406980060664034815701fa098218dc7d90ef5098618284e902ae15841308f5f04cb146c13992a684c30c14274828d0ece12c413240fd8956245a034c199060a13a42558003063601a407e8e851d9a05dc0a6851b099620043bd913d1db503f62b0913d06c605dc1b7957f1da2098442740698006066418d830509de13c425595030ac2129c03486c10b2e280436783711d0a34ec8f182b912aa10b421c80fd1db50dc62558003227a0d8c0bb836f1dad0d8e0458e8886370c1427784f101420594aa58075043e12fc1c98d31267634f20ccc00303320d8c1cb815722760c6c7fe822f06e10c6e0ab913b02ae0a3405487b70f361ebc18d83bf92e23d421cbc363000605940ab82e70a46206420a82af14a10d8e0cc800306c602d41cb8e7f1d8a3b0477e83a78a36132c8e54397834a3a0a1b1c00305ce148c40c841508d60abca4a8aaa833315840018069095201cc0cc8363072e0dc457e9002872f055c022856105ce0a3405487b520d20e5c0bb8005183a55fc08a80cb09d2025c22587e701e90e5e86a94ed227a3d621b8d4ed1ea90d8e0cc836300050dbe0a692d510a21dea1b1c5610952594c578854714ee05dc742808b0ad908c69888ec2833312a403986c12ca6034c0b2954b272608c41b281990f2d039e25e85d702ca552c36380e681fb19544ea80fc86b7187c70d431b872e4c0a186cfd50e02195c6b642f782ee146c1a384cb1001078e3fc82fe8113034c05080530d8e0cf4abb859703c6022410842d389da14f4450884e858f1acc4288346853b28ec572850515c5092653d8a6d05f629d2118c045023e565494484dc83130ac41708aa0815b15948bb401b851a187a001c0030036062475780ad034a4a540b18f40815b006c886800303123abc723910d0ac2069470b80ad0b1e38ca056c04b02c602b413687f1046220cc7e8879b03b6109c9c74189819e0622123c85d0cb20a7494a93bf09ae051c0e688668313000c0008ed50036000c76982c711ce091c16984ed0ac211e405a8ebb10be34cc69b8ed702b21c04965843510ce215c42785890b0e21d440e883727d64ecc0c482490d9613dc42694bc85a7069423c8ed71d061bdc291932710320e4c9df889d00690b1e06788928523254c97e401b8522006c00082c71fcd0b2e439906925a90b1e47394750c76119c4bf918a8583046c3d4423d8e5a159c11e42918036000c75740758522129a00dc01b000601d2144c5d90bae1db2135d2ab263101d60678ec30002533c76a401b819e006c0018ec5000637f408d80011db215843d48e85014237f469e8d3b016a198c4b585d726c247c4766807509961b9c135401b819e006c0018ec28037033c001801b1bf508f611e883b098220f43e28556839b1c0437b85348037046c2b08003039a0b2c144815f00360d6c3d48e828513046c2b08003039a1964165815f00360a2476584cb06de09ac8c18e7d1a3a30a438085c9058244d42c285ef1ada21b441c927d27d61304b009124858313a427792cb224a49f4427426b8cb202844b580d3098e198c2eb93cd29a64d848d883a7226a0d6416986388037046c2b080b51d96132c1b7801b1a4a039c73c401b8ac2046c265836f0072006c74141cd819e02060008ed48037148c265811b229221243d18173106e59044a094d28007000c00d808129da3f6a040c003003600047f58da5034e36840409503060a1abc33181cd1fc208bc2968f42839b594c1b184a68103000c00d88111c8d006e05a81810006020400d81cd299e091c1178ffc80370204001826b0582000c0af801a8583158411782b31cbd0a4e00081111cd5020600180a30102073432c94cf1eaa055c1238ffd0a460a4c12680d313063fdc1df80a90f6e1ebc3da881d0cd2421c0b3856720110a4e03084cb08de055c0518fbd007a4d6481987b70f5e05cc3cd86a324f9091e32c9514839b000480c40818006006c1358259038a02841238293010225ac2eb80610996006c1ad82891fee3e2c1608d0f039a09f427a920701510b0601b91490f4a09f49254293830e006a123c00304d60964123801b016a376c07342478006)) (q (ReplayFast.packedGroup 6 0x5434131853f038a18ec0c492ac80cb000cb6180030ba2194400288e7017a047c04c86f9158615242a2856f00ca062c0c981772221064e0d380a10872236c0d684688317174432893cb05ce0a7c197936f20aa470208fc0032d86001400188e7017a0114b4d811f0ca2174409c818b20b6181c15283ed0dde064c0bb81950686247a0cac6510ba202d42b7933921f605dc3288249061e3aba0c9c6270aba15bc24f86f50a323a044668f508317000c00288e7017a0114b4d811f027219442e88ac30df215bc013939308d2189a0b3c01f004e07fa09cc6510ba2150c2a4849f0aa24ce208fc5d10ca24f2c14f96c320b62b0c37c85490a8a15bc032802720aa4e4cb1d8318817b1e642e88651279602d4b2994572a1a13f4254826300e6151c29f85b70aba151495693390c6e069c15b94b105b60d4c1d086890e220d04454968107fa43ec0a380a102ee253ca2040a18ada53b47ac40998ca2174482d83f70c0d02260008f57221a388202fce4901123942018c6a90aee169a005c00b207100ae33793cf0a9215142b786270056206a005c4990539001600580050062017c0404031800600c400280a10002148c1dd9503095625aca0c89970b7a17142f9907b0546026405e942506a21afc5098deb21fe3dc205ecda10496366a04ccdd51bae5092018c005000200c40208ec710223962020d4ed000244346ff4031800a000c00080d30a4600c40208ec704fa520c04c87b70f6a3ffc40e90870952059ca0c900a808353b4002808080630284291804501a6000401894ed1fe2371c6e28165103259049c992c11f7e064c1b2827904260264a2b8ffe8063148c02280d3014200046a08d3f1d8e3afc1cf81652c823a949c992c102e6064c02083650426515c767934123d5002e1b58002800b15fc001c001000600c4002800b031602f421881950ac2047c09c8f64823f05642b0800105160b1c710910d28d6047c7ab4195800600c4002800b031602f40009295017e051c2b081951eca0bdc80941958ac24a540a382e7058e06540ccc4ab209246320cac7010ac200047ae82d31ead02f60008f4f1fee158405e82c11ca102f628d8001017e02f47fa418b80160014309411f861a1f62071c4670365034605a82df1eae0e34201408985ce02d416f84311c420ae4201400b800a00c400182e700160344044918302e2038c2b0843114c20b9404540d18006002c002803100020224071843101a205f473540d1800600c4002800b0112038c218800104e6158444380a90f6a421c3db881d2ade05cc06840e380022044728408980620202005c0050062000c000808901c609cc005811f1eca15840bb87cb0fb20d1a08fc003000200c4002808901c609cc005918301521ed4843856100020d1c3808d710b961614a818f5680173d3c2b0851b15fa1d9c0058ff081c7000476c8e871d7e15841634089800a00c400180010a46034c0448273110e038c7fb856129061edc3da881d210e059c891901f02e6159c35240e380020224139804501521edc3da88750f36421c83480e30862047c0b985610369047e47b94d281c70284000856129da3fc4a8184ab031625ac2c2863d083d022676c8ebf0ac21c04145815901c6022429e40e382b210c442b8859103a1f7c1ec8987287d034638095b709d5022627484ed060a3b1a002d4750009002e2748304800b0014018800b0002000c044856101a2038c14982b30a362bf4117828d0ece065472c40e38ac200047b28e2121aa046c7b48567148503462b080011db23a1c6ff817702360dbc0718a428113158400080030062002c00280450112006c068811f03323d947ae90d5256e3da47ab856723190666000851b15fa08bc0ea9013060a0a343b5411f80023b64743817714f20dbc071c5671db903460028045011200c400580010036000c0b980e3023e1f2c57e822f0fb207543bd84ab01a2134a08fcf651eba0a3488740e3808a02240008ed91d0e3b3c28d80bd899601848e540898952487200dc14d02ae3a1a002c00b0062000c05a808927f2528c2b08001017a00147b28e870036388205ec0e30179022600580310006000408f808901ca0c140cc821f0ac200160bb8147022a001421683df07d65104539825f14dd087e74394ed1ead001653c8a750ace10e476e80051ed1066608f8089028e0454005803100060b9c00080b505c6067c20e856102e609ac15c8abf157210e40684089801600c400180010112038c2b080bc81c705dc0a68a4c817b3d94743815721aa29842b38f688113002c018800305ce000405a82e3033e10742b082b914a62afc55c80bd0ace10e476e897101a1002e0b290a1001655dc01880e30005002e0b2887901a602840188003016a022410f879703264274093890f0672002c028896b0bb616042bc821080170b9c157841500162a841778a7e81130664018800305ce0004182856101d612ac0b2954b09aa1984578878b0efe10041578ddf0111066643c80a10062066433285db12d5066601880032a76038e17380b50572002a068c5670a8e594c80b40bd9db205247b2406989da23b2018c00305ce02d403480bd038a0b9c23385670e5a1dcc32a803108324394230834d06fa0e243c680d10cc62fca068c2e722a61a3c18a82b50eb502f6001806901a2239c05e8613013a198c38c85e70236) (q (ReplayFast.packedGroup 6 0x1ef400984a124123e8a00dd455195d004e32a823c8017000c7cf8003004e0f5c00f80050002006c02c800b006e3c1c3d787b3206220dc45c802b08de132c81d93190926464c1938497271a0e94209821b06ee13e440987c710d61f542d9817f0aea15cc009812d101900ae0018f98803737c47128e2b007a11bc265806126da1edc3d7879b2062006c8e64027803e001400181e91f3238b47498f9f1afa35e44b88696803f005c2529273002e1294360807300561dc4013813709a647c42788883093a425429f801f225500ae00b84a50d82009c09b88df1295009ea6c8016800b005c60f8017299e001449f80170406001600b94cf0006009c25380051d25009e00b94cf00063e7c7498f7d1af60a04002802b004d00c67918f2c8057005c25589cb0c5201d415c899e804f540c2cb830509d2594c18b81870bb23cb428d8064802f000c7c8802b0176009c04e85d1093e146401880a100be005c81b803480bf000c01580bb1c59009e044802b0176009c001805f1ee638bc81b8f7e80bf13b40018001016e4cf441988750fc6017c476803480bf00ec2e48f6b0b16076c134827b0f2a417c2f5805f03ed02de71288ed1c4d009e044802b0176009c0018e2f1efe016499e8725057220cc415879b2062226405b9471096605cc8da935f1495009e044802b0176000c2e48e2d267a20cc43a879b004e0f6c90491b728e2163c79683952755009e99e88350b92000ca38858f1fa23cb4a2180268177000c4738fa301764e9c3b1857f1efa3e243ee8f2c81773e8c2af84ed289a09b494a81471f3e4dcc12385c90a7a3df442b88752411028632885d1054e4a4c93c936f028e1614377843a806302742e8849f0ca22174a7082a125d612b482d88b1002a00c4251854b0c650226067802b800600ac7c8406584c612f42ae94db1e5900ae0158003001613b48e788350f7253dc7be405f84761bdc326880510fd01061269519008e19642e8906327be0a6c9178ac30d520c7c2ca81fd0e720fa4833820a805702d4001899b1d25009e13f851b12dd006e28c931902e6076c8e68013271e146c06583e0802f000c7be400b80063a4a002cf9f1f3225c47be40038002000c002800b002e009c00d8f610ac20b049208d950002017a00dc027002e000c00580050002006c015804102ee01940a1822f0f9604443ec8e610ef61294a0c8e6e80cb001400580270006005c029802b008226bc00082e70cba096411781111a263984252892909164a0c9728245052d010600088111c4100ae0008e87005637fa013c017000603fc00b800300160014000801b09560eec18284e9004e50647b081770102052c3e5851b0fb21d9c3bd82851f99009e00b89970005005e00580050006000405a80170112009c6ca80cf00be44347f88fdd0ac210c41c689548057046c2b087a8804f0014005801701120004013800b002e0102013cec70222396200bc00b000a000c00b93a71b2a00040138fdd1fe210c40684027800206947b04017800a002c00080171eae075476340178002006c89d8001034a3a1a005c0032d86000c2e88651279602d42b3800b135e005c04e8d95019e198c2b78717267224bc9b786072d1e0f4200bc0030ace002c3cc80650ca2174400280170a8240e44978633094a22cc2df905b0c0e19bc1f687590dea404200bc5670f32014c32885d128fe005c82d848b0c0e026425280bd230600aa00bc59328fe009c02989af0ba219449e5903929b2120c56187310a8a090446b400b8312000c2b3855d00ca19442e88005016a005c04e8d95019e127c331856f038a18ec29f9339125e18cc050860705b648949fc800a81431e643289339056e18ec4a8936f1ee20a9c8bd8fe92cb216949ed89551c45005e00185670ca2174405a80170986148429f8541126e18cc2db87990142416c30380f10ace001405d40f18e220a7c08f40bba44a02ea050c0030ace174432880170a8218cc3cc85b70a8614fc290851f098601949e580052072263c24d80bb01421c44018868900a2149a050c7990ca2174405a936f053e45ec31b87511fd202840bb8248817705c48c193f6802f000c03286510ba2001495680bb20b6181c04c85670ba219449e58017211a489405ec29f07da04e43134099813205c205dc003255a159c32880bb0c0a02f40d388f511920bb441f8daf119d02f600192ad01761aa430285670f3201942e886512796001405e8171218e170c18f80f109ba039445540f1822643dcb369431216102f600192ad000a0d0c45e4017802e59ac01390f701ee03c49fc81c90c4d02ee00185670f32009c0328651000a4dbc05e8139034e45ec46188f511f223f439481770e9a521405d40bd8ca24dbc2b38017004e17449e593df053e59640b8966b017a03c4313418980ca16e400140bd837a11949fe837d1279019600186510ba2019404e8d95093e5b0ca8a908f0a822b0c9e7866f0c0d01960018005016a0194a8184ab060a26bca678593227a13bc0c980bd0312062a0c9c5930ba219449e58ac30e6230941aa8720831706bc328965300e6151408f886f267106262e8865127960d4c1d092e4823f19442e8856f0bca5a3c99c406580065b0c05a8003000a239c03280bd02e2460c08f81c50c76022a08fc7990ca21744015860727be2b0cb2c8545140a15ba05ec6512ca6) (ReplayFast.packedGroup 6 0x267c46282c4816b02040038001017202ec05a80bd1cc238f43498e48817b032c00f40b9803e014c040802b000e000c00084a5119647c492b848b133a344427484ef1c7a39bc40b803d0abe1b84710851b220e14da05ac02b003e001c00083bb1ccd028602984a523e2495c24584ef04ae4b944b3868a803f0284040801f006e4cf441a87b924ce000400180070056020400f95472276056c01b933d106a026c8ed8115279208cc05d80b50f72498c7d940b5960a1b7a00fc0070002399c00f802b000e000c00080b529fa048405d8081017a3efc7ee897d1ffe00f426592910f5e40c405c817312123d5c28d856915fe0744805816b0abe19f47f840bd8102000c003800126a644ec0a88f608103000c0b48080803f000c0b480070002007c72c8dff017654f472440bb8006545c015401f800605a4003800129fa02f400f815d01a2446c89d80ba81a300ac003800300023acc75f8e8705721eac57f8edc817b000c015800702d902ee7ff92451fb900ae05e8001000e40640408007000200ac05d8fe712e2403a05dc0d1017602042528053091616140018569094a134431e85c90d6900ae04080bb000e000c000856928c653ec252865f073a034401b8f6100564072068c00701a2000473340f18e0e251a068c0bb0197232c00140bb817602f60b480028177028404080070006000405e84ed0176449a05ed4f3010102ee0a886ec8103001c04040a1800e0004802407580ea24e2030c0610f3101d64a285071269001e003865129f6000a039c6ab09bd018638586510ba21d943678129125e42ea003c00302d2001a02fd4e520f65032009d5c1080a127a005c51b02a657ca003c00326a6001c02f800b00c200dc8068f5f0996004c0a8851b2d46406c3d787b30f6a20dc45c90690abe53d429b4061800e3b4a005c00b0006232c0038e6480bf002c4078002800f000c9a9802700c201d40398037000e02848e387b311721ebc41b828d006e0e9402f803720223d8c265938d29ea054428d80b78a124a9a050c0a11fd1001e01b80590006009c32a823d000e0a348e383a50f661ed47ad88b920d226a43be88fb1fe5001e01b8f3f000e5a8c3d987b5117241a44d340738016000c4658061004e4d4c03a8e4500e6022614686e10dee157c05487b70f6a21d483491e5241101ce00188cb004e02240398e448113000c46580131cb901d6030800300164d4c01388cb1bf23abc76583a71d0501965478a950a1a141c2898a8b151a042451b40618006002c9a980270ad21294268863d00ca018404480b7238e1edc43a84a500e902de01b80a180563d02044c06500c2000c2b4800b094a134431e913d004e3fa48e387b710ea01d60298be30915018603280030016009c4658e450006232c0139353094a15a4268863d00c20a3470e91f102a2157cb414061851a44f437080a900c21eda032c0030016009c7578003094a44f49a98ed700a647c424584e90b0a3a0c13a851b2b020192039c9711cc501863cd88751fd2411415c95890b0a45d471f405f851a191437b89228057054437b80298abe2b4200bc701052a266448e87b5097241a41bd400b8016400c005801700c2017c0158655005100ae00b800b00c2017c03980299caa00a43da90690056000a014c0291e0d01ce005801700c2017c72a80290006277403987b520d21ecc45c803700b2000c4ee83a51ea61df44d486ef12023fb2039c0372d46471c79e40618016400c02f800311ce005c00594fd1ff642940f880610f6e21d4b1a89711fd10186265846f00064d4c03091f5077d01867f48f3d0b92146c9718f2280bf009c001402ba00e3c8c36940179d86002e005801701f2002c00b80b503023f94b0a88352679005e769800b0006017c276933d106620ac418879b206241a49a98e830a36019476b86550a360ae48db93d3072a04ac75d88fb0a75001e3778701000d002e00580171cca53cc0058dfb002f01840398017016a06040158035050a551a015c0030ad2239c0154073a9e6018600194fd00be15a4473806080cb1bdc8854061a7aa11ec415883708d60b9c7658443055e132c0308495188a13b42838c3b29ca313202fc0031d5e009e32c94fa8017002c013805f016a0604a9e8e4680bf53cc0054027804e002a015c03f00063f847f484cb00c213b48f5855f10561a0441b889b1e85009ea798003016a060400f815d1fa63d344794017a9fa000a005c0171bfa000c0058eb10572057400f8e851fee1eac4738eda802f005c6fd800329fa04840ae801f0562009c17080030ad2239c19a871921862cbc62885131891009e7568e7b11fe3f4200fc12100a205ac08e833d0dae5a6c0798123004232a43558905088a108c0e74017800637ec005c2e7042e1964126927f0242467c69c8021234e436c07e400582d64e42001c00100063e840018017000a002c2e88651004e490437880351c5a35ec7be80390472016400f868d1f31009e00586510ba2001400b80031c5a3a4c0138f7d04e65364783840d1f31009e00b800b253a00d400182e713ee00147168e930ba219449e5954f03b6498c3d79237056e04a431a802724fa3e62013c5b70e624d848f8401f8ba20274027865127961294522400b80063e7c001801f004e3e6409d80030016033c7be40278006007c005885d1efa3e641ed889f0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x4c94890868b04ae133c2b384670d92282c1c88607006a030484080c700da06742a496231ee23fa411c914a818318bc0ce80c105ba0d8426d40cba126490407f80b104ae017c1d7809d0b3217ec302860124ea135c26a898f02d251cc009811d211e14fc23386c90195047612c8da30a21032e065817705f621a2065c5a5150a0edc54b405f814e013ca7f80a701fe017cb5e8ff880bf018405880a724821c5412b8737013a1a2c1e5805f08ce032c26b811d135e1c5c7b885450ade152431740cb8e6e018402f809d0d16424c2fb86030c0249d43fa84cf0a663f0c45d40a780c2029c6ca80cb032a066657f83ca832b3e2403084811fda393c7a594452b91032e2e880ca82c742bc7e840bf8852031a05ac06f1265029e04e8061093e029c06580bf016a0a84975865d04561bfc00a86092472458c81040b580c202d47f9806f12764082065c3c700c102fe248809d093e029c05a80b10dfe095c38a80bf09ae196c7fc80cb08ce3e2431d856317e9032e1e58060817f027424f80a7016a124437f84ad013a018424f84d50cb63fe42a080b10e2a095c2a180c3018e4b6400a82dd015e41c41a583230da2079205ac0610ec653fc00a80c30a8615342699063095a24cc03040a780c240e4b61869b0ca253ec09c95690185018605380610ca253ec0d24061814e1944a7d857f013a174424f80bf2482307c0278d95135e071405a86510ba20d9c34593cb11021a24303866f00c2159c9b240bf8162069c053857f014e02742e8849f0a3202fc0ac932d0f02098a05fcd9503f9029e0de80cf014e514205ec09d013e087a05ccbfb0e7a2fe2053c169054e029c05c81a5017a12ac01a93bb0fda20bcaf081a6817b02e430882df0552135432d860308ce18ec0fe81ad0df60aec63440b9814e184405f81d5055209b405c8fd0814f184416f82a70552029c0ca824d048208f421882bb15721f0c9ed8a80814f029c0ae40b9a8e60f7413d40a7814e08e40d740a78576184416f82a704ae2a02007c0a7017219041948163014e07a405c82f7001e02f42c2858b0fea07b205ec0a7088e02e6067815c814f058c00780b9014e066405e80cb048a572c13140cb817a003c05381990172058c42e81db2b9609ea05ec00f014e066405c8163017a2174a3481db1fa205642b086e4817b07d4053d47303a2003c053824b017a09aa053c1d1014e058c16980cb2b920a4a065c0cb02c5029e0e886410172058c053827c83a351c401a40b982c6003c05c81d10c8251c417b823d0fea161413a82bb208a21dc3ff93db05fd07460679471049902e605c81d103eb033c12641d190ba05720ccc29710ba08f205cc163017207f20b1c1690349029eabc81f6801f066494a81470c2202fc0b4816f02c6033c0e884ed014e07d4796823b0a36003a0e8c1d103ee09f40ed846f061d029e2b085c709da0c4c98d80a710ae132443a81ff03720752189c27b02220a4a053c51b014d0c3e2649368833318442ee80cf03310bde1878641006a0bdc9ed8287007212940e782bb0d224522187c1af09560bde0d392d7006901f601c805d08621fec03e42ef8d56117a176d3210c0217cc4ad927485cb06b4904815c85230a44b1342e386c219e2170c5c90d96146ca6540018002229216dc0010f1d0b4e00085e281f7000407d42c780022a72162c0012a350b0600093e48573000470742b580023842159c0011e290a760008f04852f0004703429580023c3a149c0011dc509f60008ee484f70004770426b8002380a134c0011dcd098e0008ede84c30004774425f80023552128c0011a9d09360008ef68497000470442478002339a122c0011df509060008ef8847b0004702423b80023bb2117c0011de1087e0008e72842f00046f6420380023c920ffc0011e1507f60008f0c83ef000478441f580023bba0f6c0011c15076e0008efe83ab000478041d180023c420e7c0011e3107260008f20837b000478e41af800238320d6c0011e3d069e0008f12834b0004779419580023baa0c9c0011c25062e0008d52831300046724187800235420bfc01d23c505de5718aeb0a062b9207ed35b0f6a421c07e416d80420054077412b851a04aa0aec0011e05053e22f84e72cc5052e2f492fc80b3177417381a10e32119c31d917900b1050e33f8521027610cc2a9413b8a421b8c24f41338d06176c1b3412d8a364b8c96a412b815240ac90840a180a6028461241299f2210e480341218c02134208fc0011e3504768a5831d1fa1044e28d931482234b2c4a981b88213146c93b40fd8ac244fa068c641060252748cd40cba8d644c499e40bd837207b443640bb847200e445c87e103e902e632081b92af656ba05bc43908621c0a05ac13729b24f0a050c4ef091102062e893cb0e3901668b08ff8805739a486a8e44803f055c23b400791c23aba001c95707cd000604080b500b200dc001800127b6497a000c001000e02ec7f34003810202d401b80b724d202dc040800326a600ac00f8007016a028401b80011bae0ae47ae8475068a3fd205bc00326a6007c015923b09d2001c05a80bb00020284040803700b236a47f18f4508ea11bc26581510a3604cc7e887a5107209f48ed80b70929028605d80b500ee00ac00f8053000e000c0008491094a23542459619026e17cc288814f094a495c24888d50142) (ReplayFast.packedGroup 6 0x1edc3cd905103b200047168183030b53b472a41838002066491d93d10b3a0154b5288e307ea1ec4899890f2242305c593850b182505860008e2d02aa066472281091bfe0ad413982170a36058470e41558cba055404f81c920c61354115868b0ace4af49928089095a0ecc91d859d244a54c4b114155800238b40c4824703a21974a76845b1ca90546b5e81091bf606bc13c81851c8a418c11581830c22197426a8003033a000407f803d02aa02ac3db87b90f36064c14f8e4d0c920cfc99a8150832707a46cc9528830b00040c180ff248d00be7168e4503b600ba0c1c183000238b20c1c1831c8a00f40aa81850496064c15a829f11621bbc6c885632aba15fc70e41858392399a0c1c2e70332399a0aac1af031a0a3c1d78155033a192499a907f030a38720aac1c91cce06340c18e2d02aa491c72241c98d360662017ce690392000471685f7097a00bc267856300022b9ca428a608393072426b41db887239a20b1c0011c5a055c0b141c9821207246fd41638212087c00081631c5907260cc80011c5a39140ab8e69087207243f491428393190c7334199835e19442e881990392181a0ccc109000215fc0cc81af0132072604f80010ba21944b6181390ade40845614199835e072437780011c5a06340ab88e70ca217449e58179118e14640ed85850c0a0664234834926423ec472a4199800238b40ab86510ba24f2c722961f0ea6095c0cc875e83b7416c15280350ac2234a0e4c0011c5a06340ab88e70c7645a20c6c1091bf505ae04f849e82c704240a3814d22e237ba0b0c57f03ad0426084816102c6033c723805f016202741d78e331caa09dc0b494731c5a17341668e1682c70424067816928ea51cc0258e2d02c6173470b907104da032c185861a82c304240678296821305a40b080b10212028c0e8809d1caa017c71696c528e6385413882cc82c305a47328e2d28ea51cc2b08e1d0c36393a084c10903d206520a8c51b1c3904260b4805f05065b14716809d1caa017c05181d1059a51cc70e40f184e60aec0f14089a0c608ac00140719cfe158442540279ef244ec7464003813e01bc3bb90210a8e150c251857d2c1d0006000818d034e06340018061043e54f401340038002000c0c68071053a076c9a9827b09da09ac0a882810b5501c69a9818d04c2063400081a7031a05a410f8071051a05444794071831a00041598169043e054427682b302d2449c10f4017850a1492000c18d04d602240c68071002e06f426488cb030611bc01381090001022646580170306009c001818d0ad2061c12f81cf27a2129412b93db006a134414282ed24e501c6b658017831a4d4c00b815104c1005e001818d02ba232c0c68017006e06ba00bc263002e4d4c465818d00e20224473819280e3098c14680a90f6a41a43d988b9002e4d4c2b4818d04c23c8c0d68655278212940e7805d232626a403d823327b607f43be833d02d6115c07886ef29360bc200bc263031a06f400b93530b8e00dc0018569031a01c425284d10c7a058413d96a30f6e21d402992bf09150586038828d238e1edc43a90470b0a12949394071831a009c0e791c70f5e063497a851b04c1009e001818d02b9005e465818d05720ad49a988cb0006063414b828d0dc202a43db88750182411a001c18d0006005c46581ae802f063413582e7031a0b1a001c18d04d601c4a8b8569031a00dc0019613004e53ec269863d094a0e7416d816103920a54101855f002d058608f8037111607f2001c18d030200dc03881f70d72000c9a9827c8007545c0c682b313321ebc81787b70f36000a038c18d2a2e047c2b494fb0c7a009cb09818d00e2087c01b845302c209840a881ad0dee06f42e393a484d705a410f41e388e6078a131c11f031b06341e542418d3e464a0c7cfe51fce3f7c7a08fd10b8e1324474418d831a15acaef8241282a4b649928faf08ba3e0c0c791c4849b58bc8e34241ac264d442b5818d0ab21cbc12094672a6909161c28a2b0649090647383ca847b1724afc41778d421c4a071c6f702ed02e605c87570e963032017c5dd09a606bc732802f1caa387404e809f0d1637ec722865b026e038c21c8d170141038e2ae9257026e18f40718cf30141086e04f84c10c5e04ec2ad40e3829200f414280e3015500be017865b1cc900be1208e450c7a00bc15c821f032640e421c88d1056900be1208e451cca38740d084d3047a39a421c802f15c20ebc233402fa07217040d0843915c21024234837d070a37ec0a48fb115122bcc565821b005d0906269856708f239940d080a7075e1a1211ecf292041085ea768767128639520ccc273042d060e0cc81ae828313040c180c709aa120c0a086092956181a10bc2791c6507d613a85c9059648220f6d335032e0b3c21280c725b20b720eac35f00d61b120cec19d2a5907460308216838b537c2eb85be832b51d402580cf29b905de1408959165902fe39a819d017d04765878af9099e2c6a07fc14722e2007a071c7b70f6a1ff48438301269e06d2065c39505c1008e011884708c6096c8a883e5256503062c29503035d027696980cb281a017c1d7809d01821744328860709ce423c91240c180be0ebc04e8013019650340278061015e037c07280ed135e05a43fa8777212603fc058924100be0ebc04e80c109ae180c32d80e28183)) (q (ReplayFast.packedGroup 6 0x9fc06541338e0217241ca87d310ee21642f784550a7504be43082f3025e1d5c3a78ca0825f0bcc651875d19ad04ae10483cf07aa0f0c63c411fa00253cc768406b801201ac0c880c282333e8431f8f9e8227023407e800c821300dc18441018b3a095a04fc05b013d03ee02d8079013d039e5238a3b05f628da06bc16307f50286004852302d6065ca85855b0436159c97b955a813f075c00440819fa622d456c4079801201e404f82d90a46065c040409f92c20022040c16b043604340a296410c9101e60048197018d01d6a1d800880c31c6c14089be80b700240cb80410a4600840ce942f028a05943244041aa8a002201ec0170cfe04ca00bc09f0013002423c807500c2087c0c084ed000253b403c400980ea018410f85dd034e0024328865d0cb604040ae81ad2a060c141dd855f0be613a401a803d050a149425e8260801301d40d385dd0012040403a8061043e069c1dd8035007a061c12f84ab0142175418284e92a06535c38e84d902ba09842ae8016801301d4030821f0012035c25581090019002603a8061043e002432881cf030e01040d38053094a0ea49e891f10916157401a84e9010200f413096a320d64d5a020c00900ea13b4020857f04c1010603a806112ba087a004c1cf008253f4004404180ea1774080945700b6010407381a680b701d4030821f0546016a073d2392a05035e81c807481a30a341bc40c18952003204bd20d23e101d608f8075043e05a40d28075043e033c0ae80c1012e01d410f8287034e215499980fb252a0032060c09700ea087c0b480cf02ba0694143856101a209840a691fb01f60c343ec946b001a0304a66863d0621034603a92d3043d025e03a821f02d2069401a856128e207f430d947304c101d6000811f034a025c068950300ea533c2c2830509d2055c0de814b162206b2068c1a5001a4b1c04b81cf00ea057c0044097834e060403ac0750002069203ad4ed034e057404b80d1023e1614a4187b710ea01d486a80d709560c14274876709720b9489e81bc81af003400492c7039e06b432a94d881a3014ca4187b520d2421c2b081a12a0644d4245800d001213a425292c728d655fc0ff825101ce09a205ec55f0a49025e1408273053901d6146904680cf028c03b896880b7028c0d282610686044a020c04100b6019c112916b29da069202dc045044a019c05e821f04264a5406b80908083010418281a68083016c25484ab008219942dd404180b612ac1128067008a0244072822901d203ac06880bd252a0d641af80970fee067c2549121069a549c1168355211a01d426781192cb2010410582a5058a21c4178862704750466262892f00ce011404880e520b6181c3b486ab0e2e0fb431381a481a308941ac8361120e23bc41182c080eb0d0c03a4097844a019c8b5405b80ce425c02d407984765444117405b844a019c896821f04521fdc022801f012e03940b380e8801f0a0411e400980020694006800f043e0404004807900b606b42b394f3034e136425292c7039d01e6080800f043e0a040de81010c7e1bdc2e3800d001e04f410f405b835a197c0ae4009837a04042e3800f043e003401b91c7051a19044c089c70f6e1ecc37b88750ffa1f8c45c85eb0256034448c830304720bfc15f818b00b607cc00480790236471c3db87fd0c820c0c11c87b3117200dc03c8373051a0bfc15f85c70fc6246409589c70dee260421f882502321f1a02dc03706d204bc02d879c825f0da4325843e81a304040de8641001e087c14685c7001a471c3db88750bd61e6c06885710c19045e0ab80fc81a304040de8641001e087c14685c7001a471c3db88750bd61ecc4178037138e1bf40688845022d04ae15e823705fd045e99e859081a306f408085c70c82003c10f800d238e0a343db88750bd621ec3fe8037138e22b443282bb01a1016e08b805a81a319042e380d106020bfc26495fe8203047c007821f001a04040e7810980024b1c0d241018202003c10f800d000206940ae96bd02fa10e40d64101801e087c32e94d905ce0b1a007c061037a003c08f40f1ad52136c84040e38a320f02066c26d066e1052017c66d2cc500360848dfb02c20a04006402b82ae23ca006c00d11ce05840008e2d01c600aa006c0e31c8a399c01780011c5a05840d7800d10ee1ee49d7943b1c3900366848d0502c219042e380011c5a17b42f586950256055c70e80a90f6e1ebc3da887b0f3640bc46880f1248e4e04828839b073210e421b8009001a077c0ee823f025e1f9443187a1101616d428e84fb02ea0334080412b835e50ec017c0011c5a058401781571cce143c095412f91a210bc21b82bb0b9e09ccab9861d096202a43db87af0f3640bc1339051292e0034457812f02ea1f1a071c1af02a2038a0b1c3ff075905460d780ffa8be08ac32c82d5018e135c2a1815081c703fc0b08163021237ec733863f01c5058e26b85671cd105860178e6481ff00bc732865f021237ec31e8e6901c7000407f80e282ab13240964151838a05aa017c00102aa054414d82a502c2074416296bd005d05860848dfb000238b40aa8151053604241528163005e159c0c18e1d0a3650641368161095a1dac91d4183832e0b3c8d884ea82c30004716815127a206120a8c151006905560a88035031a055472281610576000471682730fe6) (ReplayFast.packedGroup 6 0x4a8194e5006202743fa804f212647ec85180c5264a4f9c0ca84cf09de521407680130bae016c1a4825b2b3d016e0018f330c1e0bac0444013802e000c8fd9475002600042b39093290a15bc7b881b30a6900c600480170006001c2b38079226a539400e80012a06003402984ef09e2122c25284cf018a00c40a3817101ca03b406f809927ce019c11982570f620bac12d8349070a058c06691250d1215bca898f7100ae016a033c003000201e404c81710ace019c196834906a6567c234840e80cf005c0048003000201e404c8171264a03142b3808908120fac2348067041a0d447f491250ade1054042408980120e440449125118e0d92044c6bf1ee2378a033c0170012000c0008079013205c42b3840907d611a41068351224a15bc20a8067010a3b5a018c0090006133c2b38079000259ac0188089014a0234204950e814b000c0068f7d1d5e4b1c7ef40898012005c0189325099e159ca72801d00f2000400680890666049c1a891250ade1d640018fe9011b0d0c32340898012000c2b394e5000205b444680c3027215249f38415055e021476b80671fd100c60018009264a03143d882eb215228ac892816d02d6150c0614007a26a239c0048017000649cc2428079000253942788007013a02bc84984d728ea117c07694851182004c1074007802e000c004950324e6121427884ef29ca00740008031011a119c0dd95e301d2117c04480a51dae033c00180bd2a42001a052c26d01550226001808d0002119c0749273094a01e4a81800d01120292074d05b0ca217441f686068113000ca818001011a06ecaf1846700620224067d48507ca223415740898006002400b950324e61214278845f00020234233803109de5394274801d001a02ac04480bd2a424f6a05ecbd717b61d3c5ec40ab8002000c004840908d20d440e98414811b005c00484f129ca0234136905b08be02ac05e812f117e0f1205ec00304e63fa2055ced7002e000c03c84f1011a09b482d845f0062539400080ab025e0f14746862b0abe0ba2046d50300f249cc25284e90002023476b8e930157000ca81800d0aca0d0c75784390e0a03945ca408d80f20004006808d014b3e8c01b87750f6622e48a49010811b00dc03c80010112007c3ba87b5210e02348f08f2c811b00dc05e4089800600dc03c8001038e5aec3da90690006005c03c80010112158c97e940f0a4a1464a3f8f42811302f479640318012005c001950300f249cc252848509e213bca72801d0002003411982570f620bac018814702e2037c04c82d108be058c12d8349070a0a2434480cd0b06544c02b808904ba0f1402d408980ae04bc02dc13f1dad00c600180090002540c1fa890f05d61ec412b9273094a0074b3582890d12160c1128a2b02da135c00490c9210100b600182ae801f00240018017250e0124031810f2a060c141b08093209e07ec07440038006002400794d70d3602340444003805a002402d800300023cb428d80cf003e003c831855d0cba535c046800d006e12b419083b2805b002402d800300023cb428d80cf003e003c831855d011a003401b9399006200b47cc40318012016c00180011e5a146c067801f001e597c831855d0d3602340068fa91eea3e546c2827902a2042437d8f8c805b002402d800300023cb428d80cf003e02340068037067e1ee4aa780aa8007005c004800f0cba00c414d808d001a0684a6b90630aba08ac34d82e72cbe1a2c9928003095a096491d859d08b60eccab293631426489409381732966199c19e802d04664f1c0a39408806300d4004808d001a046c06782790342003c831855d006e028c02d83432d761ecc3da88b9210e4594a7481b0801f0004007803101fe2c447d18119014a033c051805b0685029600480cf025a0a042e3808d001a00dc9b9891c801f002401880ff00b6033c096808d001a00dc5888fa90232007c0074031806204b40528009011a003495780ce814b051402d8f5b0012023400680cf006e052405287b311720552018cb110012033c09680a300b60234006815d003e044c018811f258e3e5a018c009019e0234006803723320024046800d019e00dc02d87af0f661ed441b88b920d200c4b0192d525fa12c4a7a8f508063033c02d80308227002402d80cf025a057400f808d001a00dca2f902102e6044c7cb8119001d044e0048113019d0576a7980ce828b1ddc004412d80020024096808d001a033c01b81450f6622e47cf814902ab03f4a749164828b0024096808d001a033c01b947d1f3d04b602d8f5e819f03fc067812d1da60024a6b9063045602340a280031d95051600b800909220674b2f868b0e6a0004a6b865d00b6023425689af2402051469c8e83044605440b88ebb0e2e1beca2941518012005c11582e704b24c940ce836500b6058c345865d053e0ce4227948b07f605ac2de85d30f090516b2f8ed68037006c3a28c96825b00040048145019e016c09694d9204205cc0a5ce9304623a0a096cb1101fe05442e380cf00b6052c23784c91d263a0c0968ed681ff03fc0044151819e3b520a5c0cf1d950516004865f019e016c046800d028a1ddc0a58e891d32572c764414b8012033c0a2877700b6023400686f71d060d0c35b8ec2828b033c0a2865900b63a4c76a8e831d96171c2378154828b197c76b413d82a6))) (q (q (ReplayFast.packedGroup 6 0x3f7a066c00304a9031e001825a8187000c129406380c6002205dc00304ad02860018f6a8067005c0194097818e0022042c0c3001101ee840800880df065c00440678336002202ec0031d1900e60378008803b146c09940138002003c006801d1d26005c001800521260174a3891fb0026135c09b863d0b3a165c2cf8039094a050ca398f2d00ce147c01e84b50caa040c8709485078a01ec7d340679afe1a22009c017001200e4267800500ba16742cf8483090e12940078567264a117c08180130d8604342a2854709fe3ebc063803d00124c9416b833b01ea578c033407b827a3fe2009c00f001a00747498003002e002401c800500f6017403c85670206167c2ce845f099e120c84991fb040e521400984c124de02147b88549228d02160048d891b0e05fa03dc017000600e402e8567020600142cf859d08be133c2cb800f001a00740508e93212647ec10394850026176c37180679ee23e8a01cc4d5000a01742ce803928e218f49698f2d1f3e04f47c4405d801e003400e8e9300ab02740ca4049802e1dfc22f4039801e003400e8e92801f002403184ab0092003c04a4023803632c200ec001003a3e7c0018039000a16749ed80770202008c1398009000a12949ff8bd30bf6048429f816a804700e4051800500aa16749ed802280ab3e7c00ec01d0072471c3d988b904e600142c293db00ce464c02a80bb1edd015600485dd000a1294a3d85b7012d0076004801700ce015400e93d728f2252a00ec00900ce00142cb859f0072471c3d988b9006e028c6bf8d7b1f32017403d811500f200749b0868901aa112a033c0050b0a00e40688fa080cb000c7f2403980060192018c0031fcd008e0018f7d1f322cd4749400780063df2002c0090072008c003877727c2019c274800500aa1574a8180010142159c0188343010a3cb41328e92810b000c004800d0236013c19e8099046624c4a3292e8809f000c23385e7011500c60018009004600142b381032a0645d4267800100724f8427480550aba001c04e909323f651c4018948501da026449880c70a923dc47d1901d2036044429a40398012000c01180070eee4f840339503001a3f7c02e800101423df47a092c7029a3abc04e9471031d008e00285670006008c7f480090006013c01180070eee00147f380391fca0334849940d23f609b42748085028e0a447be40cd8006540c0068fdf006a3abc8aa806580023df201cc0090006540c00680350072368c7ef8da10aba0274757913509de13c4274928125064b1c136816b1efa14940a08f40809f013c002402380060024a81800d27b6095c3bb8035004600047cc811b146e041c0939135214603941c08ecb02ae07ba011d503001a00d4003805d0046019493680b99daa19043218ed32d7a3b5a032c003001a4f6c12b809d281a0214032811b214628da042c003013a090a032cfa10c823e7a011c003000a540c006825727b62a242678458800b000ca81800d09a6129400286bd05d6008c04293db00c902160018da2804700240019503000a0bac35f86bd06c20d7426b800700aa021439b86610d8a02f401180ce810b000c0028da300064f8402a84d32a06001417584a509ae001c0068de31ba6377c32d8ddb010a34e48fd80ed0131021635f86c3238e038c2a940058012134c00384d7094a170409b9503000a027432d80d701be02149f086ad01990216001865b001a095c9ed80851dae404480e8a8f00ca090428494e5210a14045924085800600349ed82570cb6000401a8085132a3a4a042c085151e019430188270171037e00384d3094a135c002865b01ae18f4a81800900063fa40068001264a3df408d85651486047484295e32c51035e00b8009028602fa05ec009000602f2067c6030789033600b814326c102161428a7e80cf00249929120800b014c00180070156134ca81800509ae1984252848f2242019c1569093010202141a58649154e000c04082ad001a0e0c873877912d2228a042d527154d019e00b80090006001c05584d3094a123c890800500ce42043628227069a00cca9380df015e0212033c0090006005c036800709a6001405584a52242019c1a582dd018e135c330845128ea0ce415780cd0ef254ac06b40cd80060212033c0032a4e51d40424005800e01540028067067a0262065c009002e03c204cc0090006084495981e10d89019e0048003000a4f8402a84d3000e135c25285c1026e019c0558099015e0ac405ed41322a21b1204cc00901325aa407692b28157002400181d48133002400b836500da42f406f84da80cf00240018005000e0d341a581eb0d89001600193e100aa001c26984a52a060fd43d88bf72242016c8548a2b04b6001404c938304da0ac400491fb028e001c26984d70c7a1294a81800d0002542c055811b00cd02ae79680ab017a13247c483e71f3d02f67c680cb1f4902ae7cd80cb1f0d0266001800900b6001c362405b801201b41109080800b002400b800328e20fd48908bf70f6208cc006834d070a0dfc1c586c50042015c9c1826d000a07b40b1809907ee016a04cc3fd028e0262052c0031d5d026609f8067011b046c749408980060d341ac8468810b0abc20a8aa680cf292452185071481016e0018257215228ac9e3404f899e49ca018c01705dd001e004800300f2001c89a8567003a) (ReplayFast.packedGroup 6 0x52a005c06701fa409c002800123063a3c7968e910746146c00593990dde1bec1e6855d1d323a5400b865b26fa1e4a033c005000205c48c1810300ce2c8c08d8f2d1d220e8c28d84ed27322e142848513170e138c5c74067800a00040b891830206023c5c08111046a019c59d80b5022606a42b38b88816b05c48c18e8f1e5a3a44276800b170a03ac05a4111800a00040b8918307022dec0888e8f1e5a3a441e4800a8223000408985670ac22e22047c08f0221044e07681af170104461c382348207000407e821d1d1d03f62b08001230605c40528a610ace013a078c34d069603fa063c06300f5030e0cc80bc801b02442f8800c80ef01dc06340bb80ee030a049c07701750036049800c81230244006407d80fa0032071c12500190376127800c8087010c0064045808a0032023c0470019018e031800c81a305640e8404f8342013a067c34b048903260a982e080931aac02440b98252014a030c061010102d6377812a813f09cc029409d84de014a04cc14903150256000813880ff02c403f409380c6024a048c063012901f6031809080cb00040378f2c807300e42514055800a371201ec1a1034d00c673f814d1d2100be0519127060d00661c280e88013006400180310012135a00cc01900a618f401785c500fa00f437785f5033e0154a108064807b000c01e816b099e00bc260812d0072000404c801b0cb617541a6808903023f0c36883c48133014c01e800100fa00ec0cf847f106221040018039094613d402980070236158428a407d803200d2017c003022200bc01ec0310376000a017c039005d00660018019022201f4b61803d0006006403e84d72d8600e40b1812d003604bc0cc81e10bee17cc8d2407d8006008c00180098222151c0044019803200c60118002805f128c2a6812e8047008c01781b3025d00be01181112d9e04ba011c12d022200e431686250946151c26b4019800600640a881e1022200242a6803902c604b40cc805308f204bc017802300a202f4108833d01bd00660a8834d022200242a6803902c604b40cc80ab02aa014c23c946d009a04bc089802f01ba0064011c5790b41000e0018023019e012c838826d28ea0614a39810307ba00c203cc13b017d01662a085490266025a011c00300964284a3a816900ee014c23c8059032a12b447384d509a606040e2871901da06c42ae8023003b0e0ca72908520f6424444880f48007000c000805d00a601f403c801c80fb000c000805d00a6027c00ec01d2b9203c2001c0010005016602984790b71000e02c92c70146000a02cc05329da0342001c05308f2000c0a3810f003d015602980350fe20192029c00501c500f62a68008804f05cc088401d834206940a680f0803705e40e74013815601ec0e7816303320d841a6809901ba0632007caf9192a006a002c005001e027484991fb28e609b40a3947500ca040c00e8184801f009c052800580a6003c006800527b602ec009802700aa00f40a28059006a3aec141807d11ce02e202cc00d03423ae408d8431146e2a1c9fc818280ab0ebc007800d000a4f6c05d80130342015408395e3024e2a1c1c7838108722a5417e8a8280ab004c007800d000a02ec9ed967680a7001402a403d834206bc0768a86800b02d4849826d25a651c4002859d0026003c006803d1fee3d7c08f87d728d500f605a814528e200142ce8013001e00342c2805300b236cc6da87370a6a239c0a1803d23c502d6002859d0b2e004c007800d004e06842c28d351da634e40298ebb0d8e0d0c741827503ea3b5c05a904711ce3b5205ac51b00261584013886d10e641a429b84e923e23b2c47392f51da9014e2b0828b02b21c04a358d6d0fb1009e0028027001e003406493db0b3a165c2cf8053002600dc2c2815726b24b1c0be80fd0f6e0bec0b98875035a12940b58167016a04fa0d6d0452019032602981890026003c006800502ae4b1c07e80cf02e600e4252816b283a4d0c06486af016b364c81291870359009e009800f001a00dc8a087a522fe4d62001c003004d0206001808080c3000c0304009800602d400440bf817e00220e8c2cd0011073e00186c500110726a9f8008802f005c3454143802e050a09dc0170275053e00b814e838f000c8324139800604e20e2c00312fd06f600b80030f0d06ee00195f5001106ce40a80088363230400441af800618ea0d6c0170bc9069e0018684834b000c0e3419f800613ca0cec00303e1023e001808e8337000c1004199800644ca0cbc0170b79064e00b85ae83231024004418f802e16b20c6c0170b51062e00182988313000c6d04187802e16320bcc179001106160018fd08307000c872418180063fa20bfc003214905d6a858008820f041c004416ba8f600220b3d4790011058eb54800882c34c94004415fa59e00220aec2d7001105569eb800882a3000c9d88008829314e40044141aad2002209fd1bb001104ce00b852e825f005ca01412da6f20022090c0032909047e10c8008823b005c2934119802e139a089c01709b504468108008818b0314004410fa2e20022084c0030cc10326064800880db01b4004410380063d02080c017093d038600b80e081ff000c16e40f1800639ea076c00308cd03a6001846881cb000c23140e380063f6206fc0030561035e00182aa81a3000c7bd40cf8006)) (q (ReplayFast.packedGroup 6 0x9b400881132a46033c03d81630035008600a801304da1cdc089952300b203c406482c88023004c089859b00221cdc009811300b20054136952300b60b0c0e7806300720e141644011802a004c13681132a4602ac39b8029039e00848a78885006a06441be801101ca1b5c06440358e6e016400a82c88053004c08980010b361cdc1a6910306c2016400a802301123dc43a985f302010056009826d002a044c01a806d06c2031402d802903c200fc05e40298e6e00d41a69101000202240098059005209b400a90a7008e00243ac887d099e45f4749403f8232008c028943109ca065a01ac013022600a4136801500fe416c06781ce8053004c0818013013e018c042802909da157c340806480531bbc01f4015806a00541378012802b000400980150066001401486ef014a00fe2b1803f02ae13b49d491ea806700cc02e8279014100ce139826f1d150056009811302320004136873720e202cc02f8015025a145c1d7807b24b60ee2014c053013a09cc74f401b80a2030a00bc00f01bd004e00080790e6e025c00b80ed00b2004c87681190e2e1a843ac40138e6e016400d804b02c2004c00482c901d600a43189091017e0bec3aa8a96805300a416440138e6e018c0638109010a3dc408a80128053133c39b907b2122002457b8737110a539457c93f30e7e4f6c5f7401b81da1cdc014810e802f025c03c801b002d00a687684d6802f03ec0148063018e0114042803301aa01240318163018e008c06f80d701fe066400b836100fa50c406c403380c602140198049812a037a014c0050e6e0024045804f011e066a00dc09700f201d40418049003603cc0148009087202b2014c005011e3a4c1d18f2d26ea007c01440f38012001432280bf0872023c7c940bf8e6e2bb439d805915dd006e03c809700921cdc095810f0592006c3684073800a023c7ca401b854a0d341c794e500e602142a1801a80e7008400a888e8093001439b83f707e601241b6910101e605b41a6908d00e6006c0bb40498e6e02fc1f983f70106058443e87590c06012408c80f30bfe08d41c58617005902fe1f983f702c2008c35f812b0db602fc38980c50e661aac3548365005a03cc1c5861681071cdc02c87370212018c04280c702c2008c04181150242025604a96c282430114094802d01ba057208ac3c51ee2150c312810081071cdc084804501060f140098f708213011408a401380c6058c06384cf0025020e0318085008a001439b83f707e6048408485430106053c08041298cd619d438941098e6e1d1c301810882431a841b681228067018c0228033044e073a087c10f15de2bb439e8ae6821f043c5908757161d043e39f874b161903b6154800e812f1cdc03c812101da0fb4064838900b22d8c0879475068501e603c8129156501e639b805980f2016439984d7032618ac2a78096825701e402c96c282531c7c0958129155a133c55141298e761d043a48128825b0fbc076412b95522acc3a1874b0e7a04a65578aa1294a2ac2093c0051d8504960028f90823b003c7494115a10a424403e4105844e1c8a07ec105046903a607480c681ef0e2406440f5a7b60792074c0f10da1033e0368063270645441bf80768193064407440198322006205dc04500f902be2ee800e814f003c047409985fe27ec15b805700f5023e01e80011d25015611981152b71013603a800a807b54f40044023811e013401e8147000a327c09b805509ae008c053800106920d5c11a8a3f023635cc8938d1e80470cb456b832b159a0ec41de8ae31606072c3c1802280ab003c026803d028e001402a8d3b224e370a02ac189000a327c09b804d16021914320803d028e01548938d3f11ce350a02ac189000a327c09b804d16021914320805511ce3722026c04d011f018c022811c809b001464f834906ae0cac1988001046a03d400a804b010a05cc2768d2d022e35ca01ec005193e0d541a4832b009a05a4b4d80f3002a01440228115010a02ec0e0803d09da062409b8b01011e2a2a026c005193e0d241ab832b06620132041c5fd0201013607980f7046a011201ec1891a5a020c6c6403980b601da011c34906a603a200ec3950e02032488c83e680270664048400f832a05a4002804d28da51c4057801311ce008c21584d509a606c42ae801d000a10ac38c80ed007a0014215800f1f45004e0578005009a0264a3681c7028210ac0428013037600e2057d46d009a018c0638163024a05a447380c5214e0134031808501fa031c002809928e203b438c947301ba057436886bf024e150c0678f71015d049e35f8005078a36246e5810b1add00e600281c7085600e42a68131020104960e78199044e038403e40dd81c6037403e411384da5144030410384e60022030c005033a040c00094ed00c1044603180e30195042e28d9311029a05cc99580630109040e05282751da503ae1c78234815f02bc0b9907104da051c00280c7056e51cc04a854302de040429a85c501d6040c7b1846d0a6a13b40e6851b042a12ea081c17f027a3d62075c095000a03ac80440fd869e042c082818f00fa07e40de40eb837e05cc04a8fa726223d9a067c10100361894084408186a20314031804501c6021403e808101be0dfc0678135040902d603580c506c9023e17d8ae2801703ec000800b00c602140b98067800a) (q (ReplayFast.packedGroup 6 0x160008017000a017400c800e800b001400b804b0022004c007806100d200e2009c003000e012c0098041008641c4136805f01a20142009c017004100160048003002a005c02380dd003602c401580130009006e00b800f0041005e02594ed004900560b9800b800e0212004c003018d001e0318003801600240018007002e00548e387b31172006c02c9685006d006e01e8014802f0024001800b002a0a3400385dd0036430c38c80171561006e003833d00360074000805a803b0024001800b002a0a3400380010052011200dc033002b002c2ee800f000e008c00e802c800f0054003808f007a013401340078ace000400a88e7003613d4003401d8ac2046c00e400782ea001c00480030016471c3d7828d000200ccaa380731e5a2cf401f40078012002c749802700a600d4018802f0a3611bc26480070b8e021a013c00900764cf4085883529d63a0200dc01b0012002c019804d006a00bc035846f2aa213242e389268037000400480030016023c0398e93049a00fa004c00900161774007801b0002002c74986f30249008e047802c8037002c00d87d922fe471c22085dd001e4cf4093401b8ac2046c0138054802b02bc005c00b002a006c01180b100be0024a3587db11724f6c8a040238036046c2b08127003b4cf44188835210e026c02a94af02e6015c042401b8036023c7498aff0059006e00e805f001209c4000933d1056047c1ba40138046004a002c005003501b60028306801b008c0064031800a00c2035c00500e100460088180800f001c8c84065800e06d2030c0111db501760088e9880b700140088f9680b30044002900080ab001c0db4053800a39fa028c0111ec5012e0028011200d01260028dc0808b00447ce403f800a3e3a01cc0111d4d00de00280111f8100d60028ec0805f0014763402d800a0044764402b80223512012c01100023e8a00ec00500225af40b48f96802b002407c8001000e00140be8f908017001c000800b02fa3e7a005c005001e3b14047804d02163a12003c01d2d7a003c003801d004a005421896bd00a6002c030802a802b0074b5e8025030a00540318085000e003c00b81a1001601bc0ab827323110056012801d000e00242188035005e016c0d0802d000a024c01c8015214e0d441bf838b0d1e5af48468ff702262fcc7e290aa805f0074012802e806b001c00e8025001210c40168045007e00beb5e8016805b0024002865b1bce003c75d91c70f6620bc99e8fec804b0074002800728ea00d401b800901264f6c012863d0cb611ac548949526b6055c3db87b30ffa22e404c9495060e13b40174025806a00dc0498009000e06842168045007e00940258048804b004401a803701260ebc01282fd00a1009601b803501260024a3a802d006e002401a93db0126001c21b83af003a17743878025152e1dbc34c94ad15321e7c36a88a7016d012e19c83f10c8e068c0d5824901fa039a024c0550011011600482f505f22a4a01fca6b001100b6089802d14d500de0318045018e00d400e804b007e00dc03e804901c100de0318163006e031a025c339009602ec02d80cc8097018c06381870093089c024403f807e018c0b18045018e00d4a3a801d00460014216812301c6012cb5e802d07f1012e02280630e460b8c009403f808a19ac1a0803f01a60594035811101dd00fe1a0801d0e1a19b4031803528ea10b40e483fb2d7a00b201ac011067a07a4a3a83af000e068401a803f011a012c5658a3d020e03ac86f8af480ab2a0c17d8ace80a3002454a82fb162d012e00381a128ea00d40028141010a05cc02595770295012e0028141010a00fc03d8007003a068407e88e701e100fea3a8035003a01440118005000e068403180c701ba012c04281730296004e0318163002500d600e8007006a00fc060804b009d004e05a8012809f055c031808502c6014406e80c70046159c0b088e702be032c0cc8227021a01f407080db14c229742808a5e8097018c1b0804991ce073a01fc06302c6031c0288091006f239c0cc4035800e00ce9ad87b3117200dc08b817329de0212014d2970f6620bc45c803727b2495423e80550f99007600381af28ea00a403a801c8053001c00294ed034202e2010c0111dad007600880051d92042c744401b80223b249888e888027018c08281ce800f000400d83af000e004c7494007824a001c07c8125003a54f4003401d80363a4c02193308037001c00d8f89003a0084008801d000a159c7cb402180761574047947309da510c33b8f2c803b00740088fa2803b006c26b865b0caa3e2405381c3000a3e4c7ca81b910ee1ee4783811c803710b47c48019023a028c0318163010a031c06f801b039e06641138063008a02ec0c3872301c205ec1da401b885a3e2400c811d0146056c031808502e6058c01180050386006c7c98d75003a008200dc42d1f12006408e80a301be056c06382b703864e243db879b087a0114062806302c601ac391801b03b24c046c040219e5a02d400dc06b00c6031402287230102037488281e680330044b5e8fa2802b0d641a580768027017c00740118e6e004c13680150226548c00880e90002004401080c680231cdc02c80150022000400480190012004c00a8011000209b4a28803308721cdc02c810f017e450a00cc01901ee03d2008c0150026) (ReplayFast.packedGroup 2 0x3ec00080170026001c002801f000601b40928007002a158400880a8800b003c276911f000d000e004800b000a000c0038019008e012400680c1009e00040924019802e001c0078001068623ca007c0130225001e009800f000e0054020800100cd005e0078013ad7a0012008d0d700c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32972 : (runProg 6 (evenMask 217) (s32972,get4 s32972 0) p32972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h52 h72 h74 h85 h102 h103 h104 h108 h110 h111 h116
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,Z7740,(R u1 Z3 1)⟩,⟨Z920,Z4638,Z920,Z920⟩,⟨Z1552,Z5387,Z1552,Z1552⟩,⟨Z2792,Z6730,Z2792,Z2792⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3829,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1105 21),(R (R Z4785 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1737 u38 38),(R Z5663 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2941 121),Z6923,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z534,(R (R Z4046 u8 8) u72 72),Z534,Z534⟩,⟨(R Z1225 u8 8),(R (R Z4872 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2224 44),Z5992,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u46 Z3178 46),Z7109,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z751,Z4322,Z751,Z751⟩,⟨(R u91 Z1423 91),Z5127,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2532 121),Z6338,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3305,Z7432,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z5436,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2830,Z6777,Z2830,Z2830⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,(R (R Z4802 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1814 u103 103),Z5747,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2973 121),(R (R Z6955 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4126,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1254,(R (R Z4903 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6044,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨(R Z3232 u47 47),Z7170,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z777,Z4406,Z777,Z777⟩,⟨Z1477,Z5159,Z1477,Z1477⟩,⟨(R Z2588 u116 116),(R (R Z6478 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,(R (R Z7484 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u52 52),(R (R Z4743 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1631,Z5479,Z1631,Z1631⟩,⟨Z2863,Z6819,Z2863,Z2863⟩⟩,⟨⟨Z343,(R (R Z3980 u8 8) u72 72),Z343,Z343⟩,⟨Z1158,(R (R Z4822 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5814,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6992,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4174,Z668,Z668⟩,⟨(R u74 Z1352 74),Z5074,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u111 Z2411 111),Z6096,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨Z3269,(R (R Z7339 u52 52) u116 116),Z3269,Z3269⟩⟩,⟨⟨Z809,Z4512,Z809,Z809⟩,⟨Z1509,Z5187,Z1509,Z1509⟩,⟨(R Z2645 u116 116),(R (R Z6556 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3386,Z7530,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3783,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1051 21),(R (R Z4761 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1653,Z5529,Z1653,Z1653⟩,⟨(R Z2907 u116 116),Z6854,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u74 Z496 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1198 u85 85),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),Z5954,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3138 121),Z7056,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z700,Z4260,Z700,Z700⟩,⟨(R u91 Z1391 91),Z5095,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6248,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3285,(R (R Z7393 u52 52) u116 116),Z3285,Z3285⟩⟩,⟨⟨(R u65 Z859 65),(R Z4556 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1534,Z5331,Z1534,Z1534⟩,⟨Z2764,(R (R Z6698 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3491,Z7657,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7767,(R u1 Z10 1)⟩,⟨Z929,Z4660,Z929,Z929⟩,⟨(R u27 Z1559 27),Z5413,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2802 u102 102),Z6737,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z181,Z3839,Z181,Z181⟩,⟨Z1109,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1109,Z1109⟩,⟨(R Z1760 u102 102),Z5677,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2945 121),Z6931,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4078,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,(R (R Z4881 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 Z2230 44),(R (R Z6015 u52 52) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3193,Z7118,Z3193,Z3193⟩⟩,⟨⟨Z755,Z4344,Z755,Z755⟩,⟨(R u91 Z1427 91),Z5131,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2558,Z6348,Z2558,Z2558⟩,⟨Z3309,(R (R Z7440 u52 52) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4720,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z5443,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2839,Z6782,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3880,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1141,(R (R Z4806 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u104 Z1851 104),Z5751,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2977 121),Z6971,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4957,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2335 46),Z6058,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3239,Z7295,Z3239,Z3239⟩⟩,⟨⟨Z787,Z4420,Z787,Z787⟩,⟨Z1496,Z5168,Z1496,Z1496⟩,⟨Z2592,Z6488,Z2592,Z2592⟩,⟨Z3355,Z7488,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,(R (R Z4748 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨(R Z2881 u52 52),Z6827,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3990 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1167,(R (R Z4827 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z5841,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7000,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z673,Z4182,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5080,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2418 111),Z6122,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3273,Z7343,Z3273,Z3273⟩⟩,⟨⟨Z816,Z4524,Z816,Z816⟩,⟨Z1513,Z5191,Z1513,Z1513⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6566,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3441,(R (R Z7563 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4766 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1657,Z5540,Z1657,Z1657⟩,⟨(R u57 Z2929 57),(R (R Z6880 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4020 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1202,(R (R Z4855 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2117,Z5965,Z2117,Z2117⟩,⟨(R u121 Z3149 121),(R (R Z7064 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4276 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1395 27),Z5099,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u104 Z2470 104) 111),Z6282,(R u111 (R u104 Z2470 104) 111),(R u111 (R u104 Z2470 104) 111)⟩,⟨Z3293,Z7397,Z3293,Z3293⟩⟩,⟨⟨Z883,(R Z4580 u36 36),Z883,Z883⟩,⟨Z1539,Z5339,Z1539,Z1539⟩,⟨(R Z2774 u38 38),Z6708,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R (R Z7684 u52 52) u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R (R Z7793 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z933,Z4668,Z933,Z933⟩,⟨(R u27 Z1566 27),(R Z5421 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2806,Z6746,Z2806,Z2806⟩⟩,⟨⟨(R Z188 u72 72),Z3860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1113,(R (R Z4793 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u57 Z2949 57),Z6936,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4092,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,(R (R Z4892 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2239 44),Z6022,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3202,Z7128,Z3202,Z3202⟩⟩,⟨⟨Z761,Z4356,Z761,Z761⟩,⟨Z1446,Z5136,Z1446,Z1446⟩,⟨(R Z2565 u52 52),(R (R Z6386 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3313,(R (R Z7449 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4728,Z985,Z985⟩,⟨Z1620,Z5461,Z1620,Z1620⟩,⟨Z2850,Z6792,Z2850,Z2850⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3884,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1145 u85 85),(R (R Z4811 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1879 37),(R Z5788 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2981 121),Z6979,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4154,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2345 46),Z6068,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u111 Z3251 111),Z7305,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R Z799 u8 8),Z4456,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1501,Z5175,Z1501,Z1501⟩,⟨Z2613,Z6494,Z2613,Z2613⟩,⟨Z3373,Z7509,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3743,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1032,(R (R Z4753 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1645,Z5506,Z1645,Z1645⟩,⟨(R u104 Z2888 104),Z6837,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3996 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1182,(R (R Z4836 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5850,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7008,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u46 Z680 46),Z4210,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1382 91),Z5086,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 Z2427 111),(R (R Z6154 u52 52) u116 116),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3277,Z7353,Z3277,Z3277⟩⟩,⟨⟨(R Z825 u72 72),Z4536,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1517,Z5313,Z1517,Z1517⟩,⟨(R u101 Z2729 101),(R (R Z6587 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3447,(R (R Z7639 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1097 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5578,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2933 121),Z6891,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4028 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1208,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1208,Z1208⟩,⟨(R u74 Z2163 74),Z5974,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3160,Z7072,Z3160,Z3160⟩⟩,⟨⟨(R Z721 u110 110),Z4298,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1399 27),Z5104,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2497 57),Z6308,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3297,(R (R Z7407 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z901,Z4594,Z901,Z901⟩,⟨Z1543,Z5364,Z1543,Z1543⟩,⟨(R Z2779 u38 38),Z6716,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R (R Z7849 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4688,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),Z5429,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2819,Z6768,Z2819,Z2819⟩⟩,⟨⟨(R Z192 u72 72),Z3866,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1133,(R (R Z4798 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1799,Z5734,Z1799,Z1799⟩,⟨(R u57 Z2953 57),Z6945,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4110,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1250 u72 72),(R (R Z4899 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,Z6030,Z2276,Z2276⟩,⟨(R Z3208 u110 110),(R (R Z7141 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u111 Z766 111),Z4368,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u21 Z1461 21),Z5146,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2584,Z6392,Z2584,Z2584⟩,⟨Z3317,(R (R Z7457 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z4738 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1626,Z5474,Z1626,Z1626⟩,⟨(R Z2857 u103 103),Z6797,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3974 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),(R (R Z4815 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1885 37),Z5809,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6983,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,⟨(R u74 Z1345 74),Z5027,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6088 u52 52) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3265,(R (R Z7316 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨(R Z803 u8 8),(R Z4476 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1505,Z5182,Z1505,Z1505⟩,⟨Z2639,Z6534,Z2639,Z2639⟩,⟨Z3380,Z7519,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u116 116),(R (R Z4757 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1649,Z5510,Z1649,Z1649⟩,⟨(R u104 Z2895 104),Z6846,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4004 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1194,(R (R Z4842 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5870,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 Z3118 57),Z7034,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4246,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1387 91),Z5090,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z6166,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,⟨Z3281,Z7361,Z3281,Z3281⟩⟩,⟨⟨Z830,Z4546,Z830,Z830⟩,⟨Z1524,Z5324,Z1524,Z1524⟩,⟨(R u101 Z2740 101),(R (R Z6690 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,(R (R Z7648 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3823,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1101 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u121 Z2937 121),Z6918,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4038 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1216,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1216,Z1216⟩,⟨(R u44 Z2179 44),Z5986,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3173,Z7084,Z3173,Z3173⟩⟩,⟨⟨Z727,Z4312,Z727,Z727⟩,⟨(R u27 Z1403 27),Z5113,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),(R (R Z6333 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,Z7424,Z3301,Z3301⟩⟩,⟨⟨Z910,Z4616,Z910,Z910⟩,⟨Z1547,Z5371,Z1547,Z1547⟩,⟨Z2784,Z6722,Z2784,Z2784⟩,⟨Z3546,(R (R Z7729 u52 52) u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R (R Z7763 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z922,Z4640,Z922,Z922⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2794,Z6732,Z2794,Z2794⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3830,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,(R (R Z4786 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1752,(R Z5670 u36 36),Z1752,Z1752⟩,⟨(R u121 Z2942 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4048 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1227 u8 8),(R (R Z4874 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2226 44),Z5994,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3180,(R (R Z7114 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z752,Z4324,Z752,Z752⟩,⟨(R u91 Z1424 91),(R Z5128 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2537,Z6340,Z2537,Z2537⟩,⟨Z3306,Z7433,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4708,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z5440,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2834,Z6778,Z2834,Z2834⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1138,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1138,Z1138⟩,⟨(R Z1817 u103 103),Z5748,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2974 121),Z6956,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4128,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4909,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6046,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3233,Z7171,Z3233,Z3233⟩⟩,⟨⟨Z780,Z4408,Z780,Z780⟩,⟨Z1483,Z5161,Z1483,Z1483⟩,⟨(R Z2589 u116 116),(R (R Z6480 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,(R (R Z7485 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1015 u52 52),(R (R Z4744 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1634,Z5480,Z1634,Z1634⟩,⟨Z2868,Z6820,Z2868,Z2868⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u21 Z1160 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),Z5815,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6997 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4176,Z669,Z669⟩,⟨(R u74 Z1353 74),Z5076,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u111 Z2412 111),Z6098,(R u111 Z2412 111),(R u111 Z2412 111)⟩,⟨Z3270,Z7340,Z3270,Z3270⟩⟩,⟨⟨Z810,(R Z4516 u36 36),Z810,Z810⟩,⟨Z1510,Z5188,Z1510,Z1510⟩,⟨Z2646,Z6558,Z2646,Z2646⟩,⟨Z3388,(R (R Z7535 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4762 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1654,Z5530,Z1654,Z1654⟩,⟨(R u57 Z2915 57),Z6855,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4014 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1199,(R (R Z4850 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2106 121),Z5956,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3142 121),Z7057,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4264,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1392 91),Z5096,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2451 46),Z6254,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3290,(R (R Z7394 u52 52) u116 116),Z3290,Z3290⟩⟩,⟨⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1535,Z5333,Z1535,Z1535⟩,⟨Z2766,(R (R Z6700 u52 52) u116 116),Z2766,Z2766⟩,⟨Z3495,Z7658,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z7768,(R u1 Z11 1)⟩,⟨Z930,Z4662,Z930,Z930⟩,⟨(R u27 Z1560 27),Z5415,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2803 u102 102),Z6738,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,⟨Z1110,(R (R Z4790 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1761 u102 102),Z5678,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2946,Z6932,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R Z4084 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R (R Z4886 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2233 44),(R (R Z6016 u52 52) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3195,Z7119,Z3195,Z3195⟩⟩,⟨⟨Z758,Z4348,Z758,Z758⟩,⟨(R u91 Z1428 91),Z5132,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z3310,Z7441,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4722,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z5445,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2841,Z6784,Z2841,Z2841⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3881,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1142 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 Z1857 104),(R Z5757 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2978 121),Z6972,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4959,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2339 46),Z6060,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u111 Z3240 111),Z7296,(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩,⟨⟨Z789,Z4428,Z789,Z789⟩,⟨(R Z1498 u85 85),Z5169,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2593 u116 116),Z6489,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3726,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1026,(R (R Z4749 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨(R (R Z2882 u40 40) u52 52),Z6829,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z406,(R (R Z3991 u8 8) u72 72),Z406,Z406⟩,⟨Z1173,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1173,Z1173⟩,⟨(R u37 Z1971 37),Z5847,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z3100 u116 116),(R (R Z7005 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z674,Z4184,Z674,Z674⟩,⟨(R u91 Z1379 91),Z5082,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2420 111),Z6126,(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3274,(R (R Z7349 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨Z819,Z4526,Z819,Z819⟩,⟨Z1514,Z5192,Z1514,Z1514⟩,⟨(R u37 Z2712 37),Z6568,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3443,Z7565,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4767 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1658,Z5556,Z1658,Z1658⟩,⟨(R u121 Z2930 121),Z6881,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4022 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1203,(R (R Z4856 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u46 Z2122 46),Z5966,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3150 121),Z7068,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4288,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1396 27),Z5100,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 Z2471 111),Z6286,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨Z3294,Z7399,Z3294,Z3294⟩⟩,⟨⟨Z894,(R Z4584 u36 36),Z894,Z894⟩,⟨Z1540,Z5354,Z1540,Z1540⟩,⟨(R Z2776 u38 38),Z6712,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3519,Z7685,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,Z7794,(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z4670,Z934,Z934⟩,⟨(R u27 Z1570 27),Z5423,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2811,Z6747,Z2811,Z2811⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,(R (R Z4795 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1786 u36 36),Z5707,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u57 Z2950 57),(R (R Z6942 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,⟨Z1240,(R (R Z4895 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 Z2242 44),Z6024,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3205 u110 110),(R (R Z7133 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u111 Z763 111),Z4360,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨Z2573,(R (R Z6387 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3314,Z7450,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4730,Z989,Z989⟩,⟨Z1621,Z5462,Z1621,Z1621⟩,⟨(R Z2853 u103 103),Z6794,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3886,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1146 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1880 37),Z5796,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2982 121),Z6980,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4156,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1329,Z5005,Z1329,Z1329⟩,⟨(R u46 Z2348 46),(R (R Z6085 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u111 Z3257 111),Z7306,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z800,Z4460,Z800,Z800⟩,⟨Z1502,Z5176,Z1502,Z1502⟩,⟨(R Z2616 u52 52),(R (R Z6518 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3375,Z7510,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3745,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1036,(R (R Z4754 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1646,Z5507,Z1646,Z1646⟩,⟨Z2889,Z6839,Z2889,Z2889⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3998 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1183,(R (R Z4838 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5851,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨Z3105,(R (R Z7031 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u46 Z681 46),Z4226,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1383 91),Z5087,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u111 (R Z2429 u103 103) 111),(R (R Z6155 u52 52) u116 116),(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,⟨Z3278,(R (R Z7358 u52 52) u116 116),Z3278,Z3278⟩⟩,⟨⟨(R Z827 u72 72),Z4540,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1518,(R Z5317 u36 36),Z1518,Z1518⟩,⟨(R u101 Z2732 101),(R (R Z6588 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3449,Z7640,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1098 21),(R (R Z4772 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5579,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2934 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4032 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1210,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1210,Z1210⟩,⟨(R (R Z2164 u108 108) u110 110),Z5976,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨Z3167,(R (R Z7078 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨(R u27 Z1400 27),Z5109,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2499 57),Z6310,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3298,Z7408,Z3298,Z3298⟩⟩,⟨⟨Z904,Z4596,Z904,Z904⟩,⟨Z1544,Z5365,Z1544,Z1544⟩,⟨Z2780,Z6717,Z2780,Z2780⟩,⟨Z3525,(R (R Z7701 u52 52) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R (R Z7850 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4692,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),Z5430,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2824,Z6769,Z2824,Z2824⟩⟩,⟨⟨(R Z193 u72 72),Z3868,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,(R (R Z4799 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1801,Z5735,Z1801,Z1801⟩,⟨(R u57 Z2954 57),Z6947,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4112,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1251 u72 72),(R (R Z4900 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6038,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3209 u110 110),(R (R Z7167 u52 52) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u111 Z768 111),Z4376,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u21 Z1467 21),(R Z5151 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R (R Z4740 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1627,Z5475,Z1627,Z1627⟩,⟨(R Z2858 u103 103),(R (R Z6802 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3976 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1152 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5811,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6988 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,⟨(R u74 Z1347 74),Z5061,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6090,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3266,Z7332,Z3266,Z3266⟩⟩,⟨⟨Z804,Z4500,Z804,Z804⟩,⟨Z1506,Z5183,Z1506,Z1506⟩,⟨(R Z2641 u116 116),(R (R Z6553 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3382,(R (R Z7527 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1650,Z5518,Z1650,Z1650⟩,⟨(R u104 Z2899 104),Z6847,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4006 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1195 u85 85),(R (R Z4845 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),Z5871,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),Z7035,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4254,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1388 91),Z5091,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6236,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,⟨Z3282,(R (R Z7366 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4548,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1526,Z5325,Z1526,Z1526⟩,⟨(R Z2748 u85 85),(R (R Z6692 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3471,Z7649,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3824,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R (R Z4780 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5596,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2938 121),Z6920,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4040 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,(R (R Z4869 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2185,Z5987,Z2185,Z2185⟩,⟨(R u46 Z3174 46),Z7085,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z735,Z4314,Z735,Z735⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2523 121),(R (R Z6334 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3302,Z7425,Z3302,Z3302⟩⟩,⟨⟨Z913,Z4622,Z913,Z913⟩,⟨Z1548,Z5372,Z1548,Z1548⟩,⟨Z2786,(R (R Z6727 u52 52) u116 116),Z2786,Z2786⟩,⟨Z3547,(R (R Z7737 u52 52) u116 116),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7764 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z924,Z4644,Z924,Z924⟩,⟨(R u27 Z1554 27),Z5389,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2797,Z6734,Z2797,Z2797⟩⟩,⟨⟨Z175,Z3833,Z175,Z175⟩,⟨Z1107,(R (R Z4787 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1753,Z5674,Z1753,Z1753⟩,⟨(R u121 Z2943 121),Z6929,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4050,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,(R (R Z4875 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2227 44),(R (R Z6013 u52 52) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3186,Z7115,Z3186,Z3186⟩⟩,⟨⟨Z753,Z4328,Z753,Z753⟩,⟨(R u91 Z1425 91),Z5129,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,Z6344,Z2541,Z2541⟩,⟨Z3307,Z7434,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4712,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z5441,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2836,Z6779,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3877,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1139,(R (R Z4804 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u104 Z1845 104),Z5749,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2975 121),Z6957,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4130,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4943,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6048,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3234 u47 47),Z7172,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z783,Z4412,Z783,Z783⟩,⟨(R Z1494 u85 85),Z5162,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2590 u116 116),Z6484,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3352,Z7486,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,(R (R Z4746 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1635,Z5488,Z1635,Z1635⟩,⟨Z2874,(R (R Z6825 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3986 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u21 Z1162 21),(R (R Z4824 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),Z5816,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3052,Z6998,Z3052,Z3052⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨Z1355,Z5077,Z1355,Z1355⟩,⟨(R u111 Z2414 111),Z6100,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3271,Z7341,Z3271,Z3271⟩⟩,⟨⟨Z813,Z4520,Z813,Z813⟩,⟨Z1511,Z5189,Z1511,Z1511⟩,⟨Z2700,Z6562,Z2700,Z2700⟩,⟨Z3390,(R (R Z7561 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4764 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1655,Z5535,Z1655,Z1655⟩,⟨(R u57 Z2916 57),(R (R Z6878 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4016 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1200 u85 85),(R (R Z4851 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),Z5958,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3143 121),Z7058,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4272,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1393 91),Z5097,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2454 44),(R (R Z6278 u52 52) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3291,Z7395,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z872 65),(R Z4568 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1537,Z5337,Z1537,Z1537⟩,⟨Z2768,Z6706,Z2768,Z2768⟩,⟨Z3508,(R (R Z7682 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R (R Z7791 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z931,Z4664,Z931,Z931⟩,⟨(R u27 Z1564 27),Z5417,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2804 u102 102),(R (R Z6744 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z183,Z3858,Z183,Z183⟩,⟨Z1111,(R (R Z4791 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,(R (R Z4887 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 Z2235 44),Z6018,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3197,(R (R Z7124 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u111 Z759 111),Z4352,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1429 91),Z5134,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2562 u52 52),Z6362,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3311,Z7442,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4724,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨Z2845,(R (R Z6789 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z294 u72 72),Z3882,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4809 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5784 u36 36),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2979 121),Z6973,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z631,(R Z4150 u36 36),Z631,Z631⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4963,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2341 46),Z6062,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u111 Z3245 111),(R (R Z7303 u52 52) u116 116),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z793,Z4444,Z793,Z793⟩,⟨(R Z1499 u85 85),Z5170,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2594,Z6491,Z2594,Z2594⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R (R Z4751 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1642,Z5496,Z1642,Z1642⟩,⟨(R (R Z2884 u40 40) u52 52),Z6830,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z3992 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1180,(R (R Z4829 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1974 37),Z5848,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z3101 u108 108),Z7006,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u46 Z675 46),Z4188,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1380 91),Z5083,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u111 Z2421 111),Z6130,(R u111 Z2421 111),(R u111 Z2421 111)⟩,⟨Z3275,Z7350,Z3275,Z3275⟩⟩,⟨⟨Z822,Z4528,Z822,Z822⟩,⟨Z1515,Z5213,Z1515,Z1515⟩,⟨(R u37 Z2714 37),(R (R Z6585 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3445,Z7566,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z4768 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5574,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2931 121),Z6882,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4024 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1205,(R (R Z4857 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u46 (R u44 Z2128 44) 46),Z5967,(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨Z3155,Z7070,Z3155,Z3155⟩⟩,⟨⟨Z711,Z4292,Z711,Z711⟩,⟨(R u27 Z1397 27),Z5101,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u104 Z2481 104),Z6288,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3295,Z7400,Z3295,Z3295⟩⟩,⟨⟨Z896,(R Z4588 u36 36),Z896,Z896⟩,⟨Z1541,Z5361,Z1541,Z1541⟩,⟨(R Z2777 u38 38),Z6713,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3521,(R (R Z7693 u52 52) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7795,(R u65 Z19 65)⟩,⟨Z935,Z4672,Z935,Z935⟩,⟨(R u27 Z1571 27),Z5425,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2813,Z6765,Z2813,Z2813⟩⟩,⟨⟨(R Z190 u72 72),Z3862,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1115,(R (R Z4796 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1787 u36 36),(R Z5714 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2951 57),Z6943,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨Z1242,(R (R Z4896 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6026,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3206,Z7134,Z3206,Z3206⟩⟩,⟨⟨Z764,Z4362,Z764,Z764⟩,⟨(R u21 Z1455 21),Z5141,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2574,(R (R Z6388 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3315,Z7451,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z992,Z4732,Z992,Z992⟩,⟨Z1622,Z5463,Z1622,Z1622⟩,⟨(R Z2855 u103 103),Z6795,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z300,Z3888,Z300,Z300⟩,⟨Z1147,(R (R Z4813 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1882 37),Z5805,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6981,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,⟨(R Z1330 u10 10),Z5022,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z6086 u52 52) u116 116),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3259,Z7308,Z3259,Z3259⟩⟩,⟨⟨(R Z801 u8 8),Z4464,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1503,Z5180,Z1503,Z1503⟩,⟨(R Z2618 u52 52),(R (R Z6520 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3376,Z7512,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u116 116),(R (R Z4755 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1647,Z5508,Z1647,Z1647⟩,⟨(R u104 Z2893 104),(R (R Z6844 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4000 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1184,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1184,Z1184⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5866,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z3106 57),(R (R Z7032 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z685,Z4238,Z685,Z685⟩,⟨(R u91 Z1384 91),Z5088,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R Z2430 u103 103) 111),(R (R Z6156 u52 52) u116 116),(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,⟨Z3279,Z7359,Z3279,Z3279⟩⟩,⟨⟨(R Z828 u72 72),Z4542,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1519,Z5318,Z1519,Z1519⟩,⟨(R u101 Z2734 101),Z6594,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,Z7642,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨(R u21 Z1099 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5584,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2935 121),Z6900,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4034 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1212,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1212,Z1212⟩,⟨Z2170,Z5984,Z2170,Z2170⟩,⟨(R u46 Z3168 46),Z7081,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z725,Z4304,Z725,Z725⟩,⟨(R u27 Z1401 27),Z5111,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2503 57),Z6312,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3299,Z7409,Z3299,Z3299⟩⟩,⟨⟨Z906,Z4608,Z906,Z906⟩,⟨Z1545,Z5366,Z1545,Z1545⟩,⟨Z2781,Z6719,Z2781,Z2781⟩,⟨Z3539,Z7703,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R (R Z7851 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4696,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2828,(R (R Z6775 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3873,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1135,(R (R Z4800 u8 8) u72 72),Z1135,Z1135⟩,⟨(R Z1812 u103 103),Z5736,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u57 Z2955 57),Z6948,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4114,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1252 u72 72),(R (R Z4901 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2294 37),Z6040,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3210 u110 110),(R (R Z7168 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u111 Z770 111),Z4380,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1470,(R Z5153 u36 36),Z1470,Z1470⟩,⟨Z2586,Z6456,Z2586,Z2586⟩,⟨Z3331,Z7460,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1628,Z5476,Z1628,Z1628⟩,⟨Z2859,Z6804,Z2859,Z2859⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1155,(R (R Z4817 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u101 Z1898 101),Z5812,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6989,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4168,Z665,Z665⟩,⟨(R u74 Z1350 74),Z5067,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6092,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3267,Z7333,Z3267,Z3267⟩⟩,⟨⟨Z806,Z4504,Z806,Z806⟩,⟨Z1507,Z5184,Z1507,Z1507⟩,⟨(R Z2642 u116 116),(R (R Z6554 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,Z7528,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),(R (R Z4759 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1651,Z5519,Z1651,Z1651⟩,⟨(R u104 Z2901 104),(R (R Z6852 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4008 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1196 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),Z5872,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3136 121),Z7036,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4256,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1389 91),(R Z5092 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨Z3283,Z7368,Z3283,Z3283⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4550,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1527,Z5326,Z1527,Z1527⟩,⟨Z2753,(R (R Z6694 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3472,Z7650,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3826,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1103 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5606,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2939 121),Z6921,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4042 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1223,(R (R Z4870 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u111 Z2207 111),Z5988,(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨(R u46 Z3175 46),(R (R Z7091 u52 52) u116 116),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z738,Z4316,Z738,Z738⟩,⟨(R u91 Z1421 91),Z5116,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2525 121),(R (R Z6335 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,(R (R Z7430 u52 52) u116 116),Z3303,Z3303⟩⟩,⟨⟨Z914,Z4624,Z914,Z914⟩,⟨Z1549,Z5385,Z1549,Z1549⟩,⟨Z2788,Z6728,Z2788,Z2788⟩,⟨Z3550,Z7738,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R (R Z7765 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨(R u27 Z1558 27),Z5401,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2800 u102 102),Z6736,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z176,Z3835,Z176,Z176⟩,⟨Z1108,(R (R Z4788 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1754,Z5676,Z1754,Z1754⟩,⟨(R u121 Z2944 121),Z6930,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4054,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,(R (R Z4878 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u44 Z2229 44),(R (R Z6014 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3188,Z7117,Z3188,Z3188⟩⟩,⟨⟨(R u111 Z754 111),Z4336,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1426 91),Z5130,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2547,Z6346,Z2547,Z2547⟩,⟨Z3308,Z7435,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4716,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z5442,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2837,Z6781,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3879,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1140,(R (R Z4805 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨(R u121 Z2976 121),Z6958,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4132,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4952,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),Z6056,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3236 u47 47),Z7293,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z784,Z4416,Z784,Z784⟩,⟨(R Z1495 u85 85),Z5163,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2591 u116 116),Z6486,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3353,Z7487,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R (R Z4747 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1636,Z5491,Z1636,Z1636⟩,⟨(R (R Z2880 u40 40) u52 52),Z6826,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3988 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1164 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5837,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z3074 u52 52),Z6999,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u27 Z1377 27),Z5079,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 Z2415 111),Z6110,(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨Z3272,Z7342,Z3272,Z3272⟩⟩,⟨⟨Z815,Z4522,Z815,Z815⟩,⟨Z1512,Z5190,Z1512,Z1512⟩,⟨(R u37 Z2703 37),Z6564,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3427,(R (R Z7562 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4765 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1656,Z5536,Z1656,Z1656⟩,⟨(R u57 Z2923 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4018 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1201,(R (R Z4852 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2112,Z5960,Z2112,Z2112⟩,⟨(R u121 Z3144 121),Z7059,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z705,(R Z4274 u36 36),Z705,Z705⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨(R u111 (R u104 Z2469 104) 111),(R (R Z6280 u52 52) u116 116),(R u111 (R u104 Z2469 104) 111),(R u111 (R u104 Z2469 104) 111)⟩,⟨Z3292,Z7396,Z3292,Z3292⟩⟩,⟨⟨(R Z878 u85 85),(R Z4572 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1538,Z5338,Z1538,Z1538⟩,⟨Z2771,Z6707,Z2771,Z2771⟩,⟨Z3512,(R (R Z7683 u52 52) u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R (R Z7792 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z932,Z4666,Z932,Z932⟩,⟨(R u27 Z1565 27),Z5420,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2805 u102 102),Z6745,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1112,(R (R Z4792 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1763 u102 102),Z5703,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2948 57),Z6935,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4090,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,(R (R Z4888 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2236 44),Z6020,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3199,Z7126,Z3199,Z3199⟩⟩,⟨⟨(R u111 Z760 111),Z4354,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1430 91),Z5135,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2563 u52 52),(R (R Z6385 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3312,Z7444,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4726,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨Z2847,Z6790,Z2847,Z2847⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3883,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1144 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1878 37),(R Z5786 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2980 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4152 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4964,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2342 46),Z6064,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u111 Z3247 111),Z7304,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z796,Z4448,Z796,Z796⟩,⟨Z1500,Z5172,Z1500,Z1500⟩,⟨Z2606,Z6492,Z2606,Z2606⟩,⟨Z3372,(R (R Z7508 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R Z4752 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1643,Z5498,Z1643,Z1643⟩,⟨Z2887,(R (R Z6835 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3994 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1181,(R (R Z4834 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u104 Z2054 104),Z5849,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7007,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z679,Z4190,Z679,Z679⟩,⟨(R u91 Z1381 91),Z5084,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2424 111),Z6136,(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3276,Z7351,Z3276,Z3276⟩⟩,⟨⟨(R Z824 u72 72),Z4532,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1516,Z5279,Z1516,Z1516⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6586 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3446,Z7633,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1096 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5576,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2932 121),Z6883,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4026 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1206,(R (R Z4858 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u74 Z2152 74),Z5972,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3158,Z7071,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z714 74),Z4296,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1398 27),Z5103,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),Z6292,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,Z7402,Z3296,Z3296⟩⟩,⟨⟨Z898,Z4592,Z898,Z898⟩,⟨Z1542,(R Z5363 u36 36),Z1542,Z1542⟩,⟨(R Z2778 u38 38),Z6715,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3522,Z7694,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7796,(R u65 Z20 65)⟩,⟨Z936,Z4680,Z936,Z936⟩,⟨(R u27 Z1572 27),Z5428,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2815,Z6767,Z2815,Z2815⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨Z1132,(R (R Z4797 u8 8) u72 72),Z1132,Z1132⟩,⟨(R Z1788 u36 36),(R Z5715 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2952 57),Z6944,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z570,Z4108,Z570,Z570⟩,⟨Z1245,(R (R Z4898 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6028,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3207 u110 110),Z7135,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u111 Z765 111),Z4364,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u21 Z1456 21),Z5144,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2577,Z6390,Z2577,Z2577⟩,⟨Z3316,Z7452,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R (R Z4735 u8 8) u72 72),Z995,Z995⟩,⟨Z1623,Z5473,Z1623,Z1623⟩,⟨(R Z2856 u103 103),Z6796,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3890,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1148,(R (R Z4814 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1883 37),Z5808,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6982,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,⟨Z1344,Z5025,Z1344,Z1344⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6087 u52 52) u116 116),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3264,Z7310,Z3264,Z3264⟩⟩,⟨⟨(R Z802 u8 8),Z4468,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1504,Z5181,Z1504,Z1504⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,⟨Z3378,(R (R Z7518 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨(R Z1038 u116 116),(R (R Z4756 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1648,Z5509,Z1648,Z1648⟩,⟨Z2894,Z6845,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4002 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1193,(R (R Z4840 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5869,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z3112 57),(R (R Z7033 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4240,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1385 91),Z5089,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z6162,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,⟨Z3280,Z7360,Z3280,Z3280⟩⟩,⟨⟨(R Z829 u72 72),Z4544,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1520,Z5320,Z1520,Z1520⟩,⟨(R u101 Z2738 101),Z6596,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,Z7643,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u21 Z1100 21),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5586,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2936 121),Z6917,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4036 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1214,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1214,Z1214⟩,⟨(R u44 Z2172 44),Z5985,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u46 Z3172 46),Z7083,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z726,Z4308,Z726,Z726⟩,⟨(R u27 Z1402 27),Z5112,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z6316,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,Z7423,Z3300,Z3300⟩⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨Z1546,Z5370,Z1546,Z1546⟩,⟨Z2783,Z6720,Z2783,Z2783⟩,⟨Z3545,(R (R Z7727 u52 52) u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7852,(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4700,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2829,Z6776,Z2829,Z2829⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1136,(R (R Z4801 u8 8) u72 72),Z1136,Z1136⟩,⟨(R Z1813 u103 103),Z5737,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2956 57),Z6949,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4122,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1253 u72 72),(R (R Z4902 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6042,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3211,(R (R Z7169 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z771,(R Z4382 u36 36),Z771,Z771⟩,⟨Z1476,(R Z5155 u36 36),Z1476,Z1476⟩,⟨Z2587,Z6460,Z2587,Z2587⟩,⟨Z3339,(R (R Z7483 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1013 u52 52),(R (R Z4742 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1629,Z5478,Z1629,Z1629⟩,⟨Z2861,Z6805,Z2861,Z2861⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3979 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1157,(R (R Z4819 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1899 101),Z5813,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6990,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4172,Z666,Z666⟩,⟨Z1351,Z5073,Z1351,Z1351⟩,⟨(R u111 Z2409 111),Z6094,(R u111 Z2409 111),(R u111 Z2409 111)⟩,⟨Z3268,Z7334,Z3268,Z3268⟩⟩,⟨⟨Z807,Z4506,Z807,Z807⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨(R Z2644 u116 116),(R (R Z6555 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3385,Z7529,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),(R (R Z4760 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1652,Z5521,Z1652,Z1652⟩,⟨(R u104 Z2905 104),Z6853,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1197 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z5939 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3137 121),Z7054,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,Z4258,Z699,Z699⟩,⟨(R u91 Z1390 91),Z5093,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6240,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3284,(R (R Z7392 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4552,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1529,Z5327,Z1529,Z1529⟩,⟨Z2758,(R (R Z6696 u52 52) u116 116),Z2758,Z2758⟩,⟨Z3475,(R (R Z7656 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3828,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1104 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5661,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z6922,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4044 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1224 u8 8),(R (R Z4871 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2220 u108 108),Z5990,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u46 Z3177 46),Z7108,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z747 u47 47),Z4320,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1422 91),Z5125,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),(R (R Z6336 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3304,Z7431,Z3304,Z3304⟩⟩,⟨⟨Z918,Z4636,Z918,Z918⟩,⟨Z1551,Z5386,Z1551,Z1551⟩,⟨Z2790,Z6729,Z2790,Z2790⟩,⟨Z3551,Z7739,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32972 ok32972)
