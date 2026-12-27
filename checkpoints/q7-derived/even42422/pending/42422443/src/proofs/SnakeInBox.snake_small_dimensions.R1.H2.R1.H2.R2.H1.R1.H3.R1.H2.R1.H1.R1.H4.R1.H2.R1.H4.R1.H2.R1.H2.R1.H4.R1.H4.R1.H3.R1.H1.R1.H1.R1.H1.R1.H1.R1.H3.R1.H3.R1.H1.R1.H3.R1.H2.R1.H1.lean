import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36247 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178801) (lf 1044943972181082182) (lf 155655)) (node (lf 10625612834976808796184) (lf 12885819456) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8486466157489704943750) (lf 135801497845808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 8560280119092047478796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 17985404941) (lf 3457383) (lf 9445777922907221852254) (lf 17985404941)) (node (lf 19999309882) (lf 900822191330246696) (lf 19999309882) (lf 19999309882)) (node (lf 12544308438262509879316) (lf 15838666860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 127552879132686) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 15033983072) (lf 5838725143) (lf 5838725143)) (node (lf 134152566751380) (lf 720650710592782344) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909938719) (lf 8559955857719852957704) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224653533) (lf 8560289130689348747284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830093) (lf 98966247473176) (lf 2214830093) (lf 2214830093)) (node (lf 1423205655862738972) (lf 9530433550) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 129757943210210) (lf 7305550241306580729868) (lf 129757943210210) (lf 129757943210210)) (node (lf 3252619) (lf 1071953479075233824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 9445732873716808532038) (lf 7158066364012550996100)) (node (lf 1008894837821505688) (lf 138553498501216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695939) (lf 1062946277069520944) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 81373390077966) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394254614662) (lf 3424627) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228243471) (lf 109963243782196) (lf 4228243471) (lf 4228243471)) (node (lf 1108003719927611542) (lf 130856648409139) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 7305604288900155785236) (lf 974951) (lf 974951))) (node (node (lf 10330428900450345598996) (lf 107213658914856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564823) (lf 1044933528968298504) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 87970057289736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 792718202181648410) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572181645) (lf 123155772080156) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 12013699092) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 9445399575458545303564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244301) (lf 129753110380576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 130856782643280) (lf 13355786375)) (node (lf 15503532199) (lf 810742501396086812) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 1044943972181000243) (lf 5436465167) (lf 5436465167)) (node (lf 70926084186161) (lf 6493974567954688507918) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 1135017069743407162) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 130857722863724) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 792714903646765076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 891811141905858572) (lf 12416622761) (lf 12416622761)) (node (lf 12987084341976450695200) (lf 8117459179931387346952) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023743073) (lf 990876586591518746) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52228882915343) (lf 125355600674856) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744817) (lf 84667764465690) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605860044900) (lf 8707583855704349605900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 9445795903220870905888) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370117) (lf 3195229) (lf 140753058660456) (lf 110511187370117)) (node (lf 97318121824393) (lf 6862945487022662680606) (lf 97318121824393) (lf 97318121824393)) (node (lf 184725470445649) (lf 122053777408080) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007251) (lf 1071953477867274254) (lf 2007251) (lf 2007251))) (node (node (lf 99516339658901) (lf 1597612) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1144052852273938544) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 7305550239107557474312) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 990873288056635412) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1144037463741677664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451705688242) (lf 135805659086860) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772459235) (lf 8191345235418162102280) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969569) (lf 8560289133987883630618) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 122606218076303) (lf 102266661453876) (lf 122606218076303) (lf 122606218076303)) (node (lf 2654292) (lf 87968916832288) (lf 2654292) (lf 2654292)) (node (lf 1117020815994978472) (lf 8707754992490189996044) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326241) (lf 122057602613296) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 122059079008326) (lf 1204357)) (node (lf 10625756967207516209176) (lf 14228717652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127556839325832) (lf 990888681219186736) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399517284) (lf 8560289126291302236172) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828891447050372) (lf 3178861) (lf 9445795942803289505896) (lf 918828891447050372)) (node (lf 15839133869) (lf 864783494948585512) (lf 15839133869) (lf 15839133869)) (node (lf 120960574963860) (lf 1949815) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980582645) (lf 8560280120191559106574) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 15436636262) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 891811141637423112) (lf 319511) (lf 319511)) (node (lf 105785658228184424664121374) (lf 6493947543058389352456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153060609606910172) (lf 1071984264595963924) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237020685) (lf 125354526933016) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592287) (lf 1062947927880466446) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 8559928838321111941132) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8707755003485306273824) (lf 3326211) (lf 3326211)))) (node (node (node (lf 81373256810629) (lf 3195205) (lf 1153052359779156038) (lf 81373256810629)) (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (node (lf 1794243) (lf 135805659381808) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 8707529813608332689422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 116561655726164) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376104027) (lf 1112518865231642718) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8559982885914686996500) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 107214464712756) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023575) (lf 130853897306120) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 8707583853505326350344) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8560081968405024210970) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990878240020267148) (lf 139648446742556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 990873289868673044) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 84671790792716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 8560280130087163756576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 1153051255569743952) (lf 13355901063)) (node (lf 15503581351) (lf 6641611578635998052380) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 130855171833907) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 8191075022739054264334) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29138736029715) (lf 3473791) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369155862660497448) (lf 9298167925027583557696) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956933029675162) (lf 5239505895649074839560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8560081965106489327636) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738707987) (lf 107214866874426) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 12013633548) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 9445624753240890982408) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590849) (lf 130852219125786) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86441664369572614550765582) (lf 12081004596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197695649) (lf 12013748250) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659625) (lf 792710505600253964) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522841) (lf 8117459201921619902512) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900803497552822404) (lf 3342685) (lf 8560289170271767347292) (lf 900803497552822404)) (node (lf 128105521225897) (lf 900822190659158046) (lf 128105521225897) (lf 128105521225897)) (node (lf 5839151123) (lf 15973376080) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 8191246159524894654478) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 108863664611398) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 8190993954647226564616) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615709) (lf 130851816472596) (lf 8389615709) (lf 8389615709))) (node (node (lf 18143888236557) (lf 1144039662764933220) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362559517) (lf 1112470481350590478) (lf 4362559517) (lf 4362559517)) (node (lf 15772442787) (lf 9445723832432693313544) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751809) (lf 8707908122574102265882) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191075032088930599054) (lf 136351522422836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468229559387799623) (lf 990879885126164512) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 893035) (lf 990868890010124300) (lf 893035) (lf 893035)) (node (lf 3309861) (lf 140749300564016) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 140750776959046) (lf 1204359)) (node (lf 106113677910169) (lf 1638512) (lf 106113677910169) (lf 106113677910169)) (node (lf 876623) (lf 999897535378866224) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 1071984264059093004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750407) (lf 3342701) (lf 25840603750407) (lf 25840603750407)) (node (lf 129754184654988) (lf 109962437984296) (lf 129754184654988) (lf 129754184654988)) (node (lf 1761367) (lf 17181892736) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8560289127390813863950) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 135798813491208) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 8117261021547782684680) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093889002893577470014) (lf 1153052356423712788) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 88521223397517) (lf 139648178307096) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 1112473780288176148) (lf 8523341883) (lf 8523341883)) (node (lf 13208400238713586106406) (lf 5682263784414951669772) (lf 13208400238713586106406) (lf 13208400238713586106406)) (node (lf 3178761) (lf 999887084515360800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 15838576720) (lf 2617319431)) (node (lf 19596607528) (lf 139654620758136) (lf 19596607528) (lf 19596607528)) (node (lf 1925259) (lf 13288128563) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 7305604285601620901902) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 136352865026168) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 1062977067421630568) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 6493974571253223391252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 125357413204068) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 806222408020246540) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 792708306576998408) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 108861986488346) (lf 2105473) (lf 2105473))) (node (node (lf 34636831121435) (lf 13423067166) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362592289) (lf 1112518860265586708) (lf 4362592289) (lf 4362592289)) (node (lf 57731273498665) (lf 8707556834106585333772) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293455) (lf 8560289137286418513952) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188972293469052934) (lf 3490133) (lf 15973711964) (lf 1188972293469052934)) (node (lf 26940786663433) (lf 7084387479601361141788) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972559) (lf 1153030368271532102) (lf 14966972559) (lf 14966972559)) (node (lf 958547) (lf 9445453619753585475598) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 13087473688) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 123158725001312) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332555767837) (lf 8559919828922833928200) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 108861583835156) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426366930962) (lf 1135014321366990912) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 999897532962947084) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564941984) (lf 1044909887320621064) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926621089857) (lf 129752707727386) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326811) (lf 15033794656) (lf 122606352326811) (lf 122606352326811)) (node (lf 1153027620231119008) (lf 990890334647713818) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899593) (lf 8560081960708442816524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277083) (lf 1071965574777061424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652502148) (lf 3318163) (lf 8707908158857985982556) (lf 900812294652502148)) (node (lf 1044936280432255142) (lf 837764099965665320) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430134419) (lf 16577691740) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 990869989521752078) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 1112466082901360648) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344028) (lf 9445372551661757775880) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389566557) (lf 127553281785876) (lf 8389566557) (lf 8389566557))) (node (node (lf 1946378261) (lf 139647305891952) (lf 1946378261) (lf 1946378261)) (node (lf 8389091357) (lf 720654009127665678) (lf 8389091357) (lf 8389091357)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (node (lf 1157564759124410560) (lf 1153052356826365978) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140077751713934) (lf 116560715481146) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504854511622) (lf 1062937480237834272) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726115) (lf 1152998479011381260) (lf 15906726115) (lf 15906726115)) (node (lf 3522857) (lf 1071977669405147184) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597579) (lf 3309885) (lf 9445723866517553774662) (lf 1597579)) (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679555) (lf 1044933531652653104) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598604) (lf 5903624714399380570126) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1216014783430770703) (lf 3457393) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288719375) (lf 8412724196293774934056) (lf 3288719375) (lf 3288719375)) (node (lf 122609976631447) (lf 1044956067815817308) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 1071984264193310734) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 990866690986631176) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 1071941382836535304) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985951) (lf 8117288053041151606810) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 81369229582356) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 81373255860236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293449) (lf 1153009474127659040) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 1044956066809086032) (lf 4764852231)) (node (lf 3154452519) (lf 900812294920142876) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 990900781685899334) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 8191048001141289992206) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410574) (lf 900822192135553076) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832853203) (lf 135805659840616) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 8191075026037589147668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828750302635278484) (lf 954870335466537012) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825541145) (lf 720652914179440652) (lf 3825541145) (lf 3825541145)) (node (lf 53332555735073) (lf 8560081958509419560968) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841345) (lf 8707755000186771390490) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165839) (lf 102265856147496) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575969) (lf 806241100657721370) (lf 8657575969) (lf 8657575969)) (node (lf 66528037642341) (lf 87970325725196) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 8707908125872637149216) (lf 3195157) (lf 3195157)))) (node (node (node (lf 145138219417609) (lf 3473751) (lf 15973728350) (lf 145138219417609)) (node (lf 7046766601) (lf 954873082634993692) (lf 7046766601) (lf 7046766601)) (node (lf 1513271053890756686) (lf 974928) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111830139851395718072385586) (lf 8117360104038119899150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318457409704) (lf 1117015860944175200) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839492374438441861148) (lf 5460875831733246869512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816747) (lf 8707754996888236507156) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407194837147) (lf 138551888470140) (lf 120407194837147) (lf 120407194837147)) (node (lf 1007675) (lf 1112518859728715788) (lf 1007675) (lf 1007675)) (node (lf 6913040483) (lf 127552476479496) (lf 6913040483) (lf 6913040483)) (node (lf 116061638501487749844697152) (lf 8560280126788628873242) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 122606352326799) (lf 16912842876) (lf 122606352326799) (lf 122606352326799)) (node (lf 1630403) (lf 1062947928685772826) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 108861046964236) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490079) (lf 1044931877553176624) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155085) (lf 3514795) (lf 9445795936206219739228) (lf 1155085)) (node (lf 7181131823) (lf 6862972514117985091624) (lf 7181131823) (lf 7181131823)) (node (lf 6241820755) (lf 15570722920) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056518695862450) (lf 130851413819406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 101167217918100) (lf 666607519627640840) (lf 101167217918100) (lf 101167217918100)) (node (lf 1826911) (lf 666607517010395144) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8191345242015231868948) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361947) (lf 85772107743256) (lf 6241361947) (lf 6241361947)) (node (lf 8389042205) (lf 78070694699022) (lf 8389042205) (lf 8389042205)) (node (lf 958565) (lf 9445795890026731372552) (lf 958565) (lf 958565)) (node (lf 1157563659344150720) (lf 8117360113933724549152) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (node (lf 127008023044231) (lf 891809487940640816) (lf 127008023044231) (lf 127008023044231)) (node (lf 1126030764565946594) (lf 129751768203276) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260715) (lf 8707908134668730171440) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 17314234374) (lf 3211569) (lf 1062958370958999622) (lf 17314234374)) (node (lf 10625756950164884652056) (lf 136352327729216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128106595147913) (lf 11811577904) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314408036) (lf 8707854071681992327180) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293049477) (lf 3506535) (lf 1071986468585308254) (lf 95118293049477)) (node (lf 163834346553390) (lf 8412553059507934543912) (lf 163834346553390) (lf 163834346553390)) (node (lf 121510330785941) (lf 16577822828) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 129751902421006) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838659591) (lf 15301959780) (lf 5838659591) (lf 5838659591)) (node (lf 466995) (lf 806232303356608520) (lf 466995) (lf 466995)) (node (lf 69825364418591) (lf 8707529810309797806088) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 8707863083279293595668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521677) (lf 102264782405656) (lf 51129505521677) (lf 51129505521677)) (node (lf 1423205656265392156) (lf 990869989521514510) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 134155989721314) (lf 639588118269378572) (lf 134155989721314) (lf 134155989721314)) (node (lf 3260675) (lf 9445525687243228184608) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9445777909713082318918) (lf 9463472261)) (node (lf 1008911880453079196) (lf 139653010145376) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1794255) (lf 1112518862144634928) (lf 1794255) (lf 1794255)) (node (lf 1135037413527748780) (lf 8117234003248553295886) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 927837190347636870) (lf 3473779) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11142112670088899641358) (lf 1026919682630516788) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1108007568553853078) (lf 130856649121884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 693635711844433940) (lf 974935) (lf 974935))) (node (node (lf 10330428896601853558792) (lf 1116999921246863400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023615) (lf 1112516660436992008) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 8117288043145546956808) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 96767358402586) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325179) (lf 16577101844) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 15973220384) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 1153043558988234832) (lf 10134610055)) (node (lf 11745419427) (lf 837764099160358940) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 1112516664597741638) (lf 6375989319) (lf 6375989319)) (node (lf 62129722499121) (lf 720654011073822734) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1008908578629353530) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 1153057310131617900) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 96766955749396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 32437673615379) (lf 109963646165050) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622745) (lf 891789700019830796) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450596896) (lf 8191246156226359771144) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70927023743041) (lf 999883785980477466) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882882575) (lf 11275206696) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744801) (lf 98416626106394) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282160193960349040680) (lf 1071944681639903244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408153) (lf 1153052357229019168) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3244381) (lf 15973843052) (lf 110512261111941)) (node (lf 128104984289447) (lf 8264898036627138740254) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839167571) (lf 127555362160720) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 891790796914212878) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235077) (lf 11678081070) (lf 117108257235077) (lf 117108257235077)) (node (lf 434227) (lf 135799215906830) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 639585919246123016) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 999880487445594132) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539877081226) (lf 125357412712548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 1153057303689166860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 8560280116893024223240) (lf 15369789603) (lf 15369789603)) (node (lf 141304358969537) (lf 8707863086577828479002) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218043535) (lf 105565196386356) (lf 122606218043535) (lf 122606218043535)) (node (lf 2654308) (lf 10737836064) (lf 2654308) (lf 2654308)) (node (lf 1925227) (lf 1071965572361142284) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 127555160834096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 127556637229126) (lf 1335429)) (node (lf 88521357631641) (lf 14362935382) (lf 88521357631641) (lf 88521357631641)) (node (lf 127556839325832) (lf 990890336124108848) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441600868452) (lf 1071978766500872204) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 918828892453707914) (lf 3195245) (lf 1153052362060857448) (lf 918828892453707914)) (node (lf 129754184654988) (lf 954873083440300072) (lf 129754184654988) (lf 129754184654988)) (node (lf 134154714497172) (lf 2023662) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114405) (lf 8707854072781503954958) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1138800) (lf 14429659287) (lf 14429659287)) (node (lf 974871) (lf 1112497968739041288) (lf 974871) (lf 974871)) (node (lf 105785658223678075989245982) (lf 7305604282303086018568) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1139548161054703836) (lf 9445777882225291624468) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6241361941) (lf 126454038577176) (lf 6241361941) (lf 6241361941)) (node (lf 8523358271) (lf 130853897355278) (lf 8523358271) (lf 8523358271)) (node (lf 13208400238713586335814) (lf 8707502790911056789516) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3514795) (lf 9445624766435030515744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3227973) (lf 14764703824) (lf 1105927)) (node (lf 124256760676515) (lf 16643981424) (lf 124256760676515) (lf 124256760676515)) (node (lf 1925315) (lf 1153019922709741616) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 1071938084704256014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 125357748748388) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 130856783339614) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 8707556838504631844884) (lf 2023639) (lf 2023639))) (node (node (lf 88520954929289) (lf 102266125246522) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 135805659054088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 1071944681371467784) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099733975230) (lf 8707655920994969059354) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990879889489035404) (lf 11544018974) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9371810785588751483038) (lf 999897533499818004) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1908841) (lf 8117261023746805940236) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 8707854082677108604960) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 122060555403356) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 900818891990007836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 130855172726854) (lf 16040714439) (lf 16040714439)) (node (lf 70926083956785) (lf 8560009904213916385294) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 1369155863667154990) (lf 1116998268758130752) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1810525) (lf 6493884492663606050824) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8707655917696434176020) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404224882845128286226) (lf 1144021520219095098) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 9396215820) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474209) (lf 9127460872) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889525345) (lf 120956614574106) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88521357615255) (lf 12483657786) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197630113) (lf 10335739930) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915977) (lf 96766418878476) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162395) (lf 8191246178216592326704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 900812293645844612) (lf 3162463) (lf 8707863122861712195676) (lf 900812293645844612)) (node (lf 128104984289417) (lf 9297996769550045495326) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430150867) (lf 14764703795) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8560181040999756775438) (lf 2023603) (lf 2023603))) (node (node (lf 7822122132367603810436) (lf 12483387450) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 1466487) (lf 1532083) (lf 1532083)) (node (lf 139103053652125) (lf 8559928836122088685576) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889492573) (lf 1153002877057892372) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830107) (lf 136348770959472) (lf 2214830107) (lf 2214830107)) (node (lf 8389140539) (lf 693632411363393550) (lf 8389140539) (lf 8389140539)) (node (lf 8634112179769926238370) (lf 8560289124092278980616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224555201) (lf 9445777885523826507802) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757849094) (lf 1112510064977739808) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 876643) (lf 999876089399083020) (lf 876643) (lf 876643)) (node (lf 3326245) (lf 8191345257408394657840) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 8191345269503022563398) (lf 1597575)) (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (node (lf 876635) (lf 999895882286219312) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 9445777877827245113356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997190170861574) (lf 3285391) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 1117002670025932840) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 999920075568562268) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549845) (lf 8707863079980758712334) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 16912572540) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 9127223304) (lf 1515687) (lf 1515687)) (node (lf 140202833862863) (lf 8191047997842755108872) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634616894) (lf 7305631313796454940698) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506840682651) (lf 92369446043676) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 806241100255068180) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 5903624713299868942348) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211529) (lf 1044923081460154400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1949776) (lf 4764803079)) (node (lf 19596607540) (lf 139654889193596) (lf 19596607540) (lf 19596607540)) (node (lf 8634058124478226382986) (lf 13289021510) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1076488969238724782) (lf 693632413309550606) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (node (lf 855780697969049742) (lf 1026943871886327904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107586587) (lf 1112518865902731368) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 720657309608706068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349897) (lf 139651064365182) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 806225706555179020) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 96766150443016) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 8117459189826991996954) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52229017165851) (lf 123155906297886) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543137) (lf 130853897404436) (lf 4362543137) (lf 4362543137)) (node (lf 66528037642343) (lf 1071941383104970764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326223) (lf 8707863089876363362336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 145137145552902) (lf 3359063) (lf 140752253354076) (lf 145137145552902)) (node (lf 3288670217) (lf 900822190524940316) (lf 3288670217) (lf 3288670217)) (node (lf 16040714383) (lf 1153057307581481030) (lf 16040714383) (lf 16040714383)) (node (lf 974931) (lf 7305703364793423233038) (lf 974931) (lf 974931))) (node (node (lf 10182836931263069331474) (lf 10470121500) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 106114751783081) (lf 125357748256868) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 8707493781512778776584) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8117459186528457113620) (lf 16980599019) (lf 16980599019))) (node (node (lf 10404369013426501148690) (lf 123158725681248) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1531963) (lf 1112511163147206668) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 130851011166216) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926620958785) (lf 15973171226) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521357582479) (lf 15302230116) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027620231053472) (lf 999897533902471194) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835899561) (lf 8707655913298387664908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293467) (lf 11811815472) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155211) (lf 3342687) (lf 1071984269427802204) (lf 1155211)) (node (lf 1044931881915957384) (lf 864785697729937448) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698569875) (lf 14898937907) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 999877188910710798) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309060) (lf 1638539) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466997) (lf 806222407751811080) (lf 466997) (lf 466997)) (node (lf 9298167940976811278492) (lf 5682263782215928414216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389501021) (lf 129752305074196) (lf 8389501021) (lf 8389501021))) (node (node (lf 51129237069845) (lf 139651063988336) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362510365) (lf 806241099852414990) (lf 4362510365) (lf 4362510365)) (node (lf 7315726437) (lf 1071984263790657544) (lf 7315726437) (lf 7315726437)) (node (lf 9482770506747171569856) (lf 7305703374689027883040) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1062947929088426016) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846266603) (lf 120955675049996) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 8560289146082511536176) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3326269) (lf 8560289158177139441734) (lf 1335443)) (node (lf 123708011454621) (lf 126458870415456) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794253) (lf 1044931878560006192) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598572) (lf 6493920524759159963662) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105864873598982) (lf 3482023) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 26941189316623) (lf 8486511172588747358248) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976533143) (lf 1062970470351863900) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 9445777878926756741134) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143619768329) (lf 107213927710748) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466535) (lf 990890333439754248) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 9445426594857286320136) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 8560009910810986151962) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 98416223453204) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 8117234002149041668108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 120957017227296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 130856648409168) (lf 9597689991)) (node (lf 6912548903) (lf 7822176177757792567324) (lf 6912548903) (lf 6912548903)) (node (lf 1695823) (lf 999907975236206643) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 8559982882616152113166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 1135017069340753972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846135515) (lf 1153049059969204328) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 8707583860102396117012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828746454143238280) (lf 107214464221236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639529) (lf 1112477078286237708) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 8707655911099364409352) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808625) (lf 1071965573300666394) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 17044242358287) (lf 105564391079976) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862469153) (lf 792718204798894106) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454227497) (lf 8117288045344570212364) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227925) (lf 1071984265401270304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 140752387571806) (lf 92919001325703)) (node (lf 31339370061833) (lf 1026930676673052700) (lf 31339370061833) (lf 31339370061833)) (node (lf 184724396580942) (lf 2023504) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 8191147080333092323342) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235091) (lf 11275427880) (lf 117108257235091) (lf 117108257235091)) (node (lf 105564995961004) (lf 1135030259722092640) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839492372788973043740) (lf 5682236760618164142088) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816731) (lf 1071965572898013204) (lf 17114816731) (lf 17114816731))) (node (node (lf 6862900449933387776138) (lf 1135023667417153620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341787) (lf 130851279364108) (lf 4228341787) (lf 4228341787)) (node (lf 7181475939) (lf 129751499767816) (lf 7181475939) (lf 7181475939)) (node (lf 141304359002361) (lf 8707854079378573721626) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122608365609119) (lf 17047060606) (lf 122608365609119) (lf 122608365609119)) (node (lf 1728707) (lf 130853897453594) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 8117459182130410602508) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178785) (lf 1062946276331094064) (lf 3178785) (lf 3178785)))) (node (node (node (lf 17985404941) (lf 3359079) (lf 1153052361255551068) (lf 17985404941)) (node (lf 19998916654) (lf 8264952085320225423400) (lf 19998916654) (lf 19998916654)) (node (lf 7852499029) (lf 16577790056) (lf 7852499029) (lf 7852499029)) (node (lf 8389599349) (lf 1152999578523009038) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 14362435670) (lf 5838675991) (lf 5838675991)) (node (lf 134152768102578) (lf 693629112828510216) (lf 134152768102578) (lf 134152768102578)) (node (lf 69825498701911) (lf 81372987424776) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 8707854076080038838292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 86871619387416) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423172670513905692) (lf 78073312182286) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 130307766132963) (lf 1153052355618406408) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162371) (lf 8191147090228696973344) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 13423345728) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489772093634) (lf 891811144321777712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 15973056524) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 1071984266475012144) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 130855171915846) (lf 1106053)) (node (lf 10625756967207516225564) (lf 138551351017536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15570903238) (lf 12013928496) (lf 15570903238) (lf 15570903238)) (node (lf 1639371844329750628) (lf 1071977666989228044) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 774704907278172292) (lf 3539303) (lf 1153052361389768798) (lf 774704907278172292)) (node (lf 130304007577741) (lf 900825489865179176) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007206549) (lf 1949747) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 15973072910) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 15302418532) (lf 10268893331) (lf 10268893331)) (node (lf 417831) (lf 806241099449761800) (lf 417831) (lf 417831)) (node (lf 105785658228184424664186958) (lf 1071938084301602824) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153060609606975724) (lf 1071978767037743124) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6241394717) (lf 13423018008) (lf 6241394717) (lf 6241394717)) (node (lf 4362592315) (lf 990890333842407438) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156770) (lf 78074720927756) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293443) (lf 891800692518862880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1071986466974695494) (lf 10000343173)) (node (lf 1008911880453079192) (lf 15301738596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1925327) (lf 130853897633840) (lf 1925327) (lf 1925327)) (node (lf 140203773485287) (lf 8191020979543525720078) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 927837191354310794) (lf 3506547) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524477583) (lf 98967590142004) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 1044957171353976926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 84672327663636) (lf 2040055) (lf 2040055))) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1368215) (lf 1062947927477813256) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 8191075019440519381000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 8117360110635189665818) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889489084564) (lf 10469900316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819226783) (lf 990873288056397844) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 7305604284502109274124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293453) (lf 140748226822176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 1153049056546455632) (lf 11208351879)) (node (lf 15503515811) (lf 864785696924631068) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 1062958375723958342) (lf 5302181903) (lf 5302181903)) (node (lf 70926084153425) (lf 87970459942926) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 1008916280579457088) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569883) (lf 140753461313587) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 8117360107336654782484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50029859659795) (lf 1008908580441292858) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 1112497969007476748) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 8560181037701221892104) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 1044919782925271066) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52231030431759) (lf 136350717116456) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115288670369) (lf 135800021450778) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835916005) (lf 9445453618654073847820) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473689) (lf 891809488611885104) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 140753327095916) (lf 110512261243017)) (node (lf 128104447402121) (lf 837764099294576670) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107603027) (lf 129754385449040) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 108861181181966) (lf 2056439) (lf 2056439))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 483379) (lf 98416626425882) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 78074452492296) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 1044916484390387732) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1117018065000661092) (lf 1286173) (lf 1286173)) (node (lf 137451504287898) (lf 666610813599121422) (lf 137451504287898) (lf 137451504287898)) (node (lf 15772475619) (lf 8707854069482969071624) (lf 15772475619) (lf 15772475619)) (node (lf 141304358772929) (lf 1071978767440396314) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 122608365592719) (lf 13423247412) (lf 122608365592719) (lf 122608365592719)) (node (lf 21744091220) (lf 12013797408) (lf 21744091220) (lf 21744091220)) (node (lf 7315742819) (lf 9445624755439914237964) (lf 7315742819) (lf 7315742819)) (node (lf 3195173) (lf 129754184122416) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 129755660517446) (lf 1597573)) (node (lf 106113677910173) (lf 15034024032) (lf 106113677910173) (lf 106113677910173)) (node (lf 15570903176) (lf 1112510066051481648) (lf 15570903176) (lf 15570903176)) (node (lf 130307900350637) (lf 9445732841830971326476) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 1153052362329292908) (lf 7527046286980775231620)) (node (lf 129754184654988) (lf 1008916278968844328) (lf 129754184654988) (lf 129754184654988)) (node (lf 1098999269653364884) (lf 17180917811) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114389) (lf 1071977667123445774) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 1597552) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 74772159815688) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 693629114774667272) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609204256988) (lf 1071986463619252244) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6241361933) (lf 10201464856) (lf 6241361933) (lf 6241361933)) (node (lf 4228341807) (lf 1153019920428040206) (lf 4228341807) (lf 4228341807)) (node (lf 13208400238713586335782) (lf 1071934786035105804) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3547567) (lf 10738073632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 14898937936) (lf 1006706695)) (node (lf 6778429481) (lf 16912449648) (lf 6778429481) (lf 6778429481)) (node (lf 1925339) (lf 108857020432435) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 9445399576558056931342) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221903) (lf 126457260376166) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255152219) (lf 135805659758686) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 1071941383641841684) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 107214867365946) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 1153019920025387016) (lf 1515577) (lf 1515577)) (node (lf 70925010329693) (lf 9445453616455050592264) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 1071953478672580634) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302559) (lf 102265185058846) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1044933529773604884) (lf 1581121) (lf 1581121)) (node (lf 62129454243941) (lf 8191048000041778364428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244303) (lf 1071977668331405344) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3342673) (lf 127558113624156) (lf 1122313)) (node (lf 1384489) (lf 7822230220953321111580) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 135805659562054) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188991568) (lf 8707583856803861233678) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 46732801122323) (lf 3309953) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155863667154984) (lf 9298276011418640646208) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53332555817045) (lf 630578719991365640) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 1071953478269927444) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404368998033204142098) (lf 954870336271843392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 990890333708189708) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668572) (lf 990866690986868744) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889525313) (lf 122056126218266) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88521357615247) (lf 12886310976) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194036617376) (lf 16577151002) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835915945) (lf 8117360102938608271372) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195163) (lf 8560181059691454447664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793297612932) (lf 3211615) (lf 1071978771869581404) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 8265006123018195828766) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 14765416540) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 9445624756539425865742) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309074) (lf 13087752250) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 129754385539180) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 8707502788712033533960) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658067565) (lf 120956211920916) (lf 8658067565) (lf 8658067565))) (node (node (lf 51129505521691) (lf 136352529055856) (lf 51129505521691) (lf 51129505521691)) (node (lf 3959857181) (lf 806229005224329230) (lf 3959857181) (lf 3959857181)) (node (lf 1876069) (lf 8707863076682223829000) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 1071986464021905434) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843104910) (lf 105565599039546) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468229558850871302) (lf 1044923081459916832) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1007723) (lf 1044912086343876620) (lf 1007723) (lf 1007723)) (node (lf 3375401) (lf 8560280138883256778800) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204363) (lf 3195197) (lf 8560280150977884684358) (lf 1204363)) (node (lf 123708011454623) (lf 14227996756) (lf 123708011454623) (lf 123708011454623)) (node (lf 181426532859982) (lf 1112511165563125808) (lf 181426532859982) (lf 181426532859982)) (node (lf 130307497500845) (lf 1071986463082381324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1216014782356905990) (lf 3408241) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288719399) (lf 1135017068535447592) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 1044956066809086003) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 1071978766635089934) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 12013600776) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8559982879317617229832) (lf 140202833862815) (lf 140202833862815)) (node (lf 14093889002893308837950) (lf 720660608143589402) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 86322065875085) (lf 11544002588) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 891811142442729492) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 7305577262904345001996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227913) (lf 1062937480238071840) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 17180917840) (lf 1543626759)) (node (lf 160535408967720) (lf 8264898033328603856920) (lf 160535408967720) (lf 160535408967720)) (node (lf 15906611405) (lf 13288529990) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712696787118) (lf 84671925010446) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176731410598) (lf 123156845953120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255135771) (lf 130857453813811) (lf 8255135771) (lf 8255135771)) (node (lf 13872496543863466164280) (lf 87970862596116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 878304193998700596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543129) (lf 806229005090111500) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 8117360100739585015816) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841393) (lf 8191246166121964421146) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022421519) (lf 11544100904) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362477601) (lf 135805659152404) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243881) (lf 6493974566855176880140) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391763) (lf 1071978767843049504) (lf 3391763) (lf 3391763)))) (node (node (node (lf 145138219294726) (lf 3408215) (lf 127558247841886) (lf 145138219294726)) (node (lf 7046832169) (lf 837755300114546716) (lf 7046832169) (lf 7046832169)) (node (lf 1071978770998018190) (lf 655411) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1007715) (lf 792711605111881742) (lf 1007715) (lf 1007715))) (node (node (lf 10182981046451145187346) (lf 13087506460) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106114751766697) (lf 1117018065336205412) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725718556701) (lf 1071933686255026184) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 8191246162823429537812) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421711769747) (lf 125357748936804) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254906427) (lf 1044933529236733964) (lf 8254906427) (lf 8254906427)) (node (lf 140752589652128) (lf 120955406614536) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926084087873) (lf 140747824168986) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606352326807) (lf 15436447846) (lf 122606352326807) (lf 122606352326807)) (node (lf 9445602264933327044768) (lf 1044919782925033498) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474212521) (lf 1071953477733056524) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326235) (lf 990888681219424304) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1171595) (lf 3440993) (lf 9445777921807710224476) (lf 1171595)) (node (lf 8560118009301034123400) (lf 1008900885806055464) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8043744303020015894674) (lf 14899634270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 1044913185855504398) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1638595) (lf 1237015) (lf 1237015)) (node (lf 434197) (lf 666607515064238088) (lf 434197) (lf 434197)) (node (lf 9298154428528259072156) (lf 5903624711100845686792) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419804) (lf 15973122068) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378253) (lf 1144050654123114616) (lf 1946378253) (lf 1946378253)) (node (lf 8389140533) (lf 891811142040076302) (lf 8389140533) (lf 8389140533)) (node (lf 860261) (lf 9445777875628221857800) (lf 860261) (lf 860261)) (node (lf 1157564759124213952) (lf 792721500716531744) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 18144022470681) (lf 12483166266) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023060679) (lf 1062937480976498720) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943843) (lf 122055186694156) (lf 16040943843) (lf 16040943843)) (node (lf 3195179) (lf 8707863098672456384560) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 8707863110767084290118) (lf 1597587)) (node (lf 123708011454617) (lf 15033303136) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925325) (lf 1062946276330856496) (lf 1925325) (lf 1925325)) (node (lf 1067481769849749676) (lf 7305577264003856629774) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113811198828687) (lf 3359091) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994319) (lf 837768498280611892) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108007568553951430) (lf 1062970466325332060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 1071986463216599054) (lf 991351) (lf 991351))) (node (node (lf 18143619751945) (lf 107213927809064) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466519) (lf 999873890375589896) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 7305631303900850290696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 8707583863400931000346) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 121506840682645) (lf 13423050780) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 135799618797588) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 122056528871456) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 1153042459476590672) (lf 10134560903)) (node (lf 6912598055) (lf 8264898035527627112476) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 999907980940656710) (lf 5436465223) (lf 5436465223)) (node (lf 62129722695729) (lf 8707556835206096961550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 900825491073138746) (lf 1450033) (lf 1450033)) (node (lf 14832853147) (lf 1153057309863182440) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 1071944682176774164) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635278472) (lf 1135014320561684532) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 806241099718197260) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 1071953477464621064) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 9445624763136495632410) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52228882915351) (lf 13423149096) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788228421268019740704) (lf 891797393312735258) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 8191075021639542636556) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277077) (lf 9445777888822361391136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 129757942218856) (lf 110512261111943)) (node (lf 57727649128457) (lf 1135017067730141212) (lf 57727649128457) (lf 57727649128457)) (node (lf 184725470322766) (lf 120952453726259) (lf 184725470322766) (lf 184725470322766)) (node (lf 2056437) (lf 8560081961807954444302) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995961000) (lf 1135043453861691504) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492374438441811996) (lf 5903597689503081414664) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 9445624759837960749076) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043492070650799079562) (lf 123158389456992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8254873627) (lf 130853897338892) (lf 8254873627) (lf 8254873627)) (node (lf 7181492323) (lf 15973023752) (lf 7181492323) (lf 7181492323)) (node (lf 141304359002337) (lf 1071977667928752154) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 87421577519247) (lf 123156980039726) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 135805659201562) (lf 1859779) (lf 1859779)) (node (lf 9150634525732254580904) (lf 8191246158425383026700) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211553) (lf 130853695520816) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2195469) (lf 3408231) (lf 8707908159957497610334) (lf 2195469)) (node (lf 19999309870) (lf 810740299420041256) (lf 19999309870) (lf 19999309870)) (node (lf 6241820693) (lf 15838576691) (lf 6241820693) (lf 6241820693)) (node (lf 8121131109) (lf 120955809267726) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563219) (lf 14362894422) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296319124) (lf 806229004821676040) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 8117233999950018412552) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719085) (lf 1071977667526098964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214830101) (lf 11543969816) (lf 2214830101) (lf 2214830101)) (node (lf 1423205656265441332) (lf 9529876494) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 134706081112293) (lf 5903597691702104670220) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195139) (lf 8560081971703559094304) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777241) (lf 123158187999296) (lf 53328528777241) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 891809491229130800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712165) (lf 140746884644876) (lf 62129722712165) (lf 62129722712165)) (node (lf 3326251) (lf 1071986465498300464) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1138821) (lf 3309873) (lf 120959567364166) (lf 1138821)) (node (lf 10625756967207516225560) (lf 139650862661696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490503816) (lf 16577331248) (lf 13490503816) (lf 13490503816)) (node (lf 1639378441600868458) (lf 9445723834631716569100) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 918820095354028164) (lf 3309929) (lf 1071986469256396904) (lf 918820095354028164)) (node (lf 11812577420) (lf 8265006128515753967656) (lf 11812577420) (lf 11812577420)) (node (lf 134155184283858) (lf 1949875) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564565) (lf 140747018862606) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 15436177510) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 891787497708085256) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 9445399573259522048008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153060609606975708) (lf 8707908119275567382548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946329101) (lf 123155503644696) (lf 1946329101) (lf 1946329101)) (node (lf 4362592303) (lf 1044933529370951694) (lf 4362592303) (lf 4362592303)) (node (lf 134156258181349) (lf 8190993956846249820172) (lf 134156258181349) (lf 134156258181349)) (node (lf 3318163) (lf 108862389141536) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 9445795924111591833670) (lf 10000375941)) (node (lf 1008911880453062808) (lf 15435956326) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1695883) (lf 130853695840304) (lf 1695883) (lf 1695883)) (node (lf 131407411994799) (lf 8559955861018387841038) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574514024582) (lf 3539315) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 864793394579767354) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794139) (lf 1062971569863491678) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 8117261028144852451348) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929301) (lf 1144021519011135528) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023591) (lf 130851010928648) (lf 2023591) (lf 2023591)) (node (lf 9371950412022486253726) (lf 8560009900915381501960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106334) (lf 8191147086930162090010) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990879889489084556) (lf 138548935098396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325167) (lf 990890334245060628) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 693631313797922828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 8191345248612301635616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 130857722282064) (lf 13355835527)) (node (lf 11745419399) (lf 1008900885000749084) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1112518863621029958) (lf 6375989263) (lf 6375989263)) (node (lf 70926084153393) (lf 8117288046444081840142) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369129474381430824) (lf 1008911877164236864) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846119067) (lf 140753461731456) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8191147083631627206676) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 102263910432826) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526441) (lf 98415686582284) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212065) (lf 8707754990291166740488) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590897) (lf 1062934181703188506) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 86441664369572614550798358) (lf 11678351406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695665) (lf 10335182874) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659657) (lf 7305703363693911605260) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490073) (lf 108863462883376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756688309476966532) (lf 3293533) (lf 17181819008) (lf 756688309476966532)) (node (lf 101716705222793) (lf 7084387480700872769566) (lf 101716705222793) (lf 101716705222793)) (node (lf 5704933395) (lf 15972565043) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 8117459183229922230286) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 12080734260) (lf 117110136348821) (lf 117110136348821)) (node (lf 417811) (lf 135802974158899) (lf 417811) (lf 417811)) (node (lf 139103322218653) (lf 8117206978352254140424) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 1062930883168305172) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18143888236565) (lf 1135032463510175844) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559541) (lf 806225706689396750) (lf 4362559541) (lf 4362559541)) (node (lf 15504007331) (lf 1071977666720792584) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 9445732849527552720922) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 7010483411371519295630) (lf 12080513076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 10738393120) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 9395896332) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 15973351472) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 15973531718) (lf 1138823)) (node (lf 123705863954589) (lf 15302459492) (lf 123705863954589) (lf 123705863954589)) (node (lf 745551) (lf 999895880608145456) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 8707908114877520871436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 15839109260) (lf 1026930677478359080) (lf 15839109260) (lf 15839109260)) (node (lf 134155184283796) (lf 17180917879) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712114357) (lf 9445723835731228196878) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 16644137080) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 98415418146824) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 84671522357256) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 9445795896623801139220) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397525) (lf 136349643374616) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341791) (lf 806229005626982420) (lf 4228341791) (lf 4228341791)) (node (lf 108203214755541699262988326) (lf 9445372553860781031436) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3383707) (lf 990879885126402080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 15570108496) (lf 1543577607)) (node (lf 19596214312) (lf 17046683760) (lf 19596214312) (lf 19596214312)) (node (lf 1794187) (lf 108863664291910) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983758) (lf 6493947546356924235790) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 13423181936) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1062977062656868403) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515496) (lf 9445426601454356086804) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349909) (lf 13423370412) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 1153057303420731400) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 7305703361494888349704) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 891797393983979546) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454287) (lf 105563719991326) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592305) (lf 1062947928283119636) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 8559982881516640485388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260687) (lf 9445723845626832846880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 22541666164743) (lf 3391829) (lf 129757136912476) (lf 22541666164743)) (node (lf 2751782921) (lf 810733702350274588) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 1153030364848504883) (lf 16040845519) (lf 16040845519)) (node (lf 13577380161132188991536) (lf 1071944681774120974) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 46731190542357) (lf 10201686040) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 116561655234644) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057749) (lf 76974940848136) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255266875) (lf 891794095449096212) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404369013426501156891) (lf 107215269527616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 1112510063635562508) (lf 16711622825) (lf 16711622825)) (node (lf 123709958095008) (lf 999873890375827464) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926621089889) (lf 127553684439066) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014166282395) (lf 1638572) (lf 105014166282395) (lf 105014166282395)) (node (lf 1153027620231119024) (lf 990876586591281178) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608430249) (lf 8191147079233580695564) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244315) (lf 8707755012281399296048) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900812294652502150) (lf 3277151) (lf 9445732885811436437596) (lf 900812294652502150)) (node (lf 828759099802173576) (lf 810742502201393192) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 14764925020) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 9530114062) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 12886040640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 806221308240166920) (lf 1466515) (lf 1466515)) (node (lf 8265136760400524181660) (lf 1071934785766670344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658067549) (lf 122055723565076) (lf 8658067549) (lf 8658067549))) (node (node (lf 15944730714125) (lf 138551552344176) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389091381) (lf 1112473779885522958) (lf 8389091381) (lf 8389091381)) (node (lf 827491) (lf 9445732839631948070920) (lf 827491) (lf 827491)) (node (lf 1157564759124410592) (lf 9445795899922336022554) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8191210140627843072142) (lf 13423296570) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468229559387742214) (lf 1044923082466983968) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040960235) (lf 130851279601676) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 8707854091473201627184) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3277117) (lf 8707854103567829532742) (lf 1335435)) (node (lf 106113677893785) (lf 138552693194836) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695949) (lf 1044931877552939056) (lf 1695949) (lf 1695949)) (node (lf 139104127393965) (lf 1153052355886841868) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1216014783430647814) (lf 3441009) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4228259887) (lf 1144024267790204968) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 1044956071842349148) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 8707908115977032499214) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 17046790270) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 16577003528) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 8707556831907562078216) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902398014) (lf 87971265249306) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 121506572230805) (lf 98966515908636) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575611) (lf 891794098066341908) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 666609716033650700) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260681) (lf 130852621778976) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 999920069864292432) (lf 2617368583)) (node (lf 1368103) (lf 774711505353768988) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 990900775847247923) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712428351662) (lf 8117261024846317568014) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082833550) (lf 1135030262943416416) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967087323) (lf 130857454428264) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 8117288049742616723476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720660063086346376) (lf 878307492533633076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120705081) (lf 720652909616037900) (lf 8120705081) (lf 8120705081)) (node (lf 70925010313297) (lf 8191147077034557440008) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841377) (lf 8560181047596826542106) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 34636831121423) (lf 98967321215016) (lf 34636831121423) (lf 34636831121423)) (node (lf 8657575985) (lf 792718200235491354) (lf 8657575985) (lf 8657575985)) (node (lf 66527500754985) (lf 720652911562194956) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490067) (lf 9445732852826087604256) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1188972293469052934) (lf 3424599) (lf 129757271130206) (lf 1188972293469052934)) (node (lf 3825541129) (lf 8265006121918684200988) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192783) (lf 1466448) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 96766553096206) (lf 811091) (lf 811091))) (node (node (lf 10182981059645553156114) (lf 10604339230) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 864788446912544936) (lf 136352864600176) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839366271999406669852) (lf 9445363544462503018504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 8560181044298291658772) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008792731) (lf 13423370352) (lf 102815008792731) (lf 102815008792731)) (node (lf 483355) (lf 1062947927746248716) (lf 483355) (lf 483355)) (node (lf 1859683) (lf 122054918258696) (lf 1859683) (lf 1859683)) (node (lf 116061638510494949099438144) (lf 8191345245313766752282) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 105014166282383) (lf 1409136) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027619828400288) (lf 1044933530176258074) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136904835670185) (lf 891789697402585100) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440927) (lf 999895880608383024) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1269899) (lf 3490145) (lf 1071986468451090524) (lf 1269899)) (node (lf 1044936280432255112) (lf 1135001675372658728) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1744981) (lf 16577708126) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1062927584633421838) (lf 1728691) (lf 1728691))) (node (node (lf 1677910035) (lf 14228217940) (lf 1677910035) (lf 1677910035)) (node (lf 958517) (lf 806225706286743560) (lf 958517) (lf 958517)) (node (lf 9298167940976408625308) (lf 6493920521460625080328) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768237) (lf 140747421515796) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237069837) (lf 1144052856904466556) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389140509) (lf 1112497969141694478) (lf 8389140509) (lf 8389140509)) (node (lf 893029) (lf 1071986462813945864) (lf 893029) (lf 893029)) (node (lf 1157564758855778496) (lf 96767761055776) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 35736342749209) (lf 136351925076026) (lf 35736342749209) (lf 35736342749209)) (node (lf 127007083520135) (lf 130852622098464) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846282987) (lf 127552744914956) (lf 16846282987) (lf 16846282987)) (node (lf 3244331) (lf 1071978768916791344) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1071978770393186374) (lf 1597603)) (node (lf 864779649745649816) (lf 136354475212896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1679499) (lf 1062947930162167856) (lf 1679499) (lf 1679499)) (node (lf 1135037413930401964) (lf 666610815545278478) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206178758790) (lf 3391859) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154436111) (lf 864790096044884020) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553951382) (lf 1112518865097424988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 6493947549655459119124) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188937) (lf 1026927928699289640) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564839) (lf 999897532694511624) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 720650712538939400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887615) (lf 7305703371390492999706) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325103) (lf 9932529684) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1071938084570038284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195149) (lf 127554087092256) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 1044957166320730192) (lf 11208302727)) (node (lf 11745435815) (lf 756690506821730332) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 999907976914124870) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186193) (lf 9445426598155821203470) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 864793390553235514) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 130857722282035) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 7305703368091958116372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635262088) (lf 1144021519816441908) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526453) (lf 891789696731340812) (lf 12953526453) (lf 12953526453)) (node (lf 12987084341976450695248) (lf 108860778528776) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023808577) (lf 10335420442) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 34636696870927) (lf 123156577386536) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691323553) (lf 891811142845382682) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642281) (lf 8560009903114404757516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 1071986464424558624) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001325701) (lf 3178845) (lf 15973810280) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 1026906484464451612) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1513271053890756686) (lf 122052099571763) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007267) (lf 8707655914397899292686) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657349) (lf 1409163) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995944616) (lf 1144050653250650224) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218715) (lf 6493893499862860808200) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 9932767252) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539944263818) (lf 1135030264486920288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 130851279921164) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 140746616209416) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 9445723842328297963546) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 105014032031887) (lf 11677859886) (lf 105014032031887) (lf 105014032031887)) (node (lf 21744091220) (lf 87966299349024) (lf 21744091220) (lf 21744091220)) (node (lf 1117020816129196200) (lf 8560181039900245147660) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277089) (lf 120958090969136) (lf 3277089) (lf 3277089)))) (node (node (node (lf 17985404941) (lf 3424615) (lf 1071984269562019934) (lf 17985404941)) (node (lf 163834346553390) (lf 7084387486198430908456) (lf 163834346553390) (lf 163834346553390)) (node (lf 7852433429) (lf 15839158380) (lf 7852433429) (lf 7852433429)) (node (lf 8121131093) (lf 122055320911886) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 15033524320) (lf 5838659603) (lf 5838659603)) (node (lf 1098979476296319124) (lf 1112473779482869768) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701855) (lf 8191020976244990836744) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719069) (lf 9445723839029763080212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129505521685) (lf 95667712540696) (lf 51129505521685) (lf 51129505521685)) (node (lf 1423205656265441308) (lf 12013649934) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 1099008067021611234) (lf 6493893502061884063756) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227907) (lf 8707655924293503942688) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486430125394151096454) (lf 1112497971423395888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478821) (lf 8191345237617185357836) (lf 68726792478821) (lf 68726792478821)) (node (lf 3440943) (lf 13288210502) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p36247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4462902c35706fd205e44988168f4f20743d3520382ea01fa900c53d08c1128638e84b7086e06842a284ef094214723efc8930fbd47fe45d88608943120c25051fd8d5612828fdc07523ce001405051f986ae09fa8fbc4b70a4547d625b871d0a8a148a8f9c6930e0947b603991eca3e301dc05c911aa3df01d48f6c03b014147ae0c0807ea3d302e4261815ca3cf10dc03a91e5833e021a8f1c25323c3118416691df900e212a8dfc411237d477635586a70a4d476e35586a70a39476618d86750b45475e20e841723ab165c31951d38aea09642e1c5c307c5474603d879d0f3e22e445d87cb0f2605340008054a39f14f482946b98d7219e28e6c169235e02b48ba47d191261f42362c53920a103f60a7815101fa1b140e451cb8e3a148a8e4c255222946fe8df807ca38f1bcc0c68607216601fa8e2c3c307920caa8e1c419083e470617782ed004146fe8598606a37b412c29c8f9ca3770d5c4e5480790e2201a8dcc71d0edd46de0ec851ea36b2134434845b081e135a8d9c015001210e404651b184da04c403651af82f601ea8d6c06b00d20d3409c51ab83a6075c19551a98476423a447c53908c11496438888e8a4314942118520a34f1094216851ea34b043c24f513b8d4e0e8c89d472b8d4e1caa17dc2eb05f5468e364869f0e6a1c4217ec2e901c20d0c17e51a180ee0d7e175835ea33f0a7c2c3519d80a61ea63d488b90f21466e6da81771ef1466618a831103e1465e2a384f29083210420a5195905221128c9c07d2323116c8c7c7a7103a21321afc3a106bd46361ce83ce8d831a94360448f8d4a123a8c5c07d0f4201543cac8a90f2946261ab88eaa29b0a1c46f48c3a29a230a445c8bb1115438635290e0a30f0ee47f4518586a243824bac39b079925c6399874712e125ae4ba873512d5460e0c18f24a3030c5418881e6918b2314461517f896207040a6517d84360f4a8bdc0ad029945e63d58829917620a28bbc88d07c545d60a69173a1721e728b6d16d00f5123e2eb848ea2e3044c8b7c46b094145b61f0916b8f4e20744185169906e22a43d6516791ae07dc4675165874a0aca8b1c077218d4586477890f0e7e245a8afc2410b49456e1cc915aa2bb15ec33c51378d4a0d3c89b515b847e0b4c15946bf8d4a174c35f5159874e18ca429c69d0cfe42ac35a914d10a51b1618686c50fad455e0c58daaa1430e8c85051558d4e1b443935153917e213a8a8c07700e6086c0d1514f85d20cfc34a82fc90130c3435a8809229b2314455514b86260aca8a4c07700ea14540f450a180ee0bac8504821904222be45888aea28b1a443834125824a1e2c45a430185d20c0244dc07705d645123f7c7ef113622ca8a3c2e9067e0bf20f6c3a903cd07a60f4832103d944ce45d87dc90470ea4899478d8f1a208a8a2c39706bd44ce03b8075022644ca8a1c8591103226c44051418d4a1a2c89e83130d7d44fe45f87c2913b1f04090478f8f1e227432c513d8abe169289dc6dd0e5544e63c78809061921ee462887aa19b048418690cd0f81435623190d5215544de34486be9133226c44c51358ce20caa3e3c2a706551e2e3c587c6a267146c0f8513185d61a9c36e8678a25f0ba417d42ff85d20bfa896c87b118a1f02895c8c510a50ae63688728856f0adc18f82b8a253067411347bd91261ef2893c46b0915446e25e815c8e1b0bac1b0866506550be617482f88e131c3432e8708a18f0bac36b836495bf1a94345911e903f0bac1af4587870e0ef418690cd103d1606352911a87af1aa412285670b4504fe2c0865f0b0d04de09f8315026d0f4e1eb831107a52b76254818d082a0204863883895972b2c56e873915bd44963b2839d0e55448e0cd912180e6009c0434887878e0f0419545c3905e170c3c3c787110d2236446882b915220aa3ffc437004e068404342a385460c343ff86c5916220321ffc3d907fd123e1a786c489131224330848e8b4f1974337848684ef09042d3427384e60c4c13b511f869e1b0a88ec3510d89446e1a886c2a23301d405151178d161af288ac07d0592444e3cf88bb1005444603a80a1014601ac0348113074a0d34852510f8c7a42b2886c8b90fe5442e2b883e2a21301fc26c91078f4644164498864a20706bc880c039088a025287fc57707c543f612c80548ff71e1c3fd50fb8bde10ca87cc12d01d143de1f187818f0220aa87ac3e3046643ce41787e990e21fa2878c4bf0cf143be2f7861ca1db42d413e50eb91761fd2874c097216b42d43fa50e7898610ca872c25321c700cc02a50e18d121b0286fc25521bb15d411850db84d601aa86cc34d04e1435e24a90d58cb22154869c8bf113d1f9e11887e70f031e043d0807c906722e441950d18fca22ec3c950cf8bd21812866c8c51011432e08e8202a1931fcc863c8b90f3943162b89060a18700e404b50a987521b4485450c1812e42fe208827ca17b22e43d450bb82560caa85cc8b90f9542de3e690b591761eaa859c88f10e21e92858c7a1215f22a43f350ad8ae6181243bc87910ed42ae2318494a1531a9c28a875d0e55037e06c80df0041429e2278636a14b1aa4120832aa1470e8c850c6dd06c5427e22980a6a13b0e240fd83bca1371a9c3159099849216a284bc2410b454256085849ea12709a4131832aa1230124200508f8ab21632357c69d0d5d) (ReplayFast.packedGroup 6 0x4af62c4849107e14aee22680470526029a95cc4af029d4ade1e582dca56b062404051b1831e46c2959c4c311614ac623e83e4a55f12bc91e52ad8172057294dc3bf2535498e0969262a5570ab488c51d588964752954c4b122e94a9e0168094a4c3049c097832aa4b7112c1fe5221855a47d622980a4a3b300b404b51cb889a011c05351b1817203aa8d4c599049509fe2f4829904fd44fe36e83a306c144460e0917f2157000404a508f8b2e0ffa802c26104ce0caa4b8c44d008e0282250c44f094125ae01d9110919b199493048bf887a117245ec45324b522ee01291b09173113c91148b1889e472a392c44f0e4922a64b8896a914f1a848d448a58d42423a2c7c6a10b1d164635085908b171a842c5458d8d42163224ac6a30929228e35190aa8d671a7435946b18d3a1ac235ac69d0d691c4e34f87128e2b1a7c38a47178d3e1c5a388c69f0e212286175922090f3401441dc43d227d209622791f48fe320943f847c9904a1f2240ec8b110751ede45887b68f1320743c4481b903a206a3fec81d0ff91fae40e87ea8fab20743ea47bf903a1efa3d9c81d0f65203e45d880e8efb22ec3be47e591761f9205ac8790169216e43c885a90a321e4428489f917e227a3c1c8bf0f0521c645f88bc90d721c4466481990e220623bfc8a90efd20de4548836901722e4405477b91721dea41fc8b910d519664538658907b229432c483b9142196241cc8a30cb1105641e8414901f20ec20a480d907e1052405c83908290c36407830c8f6f203418647b590160c3205ac7b701691e0e3da80b480071e0c001477d8efa000a3c4c78900051e163c280028eff1dfc001477b8ef6000a8d2c07700ea07a28d1c191010e106c0ae50c3888a430a8c2c6a52309457e1ca91a2a2831aa48af513d88e2469215cc6a705711afe1a786be8b8b17148a051258d5244f288fc6a72249446e03b911aa23b1a9488e51178d4a445a84fc6a5223d09de354827682bf01dc0af415b80ee056a0b0c07702c1058e03b816288030f6420043fb87b20fea04fc075013d426603a909e814f01d4053509187b24242393c6a70e4d0d9617583648e5f1a9c39747298d4e1ca20aec07702b911d61ed8474811701cc045408d80e60232042c07301091b0e35286c28d7b1a9435e472d8d4e1cb2061c2ef0185169635485a4a12f1aa484c45a98d5216a22d0c6a90b41425635490968b471aa42d143fd87b20ff22b5c3dd0ad508ae176822a814301d4050408980e60222043c073010d2b7e3559094893b1aac24e44a58d56129224fc6ab093d128e35584a28147114c051466b8cd64762449c5d315bd1ffe03987fe90df224c437517582de02b48ba8080a54b20a43c952a3889610ca940c4bb25014a8620b842309dd4a7e152832aa36f114425b8547236d4a7622982ad0c654a3e096928ea5370f1494852998aee43da94bc7930f56014c04a8119035a0882948c03d25214a561df82ab05b94a4e2c485daa52300fc195528fa51603aa8f2c073086e4792946c44f096e151c28f528b8022019a944c3e3111a181290ec073086e067c90e479b903a1e6a943c45d108a4a163cf807a80e309ac037c06f000a01c2869c30d0cb2434c40551f9881e47e2051c075008a0abc051528383ba0caa940c4b90cf140168028443208149fe918862ea4fb069c4ca527b84da0caa923d27b0302491a93dcdb702ea3c5293cc2f501ad2046186882510211f3645d87cca4ef49dc0bc81851e2949de7c7816b1e8144ce1a383cc90c344cc43052758bc2177c2af85a8a4e71adc3bc5271880e176a937c7930f3f22ec3cf526d87b610ca8f4c07723d1428e17590a290cb2194449882ca4d711f47105269a4d237fc0bc8daca4d305d40c68f56a4cf1b6c39552658076498e0128066a4b71c7c1588634a2ef0e6c92d81ee9e330d248bb813486c70bac1d083629b570f3418a81ea9b47368c0c0816b030a36aa6d1cf19031a05e46d14f199b7605d478c514b8732452c1e652618cda17dc2d28638a4bf06640f3525d940e27f439e8a02a4b70c541e652598cf248c41ee8432a4af0bc40775255876a0b2a929c6bb0eed21fe458887e8e171dd438586890eed49462a4871d0ee9493e35d8770a49b0974871489f913e1962925c027032a02e4078524986ae34323ecc8790fb1491e0b58da6a48b0a4c0d680a4a48711dc1f0520582d648128d6c1072359483e8ff884491131dd490786348fe7222445c87f304f91ee645d87b8a2ef0c841e650ada15a15c48bb524187521caa8b8c6ab22e148fe06b87bb91521eea91ec0ad02a148ee45788748f971f2c45c882690af22c442b5239847e0ad21b0c2eb06c1482e21b8073241548de3e588b90fb5465e25b9196a46b082442687e1903a1f82919d231086545be355916ea46317dc2fa8678814b01d4052522f876a08128fcd1f906ae1fe43e8814ea45b471419586bb0ef14016802913f887e407a427d13f109d48ae05680d2a4530674277520b833e482a913c11901d5472e2a491ca8e4b1c9429152258532271a911c71d0c69488636b8360a43f0f7433c521d8046021a3fac80311761fd413e521b9006205645d8814a4330d241e652178a5a13628fcc41123f148568868888a427103c8bd5211825a01a2907c293075a0b2a906c28d13ad482e144808aa4130a4c13e52078076)) (q (ReplayFast.packedGroup 6 0x1e42a3bc18f03a24ab2a3ac6a50bb14dd6311861d0da64dd2a39c45103b20282a38c7010a9613cca37c42d0c3117e633985f8a8db0f2c16f546b8a7251a60d794678882519422d47b38f662132a32c843217a4a9a972c0ad25c9224629c845a8fd718ec2f485730c0a08c43f58890a8c718eca2f546190861162a2fd39b117e51763cd884ca8b71df4a2cc7830f69510ea2183eca4af02a492b40f382ca03caa2bc2590fcd51560199344a8a71c0427654518f4a1e743f4883307da16d42d68230a89b10f4a25933b2899513e41b8846a6bf17bc156845301464d7c30e544d80661e4c41a83ed0b6a438a859c605216601f2a25c8bf2893463c03e5447895e203aa22c1d92441510e2d890e2a8830b2404c943fa17a2002a1ec54509e548ce1ec9232a877166c1955439a17a4402a1bc4c303dd09fe222827ea86b20a41f054338bde18d2a18c7b3108150be22292a7285b45e41f151e983c247a2a15c699225d50a605b832aa84f4f6c167810724c9506ea0d83e2a78b0a4c9e254258c7a42b2a11c6e50c41508608c80eea83f4344118541d8bd24b32a0dd0f304610e361c682a2a833093416c54178ada43baa0ad29f2827078c0505411802203baa07c55f0cf150362bb83e4a81717a4405522787c2489c02944ab895a12ac1f5805301f6502a913c477244d502e1f083e307d60fb423d855921ad50262f4880ea80f17bca02c71d0c5d500e8f683a5240d500622881e523d948ce2259232a7ff17a413e539d82c24e740ae496b889a01041ff896b07f94ff621b8199010d4fee23e932910ca4c0a9fcc3310d614fde97c90f321bd4f269e4911aa7eb20b441887bd0f3603569f880d4a7d700cc9f553f389e613bc34986d30cf14fc60008052a78302b49e053ef875a0b729f6c02d27d74e5c9f4d2a526514f9e1d08160a7cb11440f091eca7c70a1404453e1a6064e9c3d98868a42700b49cb87930f221f3485e9212a35b46b403452e5807206bc3be92e4a7bf09142b3822aa7b700ec94f900527b54f7619593db8262499293dc26524f54b3e25793c10a5e42e496753d98552027a94fc0a1253e44629ebc2af05620caa9eac48326ed4f4e0f181e506554f4624883e8a53f0e9494f53cf88e247f2981c52f26054f360cb93cb817205829e4c1df278f10cc0b086df06c1126624c8474a78b06b405353c3892e11d29e0c1b3277f12c40a6534582f64d149cb53bd88a602829ddc043008a0caa941c1df250512ce25984b509024ee6428883c90ab118c24a848122a621529dbd13f0a4d2176408885d092a228c25584d6a76b48dc10153b382624a423f6d1390fda097a9d8c11f102221729c9c3d927254ebe3ef87aea75b04a419553ab80960caa9d3c447274d484e0d7921301294ea605680d4a74f06e404a53a580ee10d42f7844f21ce0f749a553a3807211140d78169264b4c9404a53a1886a1c0c24284f4a73f17bc873c07721cd4e761d088a0a6af4d5c33c539b84b2438a9ccc02d00a54de69bc807aa72f0474029508f8896423a860c29921814e56011808686bb1fec3c2435b86b60d7486940c9845e03243bf53938bde4a8a9c8c439271f0a14045538da2d64ac29c5c7bb0f9d4e2638090e0a6b31a3c9ac5387a67a430a9c2c447038202629c1c0e90d3603aa1b1c6d706c54e060ec845123dd4dfe22980a3235647ba9bec54b09e54aae22992aaa6f715d487b5379a2d60f8a9bbc5f326eb17c433c537381d203ac34d912ea6e31a64180536f815a05bc8bf536d8e02187a9b5c3ed05264da62c48632a6cf03cc1175365a50219e42f98432a6c715b41f153618b4619cc24f535fa24a18ca9aec24d00a94d6e2f791d4a673111c99c5359868a1b029abc0bb08e945a61f69169218503ce17880ed81e60024076535584a6462a9a9c25925f24d469528054a69f131433c534da4420ab405181d703a646ac84983c505b94d2e21a861924db1c0c37d928124da19e29a4c1cd25854d1e1cf88a0a68b49bc03d5343a1ca4d06937807ca67f062423e916ca67b1eac99dc79f00f94ce60e08094a66f42f498e533588a647b2999c3e1130a03444f25331a00a019a997c6fd0cf14cb621a932b8e021862994c47d07c14c9e98e9325a50a1eaa991c77b257d4c8637286188dbb1de43bb86d10e5d0e8e1d186dd0e5d45762be915ca63f157c2d1531d8532430a98dd0bf23b14c663ad8706a62f105c212861c861b22041865315a19209f2989d1ab0142029402182a906554c46050804306554c3e37284daa61b1ef406b530b8ada1872984c033260f1e2441883e0a60b12bc0a853038952135a85dc13321754c0624d8116a5ff1e9c03d52fd8efe1f3c0a552fb8122052a97cc57507c54bde4198790a5c34b84977446d88da030a97ac8b10e3a4b22979c7fb04f94bc638e851ca5df02b40b9814ca5db0cac975c10d02220082974d0bd01294b9e3e887af01294b963d58094a5c7073c0b08361114219bc32e848b09e94b863e592b0a1cf113c87352df8082008296ec42d11614b6e2f492d9853209f296bc5e90f122102874d2a507c509fe14c90e904fd4b5622991faa5a7105c04352d18aee4a22966d2cd04f94b3e42f84d6a59b1ff442052cb8e3a165c14990a6a59310b431752c787960892962c5bb00a94b0e0c792aca58309ac16e52bf8f3a01fa31cc6390a42) (q (ReplayFast.packedGroup 6 0x575e48088ff004157563ad90e0a9d707340c891a3010e004420b80a0a35b0e94034806b29d646b4098823f0655574e166911300fd57461a6832aa23b123c88e8066ab9f073499a54a5a94a22faae6c2c906660b2aae5c1990119572605880f9029955660179558ab8f011c0105121832a4482ae2d58b2a5b42f4a964aa7888e2a9aae1c67924620f74a5355c18a72117aadfc11d246944362578357221956f60bf90caab771be433c559d8066567445f55b988a207648fd55b786860be2adac11d2ad956ce1158020ab63010403555af86ae0a02ad6c0ad0f721f3440a80d3029607dc1bd55ab82320822ad4d20f09b1569e15694baab4b00d40da8094ab4702e496184c522364e0c24380eaab4301041ff559f888200b422e959da8ba0152acdc03b04ce09848d5809eab331fec140559786ae05e40a85595886e06649ca5593817a072c0ae559186820be2ac7c185245d56360bb814cab170a6404b5589841e25c2ac3c52b2b0b10fc22f41fd887a07f2a48c41b29210e3e172838f1021560e0dc92e8ab03114c023859d07fd510e4228843108e20a4419879528860f8aabfc64908c1539622294e4a84b17a4a12557d8bde10d4a5392670865545ea8b910aa6d700e485e883326d6025a406c5e906ae2034abdc7fb0bfd55e61da82ccaaef12bc0b6814ca21b42e4886814f248a09eaa72c833217a00e4a72809509225402a4ad495114955d60169352aae700cc1f655718226127a97fd2ff10d155be2618497018211d2ab6c25300b155ae0ec8970a8a712dc2a29452a20f441c03f438d871a0a02a5bc32f296d55a608088a286630cc435953ab80924eaaa47c199291d559e0f08162aacb19142305563896e112428e50cd805a11043ce87a1217a1e5404b809500aa014c07c839304720ce4866556182ea4442aafc02d08825576a3e8052aab700cc0295559806244e2aabc463090155563ef95539092116aaa8c39b03d60c541e85191a32201eaaa7c64b08c14a8e1ec92a2901316f41288808aa9b00b4220919da33a4a9aaa5c16900f55526023844d07f9551e1a483d0aa8b08b41c15543a21a09eaaa0c53308b55046012941100cd54fe22294e492f325e44cb80d1133d54f6220845a954f07049534a9f830e01ea071c5750aee3a5a06dc0e301b60082522caa7153e29041b38a44953f2a9c1b4836d153d4ba601692e900a929a60e0835714d154ee056952102a154e62cb86330566011c24f8400954f290c54e8373154d54de17a8b92a4e71bfc93950e9a1d2014aa8fc0e52a3d04160848105004154d61f19533a32a116aa98c441012d54be220802d233a025aa96c84308b9444685c90bd088e4442a95c7d1109143ce85787ce846b0f8c8798234aa5309541298d00aa4f15ec9405525885a108c2c98632aa47167420055218fa21e8c040551f8d360bfaa8ec10d0041024e01680928b0f0afc11c8586aa37110404c409b8072111404d4ac186f20db4560551988821172a8bd19508b9533ea67845caa2b10b420d8618a7f31a049fc5513915e225aa88c78107c1543e2208e52aa1b10b4211950b8d521a9c3175279815a49e2a84c02d00a9541e02483feaa0b45e48614ad7a17a430a56ad0b722fd2b4ea828ad515a616f456b4ad58b7616fc56a550595222a4c2dc8a8eaa071e7403e5501835a147aa7fc293117153f6855814ca9f705dc257814ca9f3008c03454f783124ad4883d10709ad53d644894f3908a20a499454f1895210fc40754ef8f421e7c415884507c2116c23b852909e113de01c83ec89e313c420d84f6a9db0e9415a521382ce484aa75c111020e01a286cc06900d608fc86c54e980464f8aa73c1932235539601c83eaa5234a4403554e3a1764cc2977c4af25dd538622991eea9bf219426d481b903621a2a6ec7d510d1536e1f094d990ca135aa6bc12d004a0efc1e29373252202dc99854d588724482a69d18f08bd4b8e971815ca9a31e9403e45ff8bd20a022f3c5ff09b1179601983ea837712bc4228843108e20a440790bd0f2a0f842f285e7012a014c02a847b08f2227c0dd81bf067208e43da54cfa32a0f82a66c17700f54b4e01192d3240d4f8e21c93e2a997114c90354c98cba1b02311c67d0d5d186e30d841d0c45447e3688511223d531e261815ea98b00848e0824306551b4e36986d50865530e2d788a4a9830ac40eb80a4a97f100c020908ea97b10dc0cf84eea1671ddc3ba8689213d15ce2b990b2a977011c22691188d931b2438854b98cb619a424542fd8d2a0bf2a5bc0d1024152d688590ad105652ce208884708b952c632188bea95f110422e94ad8f66025aa55c5ef0c3d52a6368872aa42f12a490b5431838212c4a188094a94f12dc2278432a94b1ecc861549d88b6093c07d949ca14f1c7485354a3a89e22faa50c1650101527e2f186e50c3d5276295949b8a6e526632788970caf21fc42b858d0cae1252a4bd0930bb1525611e827ca9271e5491344ab806612a425553e7a7ce4ab20fec033268a1e4c41a884500a60fac22d811b0a6607f403d916d0f422154415868707c55246216861ca91f12f4277548d885a13baa45c043110d52262a292f0a90f009c0d0808ca90b130c0ca92aca90751fc8c78890a9031244978547f830601eaa3ed45d08b551ee0cf9390a8f30d4c25e8160a5e3113c97852e9a5d2) (ReplayFast.packedGroup 6 0xb9c5808b0d8ef6540a580c02d16252bd662a959300f648fc016879d0f3e2c3457a90b9108a1104af88891260a2c74580946515f53156b0c947f0f3e21148b58c54ac3345b403d923f08ee1e7485c93052c2f2f1c5cf8be32363009409691b0a60b0b9c1729304ab270b9c9915159a2b218ba95ac54709dd4ab605c8161255a0e84012812d2b264cc291fc2e705c64ad423e923ea71b4e3495a55178c76545ab0ac53708bd584e2b6961185c608cab07c2e5053209ea91fc189247e1e823c4c44105ce00b422e8789109947c60cb91f0ac1b0b94171818d0de60e02b05c2e505c606041da837aac1310f4ab953fb82fe4feab03c57526f148460129210ac0b0d443605603ab8258068c7947eabff075c93d55fd850e43baa52c649294957eeaf7952b278157e642292dba1d64b6aafbc15d08460282afad26f00b14a5e0169296abe7424c16f55f1887e14ac22d55ef887e5502af6c02d274d57ae25484d8a8af15d4a2b55e98866487e1ed921eabcb06b405053c9801200349e453c182ce4f02a11c1950172489a3dfc4d90bc6508a06ac53908fa04740bf91b50f361efc06a558d832a47a29d4c1672751523e129959c900b42bc402541985265062a3bc4a90886202aa32c4c328ed508612c959ea81b1104a328890a637209c418882b217a1e6c423809700aa0b0422e52fb886e523a868d0d1045d4736129802d218201528d2c2532b3d46869948120a33f057c0b180b9035545ae2208890a1831e4485e879321d643028b3c63b117d18de01d92aa8c6318dc2128630a29310e404649178172056a489c6290c5a10ca47fc4fd2ad1239e11e88a491c7044c0f848cf81f6048234fd0c927fd1a6e33d85bf0d611a0619f95e6884f1da41a590e08663139c2aa429f8d020cc20dfc6950e09050e1cf863481cb01cc6fd80771ea605d403b8f5300ea3a140398dfb01ca0004040879d21720d5c97d954281cb06fc6ae80e50a5201dc7a98c8b00ea3a140398dfb190e02043ce90bd2222416414f81431f4606bc04a84412065050e003800f11a6050c46b820b03aa076c9984143885e109c0d68523214223ac0a1877a853f01d47428fe7056e0a6447141bf80ee3d4c03a8e8500e637ec040879d222241643cf88450f421e5485c90bd005a03942948c89190a10bc21394e500aa014c80783390d3e23cc8198529085e109c2209519012a025c0d681bf053e147c40883f5110a241c107c5b50b21039603b8f5300ea3a140728fa3035e01cc6fd88ff11a6235c8d29149122e01fc10787a320a21f7c2738545040a244c39c9066841f01cc6fd80771ea612bc0728fa328fe441c3d184770fbe1a6a072c0e511fe234c10788d681cb005c003800f002a575c03a8e8500ee3d4c0e0905900e637ec0728007002a151c82884af11ce234c10c88cf220e11dc06880ef1de91a6e03b8f5300ea3a140398dfb01ca001c00a81af239a080ca108ef481cb01cc03a869b1b0a01dc0728da8a2c7465422f516180fa45aca0650b1a16208ca8a8c175030e3a928a3c4af2a425632389c5290a390f9623b83e48d9b1b34389482183723d321dec821077923ee2b69378806f1a3c47d4035806a00dc3db4c8d87360f425e5c79d217a1e943fd931a921f192422e490b86ae3d4a17fc34505fd23ee1a286c291ef0d14347912e91df11149b548a982ea0d5c44dc0810702205e40b87a28d3f03e4ae4840f01290396072842f06ae23ac850889b22c6468448b88ef1226459c46b869f11521ce40e08c8517c632344588c728d371a6c03b835711d6207c1b283110cba44ba459c29305b91a6e03b8bcb178e01d471a916101ca005c003800f002a233c46988b30d3623bc45489130d2a139caeb81ff1e2e067418048a9919e0cd403b836b11d642848d0881f073e245c8b388d711c61ce407c8299233d1a6e459916111a60bc41d680e711ee01fc3d287a310321f7c454838281cf1a6c073914691531b9419f83ad0996234c07288cf00ea01dc71a842f083e11dc34284ed0a52454410d80c51e2e081407c81b91e9a21542a288fb1eaa1444454868f0d8122ce03b916111a6237c1788073002e001c007801503523d2c0d380e711ee01fc3d2881911660eb410d8383099e575a459d16111a601dc03981a901ce23dc0d38f4b11de22cc48984cf0dde0dac47f8f5511d6083c2a490a1103e0d9446b8f4d122e0c843378503093e23ea459c0e5119e23bc19a916111a601dc03981a901ce23dc003800f2bce0d041a2806711b6243c14782871a1e096433f86b50bf60af4459890b11321d44327516180ee45840ba818d1e95578eaf18f1702ee3e6aaf1c16903063d2aaf0c17503023c5a8b0d161233311dca88516182ca0394217841f00ee001c00a80eb09ea1a548a79161233205a40b78eb4a3333a940bd8f16a2c3059420f842f09ea13bc00a800701d601dc03a821f0a8e152c85491990d8257840b791611ea957868b08ef681cb5784af1807300ee36a4adb80e101ca10bc20f835702f223ac6f9916309e95786adb80e12bc25794adb80c500ee01d471a8f3f178e2f2c78b812d1a1e433403e55e78d2a44baaf2d5e30302578c03b807302d636a2af1d5b701c2234aaf0c17511a5577eaef8e45036639faaefc1c1035e3e72aeec5371bf9576e23e8f4aaa3f0d0ca8f482190421acaaecc82b0829)))) (q (q (ReplayFast.packedGroup 6 0x5fc981563381720654075530388fa4c0ab18c1992c5f12f40af430389860c0a302c5770c0958b69f98432a9db25c4a7694baa35b00ec01191ed235a481ab15c195122d2c3621b8b0cac5306041024b658bde2d929e6c4bd2799589e29d83b9040958960c081871d65029615480a507360b6ab11c181031a3e3ab10c17725fe5882a09c04328255886257817709b1587e6a485311a85587635386ab03b2149ab0dc3d9081223d2b0cc41b085a187a989d313064a011494f5617808e25c40e9929eac271aa435580470801582e0e6815eab4705d40c68f5c9d6f06340c38eb6ab2f06347d654d988fa536499455938552075c04f558580c601ba3e5d3290f964bbaac1d4bb05520a94ab5844d008e018c20183ff07fa01bc3548adf0cee42eaa9dc52b0a6e35baa91c3c504d20b7aa8ecc6d08fa2e82a68c12d24c9530621e843f1a85521ea24845c9a5b34b429b8d22a7b73f0c2988fb49f6f14ac29b8fb6a14b15d4a0d49f780c652ec15482a512e211341ec803b00ea00943f89265238204c49ed8b2707af1aa42004063a9760aa44b8844d0c6e00ec135826707ae018c1ff83fd0cd6044c85243d784ce09aca5d82a9054a25c422683d90c6e00ec03a91c112d62c9c20086a907ae27daa3ac03b004a51c6202806aa6cb10d49b2543183064c0aa0ac4350c3210b42764ae7882e2b9a911c451055a17bc911534f95f657ba9a4ccf91a1a4f046a75333887e4c46258880aa60b12bc2548f42a603114401d9414a5eb12c40d9814ea1b700ec01290daa59f1364207845aa0df0bbc1758160980714cc29e906e822302840ee929e812302445be8c03057a044403c82869807300c173807d0f3a1dec01592ab19094ab629484eea35715b430c50c984f60b041174cc588a232d60f080a0822302440888b7c981300440504be986ba09ea5e7c4c7269d2c1e01d92108223044403e87a50fd2584a44dc5332b09205e1f082e3a32a1182088c1112922186c3728b07102e2f3c17282e31135205e17282e3102e226e0c6889a960f0b9421a861d0bc62c1a5e7c2e505c601f43d288190702061c0ba8ba526922f3a40bcc0917d2582c40b807c822302440888b7c994310341ff4c7388a2076405243038172058a088c2e102220c0a633c65d0cda160a624d1ab2621044615684530bde4a74955863505b20b6c052811107520d1c8524b83908e57c25b8c55309e52c9e355811306550c16354947486070c0c173807d0f3a1dec18294bb164d2dae19f8c8c96cb165c94e4b27989200cc5934ae38ef61e424fbc03b00ea4014031951c8fe304a4932430381220c0c57182e705c231cc650807d0ada05940ba818703021e74a488b6b16ca2dc43bd802b25590c0e31b8b83086a0c0c3f88425089a187430f856d0e02319c65a8c49198a191497a47f180764464182c29305ca01f4864827a860710d402682bd06060c1417282e30b5609ac96782d905be17cc1548361137227844fa825f11ee1a043f889f713f222dc34d52f598ce4b9657d88bea59f187c17282e304d60b6416f82a90d0222844f052b387c64abe8ca95f0970702445c1818d194301ec3d2881905ca0b8c63983810ada1b9430d4b83970618dc6505147831e568a2c3c3330b0d44f62239430a16f11149724c9582ee451a635c4472b05317621e889082df05bca9d4c4f886a51c213fc03904fd31060b692ce9877113c97a420f8476083a61bc4af2b2d1a6e3a3869a8093012498040b585ce02d23c1c2e70f051b362d688e689ef111427b439187221b32616c44b2a452f8e22994c097ab07449594bbd82e64aba453c5b1114d0e9e22881e5074e029a5cfc437290d2c763b3918496031aac89e46bf8d161afa573c4250c3d28cea24951882a742dc0a942839462281c3a48a3283132bec22e4091a60a02440c48b1d160210d41418ae7176d2c069828bf886fb1dec3c8805483130244141818905ce2f3c604807d0f4a1e743cf88190ef62114b05802b007200b45f48c3716320df42018c9518ba1924a8c437d811e2f8c5cf409181220df458e94d105061fa464284350bde2c045ea8c4100ee2c3625e92a2960f01f4864828095f746541f1437d831232542ba8c7281230a0c0c482e7163a024403e837d0f3a1dec0168b1915f610d4573c077097a4e4c642437d85ce2c1c0168b0c81232c741358c6b01220df4616409185060b9c03e87a50f3a1e7c63987fb103220fc3bd88450ada2ef42018ae701212ef6173807d0f3a1dec639856d0f3e211441f87a510321fec14185db0d5202441bed4bf19090246220843505c20b941718bbd04f60a0404884130bc6321430c93a50dca1c0461d837d189e14c4284874308bd31ce639807c850705d417382e52b2601ec3d2879d0ff642e40a581510122104c1414b9f973e061c9998b9eac2312f40c984f2a6670b9c171807b0f421eec41580d3023201bcac89332ac1f46142f05305ac1e432403e4c6b831231aa91fc3bb059531ce3d287e92c213156254850697c70094a32818f025a568c0e781cb242207ba5e3c77f0f592f0623b91b0963b0b9c58e4b998e5618d258ec03916192c06171857504652bd6012806883132bd4580818302ee062458e8b9907c211dcb0b4b999056211caf88b9f178e2f8ca328c72963b2bd4580818302ee06245ef8b9917822c4e8cc91b09603) (ReplayFast.packedGroup 6 0x78cb3752d1908a223a965d4091089474eaf78fea9ee712a4a0441e3ad0259e406681e31ee63dda7c1c63b0b12474a7b9cf83290243fc417882b0ff6211c230863b0c7e3dca7c1c3d900ea10dca5385e321fe20bc413882b0ff642e44238f83081e4b4431f8fe9104a06b40f08f232d0645ec7614f83aa2e116c29e8f739fc63fa496593fe89430a4c31841e388a6078c7b9843d21fe209c4158833108e1794ab984910b1210f445f845b0c7e14a47c1871d2d15078e87f882b108e078ca4084a108b5570e37c86ff2b855a36019811d21d15a260bc910ca90314e47ef41e383c6128621e8fc683c73f1c27c8033180e17a4b44845b0a5214f47f488252902078c9cb84a11d855a2e96492f0ad1317a4422882907c60f844238795108620cc87595170bca55ccaad80fb2d0b228c8a19494a9031e4c3c8880f1066129ca4085e4a96b18eca5a5681819a34cab3fc6df06c959f62588508acf303347f255b587fa10042cb840ca5eb167c200523382d61fe61ab92f4819b52cc0664207887e545a0ffc47d1f3503367d081ff2cf20334a5982068f2f228c8a188a6840f56d4af790572b6a59f4103882f0ff659d4b3f90630822192c324905d20ca165c38e92090c61081eb3e90632cea1044b3f84572cd23bcc12983e108ee1fe43c987970fca43ac3ef822f04fa0bc414982c3239606b410382050232059407647f98c9659a497c825300aa000482e90650b2e1c74318829304fa1fdc3fc90af0fa248cab3ed66d2ce956d642288470f9a1f94414879504a6016402a811d000248ce12983e108ee08bc178904f1de6492c61b8f50819b52cc0664a8f881a2a3a066d679086e01d4ada95ef019a5a1482b84b720c659f463f8ef3090a120c919567d896e31fcb3e96812a9d5a1608e825300b255b63c987e52d0d0336b42811d2ada1e4c3c887e510520f8412980ccad0f0bd411740cd845e03343bd8033201956d6ada96859de65a0e1448b9ea6cf211c3ca88450fca094c02c811926cd56d642387952b69181e2f48606ad0310dc29484ef03423bcab3fc88f209d29461ab816b14a159f6832854507b210dc25b94a70bea3bcc83281a125e2125c9f9435984f609f41ac85eb113d59ee2958d24a87b12dca1e5679a966356a9dcc4632772555ab3bc437034213d2b39c0cb0ef54f2e0ca93caaccf372ca598df898b714044074c29913e21f4453485190a2220a07ac0f518b603d40ff8c2918465964a6541ffa966320a07ac0f51fa659040ff565b89622032b20d0ff105e261e2bb964083ff40c407ac1ff2cb603d44c38f77130e3e8cb29c6432ca6532ab25c82f0c17149430556498aee506a8b1d16321fd261ea5996492c96599c0988129180a3f9c229933501464a0c4c35667a9665924b258fe708a64cd4a0181072ccd592eb2494b308a24f94a009413240e0a4cb2587ff0262301419582af0bd23f447968ff1087a12bc966564b88a247b40d693e52c9559c638e85450eed599e0f595951fc23b0c9fd8fdeac97599c7918fdf0f963b0ab24d4b3004600ec0338069080a173cb25863f2c9259be2bb934f1fc15926011803b00ea1144b2491c1185630942159404ac9700ec011806900ce1754b2540bd817a0082b25c577144959262289401282649ea986c41125a146b621e843f1f95286629c8fea930f500c0f591ec81eb03d47d04201905a0bd4056930c81eb3f940ff965b0402418cb25966f0b56008c01d804d00ea114ca0191ad2cce175403285d72c8e153c50c9649143e261c480864b0cfa0cf48e086b124f622d407a878b201a413c091966b887a53d2100c1ff2cb6418c01d802300ce0464b379335035a59ac416882b0fbe211c1009672acd7114ca0193350076008c0338107014659aa100c2012c8e153c10382c5137d59be7f2845128265004b25966f105e20b441587fb0fbe211cb38845123da06b4011803b00ce04641009675082211449049206aceb22448275673acda1172b37d64b2cde418a100c437272a0594100566f88a2504ca00966f2ce331fc93d566f88a2028ca099401004600ecb358066acdb10f48064201876a0802b35d6672cd23bcc0988c7f065559a6994904eaccf008c21b966585120222b25d6651ffa592c2028a10accb114c20291ad804600ec03a91ad11ea470291fc64b247d598e3249661917e46568ca92f8acb737e4b2d8dcaacbf57bc6e7565bacb610f4321965daca2117242dc85b1145596e0ff8dd8aaff06ccb21528982fa48ba0ffc44d2512481cb2c8fe5089a481c01d83d900ea008c8e0896b080659647d0813f20ba09542ba89c107c6019411f8271068e20ac4c489ff108e07fcabf56598526595e87f882f0ff64ffab2ac6432ca70a4c30252899bf2372c94494bf1bf54a266fb85710c86545c2089288aca3465487f54b38c8643fc2bb882b29664a22b27c63b1ff55936257880cac9719248435215a42a4ffab24ca1d2c8f14cc8de543b880622eca1d83feac8b0e7c15a52bb835a4aeab21c16b245d07960f282b12395584e2269612ac8314942f49641219d302622881e11812058a8bdc16722f559063fd87e904620b0413e563f8aee2412ae5c4372b9518162f48604ac7b0ed4b1dc2f507051fce29e8ac68c0b1fcc3025639833212f427a563782fa0822283c1b30962141ab1ac3b506ae0b2caa18800a607)) (q (ReplayFast.packedGroup 6 0x3ffab4bc5db0b1213daafac1ad044556c620195b0a25304b489445878b0e0deaaf5c4772869423e2258597211e177ca83804b0d760cacaf4c2ab0e3e18c2049c07d0f3a42f43d08795005a014c08c8055049a089416e81ad0526024a920c7eb0eed46fe1ab81752a864afa459c24d116545ee1ec92a30c6a529c25d9240a19f011c1fe40fd89da13cc23b816522d9033607e8fe5253203327cac5d50819261e12995f500f918a62bb8f9481fb033407e8987206112ce29795ea81fb5a5c25980fd01990bc60ec8c3a81fb03f4a598c7f190601f43d287a10f3e54443f48795108a11dc867864b20ca45ec82b843f2be2464c82785290c52356c1298059023208bc17880d12bd23bca314c45300764dfc8f7911902661aec314517ba702076461d8d5b0b2e4d0c80650cfa90e512c21f900d219e415c0238d5b180e094c149911481fb03f4321906281fb07cc047807d290e5444a2587a50f3a1e7c207843f08ee201c85c884520c63214644900f20b211848df8047270214a426786e5180e3574828829309e20b2cae682c902ca064c1b583af04a203f47a950cfa70252fc804451d86ae550a259c0cd096601f43d285250c8615dc86744b39f425a5c8bd80cd00fa1e7c42295ef2a221e8441583e30d0e1e943fd807918fa320483190570ade114c906864b20ca1c74b4d91932cea147441284b303c23d42b4dc411087a09f480682930b2e18c228ec79f108a57bc82b879d106614a422b9675101612dc2f1851d0c5e12442c4859707d240328bdc0cd00fa1e7c42295ef0f4220ac3ce90b92cd205ec831905722f6192c8328825035a07847a880ad2d330d5c0a5517b80fa1e7c42295ef20ae418c3ce90b9290e45ec2305697819a5a5c4c3c07d130e1e92b4bc0cd00fa1e84415967307c547a60cb91e8ace715d482e517b881e14f48328825035a07848bd8f50896712bc259562f832658bab36d67300a5599e19f89ccacb70ba4077564190665822af4c19d01d953ae1ab8175029d4c3641592f8a15b18ec85652e18a66464a905c4af25c1479ea5d824929d9307e98694ea819b033460f96411fa5307e0669030981b151c25b8724980f11440ec80a68fd718ac2ec4415988e537497740cd819a599c3f58c0d183e3f9c2298415000a596488c4415882a3f84a758f23087e596a20ac453282655ac0ec91e729d6028c5f18fdf180a301c7918fc7065612bc21e85e9082a20ac9948ec3033649847834c1fa96630367f28c0d000a009c986906308a602840d68c1f1de61f2c7a84c1fa416413a606d063181a13e4a75804d08a62f8c05195e90a5657c4422922d18fe320c7a891ff1052403462383e1008e56d47798477183d57a68f3904e983f2c040cd95e8981b418c8f3904f20ae55acb3694730056114ca09956b03b2028c806948f245a192c22d8529181a307ab2ac82721fd594e0cd8084abef14acae7d32910ca311aa0ec491035a3152986c005001207340c895f69edf47141134f0781420044074833f043d311e257847d02e6135a60fc791104e014c9948119044a08840cd8bb1175e47147874c0d83b253ac22988330bca124428f852108361c740438f6f02ca44323f5c0cd2cce1fac6068c1f1ab9308e8fe8526983f3f9c60f86432702573c82c4c1fa43a4142606d0630fd7311c60f8d3317c6028c011803b266a074c3f5921d181a3056254843f28125a62606cc0d181642ec654969b00cd1fae9c0803b182a304485d8ca900ce3fcc12687ea983f028c5f18d3b1846307c01d8023266a42ec0e98067195209348528ff8988f114c6238f07000a595488c4f07aca6190c8f38f07283a4c346aa541da9d65a5c6ab8c73052650742578d0ead2f479c6aa55cf887e4c3625492cb2b0d3c1e321930c995342ec93d8066988f356c0518be308a600ec011921d29964cd4ae78293035a074cb4b969d195210fc2548c470c96192478396a100ce49eca8585e325995a8685d821304221a94353877719853c1e01195cf266a06b47b487cb1e0e5a7e0cd82890109311eb4e8ca90a5610fc5f18459108a20a4b34969f2d4252fc6238ed924f65342b50cca9087e5a742958459108a20a4b34969f0076028c5f196a12c2642ec033824d214a4172b50c03b1db21014908569f8076028c5f183e719063bcc19594d1242209b42024ca980764e040518be3195242ec1958067049a09b4852907cad3b00ec0518be3193e42ec1958067049a09b48529070944b04fc512569b849a1fac7f65699908a57c2b4bcbd91936470c3e59123175d075e22683ff12e2166c0eb81d32d2b49ec85d806eabb3576487f55e9a4c203aa939c6f302f213628d0c8a7225b44b48d0479780661e5a916c8470f2a43923cbc79700a92146aab8851114d1e5e2f283ed2ab603ec3cb4a4386ae290a314c2af0562114c03a81d3238a48b4113877724e613ac37c84e10c5257a2b49c75f05715a3e0e694e6911b19bc39740f5abce03b2066c0f5019a2232abfc2f521e948ae0b5811d05ea48aa446d68f1fa518261f1888d0c1148de1db8f9895bf11ac56f80e88ff305ac3fc92372afd5a4629492faad1f352cb3c9030ad17171c2005681823a3b7a255c8330956202ab3cc5772cdf094ca0d50d788f611e486b53f5823a4ca423e817f27e9078e40d8382819b03d4b3380cd1fce03347bb80cd2cf2) (q (ReplayFast.packedGroup 6 0x1e84a88919329de1e5423b85290e061ed427792a1085e10b4a4890e115d6093416782d52a12088cb0f917b1ab92bae21683050bb2178420385952e124a046ae8aeb219902d609480b525fe3a02a0cc411050150463f2822ea5170674012812d04d6019c00880e905d22fd42418485086a0c14a0c93772516138c30c52ff80fa54443ce87a108ee20cc41583e30ada4bfca088e6f1c8a01f43cf88451cfa578421d8890abc301f43cf88451cfa5c6cb8f541184d6009409695b12822019c7378e65005610f41f685892dd54bfe03e87a110560f8c2b687a510321feca88847704d62fd41d092b5886a391471a95e12e2102d605a8e80a1a7555c374881d112e193a427c53123251ed625b819d256906c60c692ff2e3102d6094970b0122031415e807d2a221e943ce87a1103242e43ca882b07c61a1c869971d109e338c5bd8e631c8639c401990e3030611e40298339023615bc116824f264606c43c180b50f6a20f41d886e9070506c60c191bf06ae0a8c0d892b8909f544403e87a110560f8c343879f0f2a1e74419884f00fa1e7c422971f9c8a3174732484f99ce399c0fe884eae3b39bc03e879f108a5c2c73e971508925c6e03e879f108a1e943fd8e451122104474285ef0b2e482431950d3a1a604a2aabc5370dde4b3a427cce71cce10f4871955b0bca0ce4aab80fb109d5c663779216a1a75c2c8698e6eae2710f43cb50d380fa33940488e7d17021e7c42295f11cfe519471a855b82ee544423c807d0f4220ac1f186870f2a1e7485c87a50ff646fc61b8357000202c495c828100a6462c1c985ed0ab60ce411c90d2ae17132c03e879f2e165c4cb8c43a1886a4f348f883a12e195c667378ce51cca07f47225713ae1601f43cf88452e265c52b8bc1b31c655c567378e452bde39fab89c3d900fa1e8441583e30ada1e9440c87fb2a2211dc25b8449086a39140c0970f032e38d4b88c3572e2218642f18280ae231b94380837f07723a1ab87c43509ea2654469860f08655c2e03e87a110560f8c2b687952a2211dcb858e6519ca067401990e300a6093408c80ed11ee101c2f0570b886a4384b858e84ae1b0d8445085f30c312dde5ba8b770cf15c2e2f790ef2e13165c2258633059e1762870c19d189e10d4b83812f230a51bc870570791ee03b2afac293237d4a4e30c8629885a13d2094d2990c525bf4094905ca51f15b49494129a53201f4a88879f02522114afa9299251e4034818970380fa1e8441583e30f3e21143ce8833217a5444b54d6f32a794a3e20196a91f4104a6135929908ee2fd47d0903100fa1e8441583e30d0e15b43cf88450f3a20cc85e84cb018a4a64220953d2bde5694294853d10aa54fc806826b060a009420180410bc2176c03688bb0b2a166c63f905720ca04a419584490e42221c94755bb872e0b72947c6b707fa1dd424b95ba97eb00949474bf180fa5b7c8664629adfa4a64b818d5b018a4a6403e87a110560f8c31496df206118a65f8862917ea4332b81d2992e06356ab82c481109f213c090570380fa07cc06292992062320463e90cc89bb1bbc26e5701888e4672b78d50b2de15bfe0b48f5aadfb4a6474156fb8172063c07456f9a5324172b7bcfab02ee3c72b7ac56d269d59d6b74904cabeb40c42209674a92b100c1fe42e385c60f8aa0cc06725360b7a43ec6f70cf11406220953d013214a4afa44b5805a54242209419012d119601c844500fa544498a87a50f3a0a843fd90bd1066202c04a84f72a7e119408094950a0221f425a8882a767009403593b300dd12862c484a0ade713dca9f9101218608f4452914311fd5bc619582a705ba227e1ce8634896b227c3ec84b5038d0b6614782d8addf1114227936aadd723dc2ec42a7854e5baab2dc2ef2cb523ee0b288faaddb3bd4a5f8ed08bbf1aa435285dea8eb27dca3a56eb85560caab74d60122d55a16222803909ee54fcad293a72d095b9e84982d8adcb096411856e3a1c2176484b83dd0aca10ca870d0e10d821a3427a56e181f62152b6fc07d0f3e21143ce90bd088249bcb6ed2a72db707e4a9e56d98882545ab6bc82b26c55b5635d93d2ada70d5c2ff56d186960f42b67c441108a210c423879f217a1e5403d92a703ea4e62b66c63f24011d16387925d0e7e1d1450f56cb87964b02b64c1cd03a646fc5ee56c7831a05d47a0509f8dba42cc84f865d0e5d5b162648432ad8746fc57e56c1880e49d2ac2c35124e919ae01d95930c6e1134b0994bb2b0a0ffc152866b217518262bb8608ad7f00ecac9830521760a94b5ed2c10422027ab5dc407139d11662988458ad73127408b4bdd97b62f7419556b7888e202a591d0611abe52fc808460b8c161e922eec5850bb92c865918b2106554eae9d5849b08014676016919cad6b1a9c318528b825a009411383c505aa4a2c9b956b38a5254f2b58c85b11055abe0d6962ead5b4cfc6aa56aba7de3a8a947c19d251d4fbe0ba93ee91674ffc4598230ad5304b4038564b8aee592c87f53ef81021e9440c91bf06ae0a4c9f7837ead4f388499f8e7ca4df01f49379398ad4b15b487b56a38d4a1a9c3bb4839913220e2b50d6a1044d1f1e94a87c6ad43041c111569d86ae4ae2af4c3751391541e815847d1dbd423e2258597211e541caf49092a62b4c5403e469f8d3e01f2b4dc4170a3d2b5e03e879d15ae) (ReplayFast.packedGroup 6 0x28cc8c98529282a1c0c38083010d7a41843a782f513d104a60388e80816b5be4038c0b50126194c038812908ca4cfc815933f08fe10c2232cedf1d6a5ba4776412980e2194c05a81290126119421a8aa52c4a3e3403e87a110560f8c2b6879d106642f43d288190ff6544417a90330bde52fc30c8fff15ae1b9447d9684954b01f43d0882b07c615b43cf88452a2211dca9e8529282a1c0403e879f108a54f4b81804d154a14f45919066954b3e1ca5f8fa288cb04a405a80710ca6024c03e879d217a11947598ee90bde52fc767844500724dac9d3844f1dc5119603e87a110560f8c2b6879f108a544423b953d0a5250543808eb50a7a3bda038c653016a024c0388465267e40acb81900708ff52fc82844659dbe5c0cb764071825202d43298aa5086a07cc048807d2a221e943d0847f103220ac1f1856d00e231640c382f50ade40cc2f794bf0c322b5c7ff86e508ca23ee13c838080e301f43d0882b07c615b43cf88450f4a2064a8884772e0628cca9e8529282a1b943808071080640440c388fa954b04a405a8653012610d4135807d0f3a1e8485e882b07c615b45528ee90bde52fc94a86191d9e5c3437291012d5e5aaa552c07d0f4220ac1f1856d0f3e2114a8884772e0654f429494150e0201c42018ed08ca7024c32996a6948b10f422d4653812604a405a96a504d60c143298e21030e02043cf88450f4a20643fd8b7f256a5c549d28e848ca709ac329407184d6583c03840c18182122a329c4352a2211dc73786531cfe10fc8c985290a6250543808e868ca712dc2a380fd09de1b940c993ef1c6903d617a8aa4816b03d46a5865301ea544404980b51dbd194e73780f5825202440499299057a194c07a8a452d5a03d467d4a4580fa1e7c422953d0a5228cc3d0882b07c615b43d288192a2211dca0a86e50e0233ec0c382f507061d546af48fb8eaa58ea07ad511016a03d2329cce52a2201f43d087950ca6061c3dd87a50fd21e7417a966d115308bc000804f01a51f1e380854b282902d605a807c8f8b186cb0c88fb09e5194e0498e208a0310f48c9412982525bf494c903125325c0c131d00d029752fc831412981264a64b7e8d5b00fa00b43ce87a12a221e54b368ef2816b1e843ca879d005a59b2049c129016a024c13196a502950fce0bb911082970fcc0a5902f2cea3e7a0a5c3f3074201f43d2879d0ff642f485c85011f263d140c0814a8a03544423b8441232614a4a0a87011f3e14f483043f387e640bca888477236201f43ce90b9025a00942209193209a133c7a7850124ae22a2280cf4f186e41321f9d199033a10d40968bf501da099c89795e728de4e8216dc3572831098e04980b5025202440629299057a40bc07a8d588127024c09480b504c65a9416d83f30862588c040879d04d63ffc41984f70b12176485e844521860a4c16e8427206617bc9b584170c3110c603e879f108a5c0c803916b1f0d0fce13580252b610b6e135830504d600940968067005656c403e95110f3a11dc85e965b25364b0414990c3012e11047ff4263ad4a04a4049826b086a0b6c94583a1016a01f43ce90bd07e617bc30c86e50e0210c422280392e064dac227826327de4e9c7a14431886214049f78f2e8a0301f43cf88452a7a137e29e901088634fbc78943f3a01e5c0c7cb93a31e910c2e29e905a85b710d4135802507b2100c02085db0bc201b445d85950b36544411584772712505430c82db0862037a16dd707163a4a4a093d185084e089a049c129016a031404981270616352c16d830b81224a6415e807d0f3e211407a8d5522d6348207ad6df01e9049e09480b5024e352c16dc07d0f3a1e843ca882b07c615b4a84824d10660b6c20396971ffd0b6e03e90330bde47541498bca824f07cc0498129016a02440629299057a5c0c07a82db00fa1e8441583e30ada186c22091930a521e7c422879d217a34fc18583cb2d461de435d84df0c320fcc14982cf013214040d6818f044a3574b6181270f8d137e2f78d5c87e7475c6ae42db80fa1e8441583e30ada11048c98d3f06160b6c26f860f1aba165c22597090c5e1aecaea42db8796106c30b83f305b5137e8778d5c890354ec6b085311ad10fce03e879d217a11041498099035a4b0c8df8d0e8617357c29b8d5481eb544403e87a110560f8c34387950882464c519926f2a122fc419c830b0ca604843e287c31132454c24085370c9d024e05a812901265a940628079074203d4923807d0f4a1e743d087fb217a42e43ca83f31a1a347c0a5c357035e5064855814a87e710d4a8483f30c3217bc81943f3849a1b941d5d3ef1e7d098e9f78f1481eb024422091932a2214a423b94150e0211048c980f51a4214f46af40f597e25b7c5f34093ad4a067409480b5086a0e84575807d0f4220ac1f0847707e6098c1348a45059e0b5404984f501ea04649378b0f16220eaa049c07d0f3a42e421a842d094e186426f8093044634340d694ea875710d403e87a110560f8423b87b50f3a20fc0ce84ef09ea14a486380f502324984109926f0756353c686870f088e0704b3e4a45874210d40ce94910c3613bc86380f52bce087452243f3860a067487085d90bc2101c2ca859707ea0fcc634917b085e10b49a5517b886a4e8427a86fb26ad2bae094819d189e07cc05a84350122031403e84412e06))))) (q (q (q (ReplayFast.packedGroup 6 0x9de322845880c3018c0378061080a25c42ed94ba84231384310406180c609ac01d959300de09dc099812b00c20844152866506c2127c18591ee893f09ac10882a5025600ecac980750842108c8e090bb2d7e199c334856d04560f8c010883101861e9ca50960a861704cc135830b042300ec04f821105b911fe1e5854b044d0eae0ba818d1d4d09de13b826b0076019c004863700c64e0403784032b26127c1e285db0142087c112842308fe064c2ef83ab0a9a1bdc1d1924e8bb70a4c31b81cd237e3d4a24fc2a504d600ec03380092b264e0418580a1084611fc2ef866f2d72199223fc425082e01e48a880810f4220ac1f1856d262e1864168821f044a139c0d4430b854a0a4c01d95930c6e5b2213bc26b0076019c005806300de564c88c809f05ba105c21281ad03a607341e28215041a0be413b830b0656092c2e386190dca11fc8a8951108ee25e223fd3ef1d490c2e33b866309164a845d08305a67e31b213bd4b9060a4a842b68c711746482c5e642198fe24f72031c0632532036e31b906280c7086401d84510142078406d85db00de18dc202806313ee01e40c081a326f2264c4d285bb20bd08662ed8637206601f43cf88452bde416206dc0db0076114405081e1282601bc201826b0bb6086415482a500f218dc03a8277004a4994098830b05be551c21d81a72bc6246c04091c10f420cac415936306090c2e012803b08a202840f0806f080609ac2ed8219055201e4a88807d08ee1e8441583e30ada0c14a1382ef05d2470c07881a7087618dc15482a508a2504c13592650262199439484b7023200ec05081ad00ea01f43d087a310561f7c1f1856d060a5b8ca1381650cee080c8fe871284ef207c03c90330302068ca88899926f2265423b856d05a20c144cd82772a3a0cac1858555134214e48e7430b8ada1aec2ec85a90cbe0c041b3899684ef235425b970e81b701bc201826b0bb6086415482a5007618dc23f8277004a1fc493281310cca0d8406d93cd05be07acaa380a10e022b9a13bc6370432176c037840308fe10d443c82a9007640cc13b830b05a2464c38085290f8911fe43c85dd2065036e03a8435279a07ac0508421084647041958667060a08ac30980df01b613d213bd0330bba0c2c21a870104ee028403c951100fa464c23b94ef0a5213b40ac81a288eb50acaf3861a887712dc21a8545093d0eae211809d02c507fe0ff8eb481a70bd40694277884a108c20b82770e02186427a857d0ba2122c446877085b3580462e4219a97601bc133821900f20b6493281310076446422894bb28ea1fc42518075084200948e084250846105c04f82dd07360f440f580b900421e041f183e10ada11dc30c830508ea1bf437b9283045219e210cd4bb00de0864133c26b08090866a5d806f080a01bc01d91190876114410c84250846105c04f80791a1e0b7403383ad0012002c13385db07560f1c185962501021e943d0881910560f8c2b686190dca58ec76f430b8616464a1d5c39b08a21094211841708760f4413b847f030202043d0882b07c615b430c86e50e020eac2eed6472325176e31b8fa288ff0774386816084ef109420b807902ca06ac04087010f425b5c30c426787360c94189824b03d60f442e3861911421c040d5816084334a64773929908fe05ec040879f108a40c4aa0905680df08642ed866b0c6e01bc13b89b1059e2abc55682670b6616b455888931555099e4d882d3059e099c01d9593253201d449785dd0142087c0b280810f4220ac1f1856d262e59ca2eec1d30bb924be497805f0256470463d9004936309348528637196e32e4acd45df86c2058a2eec03b0c6e027465b8cb9253d176e2ed85dd00df0864a3a806f00fa26f43d0882b07c656dc11689e48bbb0b3c4e745db807644642288423082e10ec2ed85df0bba54448c984770a5214cc29e964709da1c0482d45dd8432177412690a51f3d177e10c85dd049a429481745dd843251d4687806e8bb7086494c813f2ce6283a24fc70101f9086694c803b0c6e436c135806f00d6002424f93812b26560c099812b13620a94332872f0bba0d842ef9275217619dc331867509161b0484b83cb0bb60b7c30987750a96084c10c951d02b6568c52c45dd8bba31fc85d49b1893e09ac037803b2d79127e135806f21b64a6431b8f15054a418c2ef849f0876105c212844d08a2027493a83510272042c7cb90ab1dd2464c4d88a0b09fa3bba855d33f02f602043d0879f105621141f1856d206618649c495ef20953e5e7cb8eb4893f09ac2ef803b00d6003403790db0c6e01d40508107093e04e486795849f2f4cfc2ef82a5082e1094226927506a22a7c3d0882b1f5a0f8c9c491aa9e2b09ac03790db1a1d3b9e7738ebb25c23c0a185c5330615177635286a90cb6199c2ee4c038a72300a789c53b206d199633291348c1b534c03e449f820e04e41a4835105be17843068615086611bc28c849e9a1f00ec04f82dd020e0d2409c40bb890602ec0754bf5886a48a25f3c697090e19cc2c14bcb829e2c76209828095d717b44054ad782ea060478e4aa5805a4e5a4f4d37b00e123ee23e904e8ca7061c0c08eba88ff4a647d0446583823c0a05ac1af215655da038c0b500e2024c218cef1267e413205ac129016a01c4049902f00fa1e8441583e30ada3bc4a8884770882) (ReplayFast.packedGroup 6 0x42f48a480b5032a2bf24f9c2eb05d22e7c57b817d13e5290617a8aa093e70bd45208a9d03320d5c57e492f86ae2992406c2eb05de2f4475a8c928f8b00b43d587ad10521e541f0805301961df22adc5fb0cea198c17482f50aee161455144abaaea01c209ec13d17c907f68ff84d6827b04f42558c0500c207f42ad880d0f8a2c7c577929913e62c92406c2eb05de2d045ca8c3d267e30e425b956710191f165a4945505b224bc5d3455b80c20f6403a82ed05de011c014802083fb04f42558c0505d6156c9e687c51692132c030880d163e30f40fe8bd2901b01842659299101a12dc4f9892f177e05a403d916d0f4a1e7c23b87fb108a2b9416d845a95cb10d4294853d09da1c04628492f899624ba4f9c06116522c24911843d165a26c629e9192901b31145928bd903fb05a494281fc8f8b0bac2ad93cd00c201d418c831d089a011c5a49299208e321c15691cb03d612dc38694571962165cada851b0c611c3621a93928ab72d243868061162a0b841758c6d0a72060c16c947f22da1e843d1847710561f7c3e28c3d15d21f542ad8bbe8f8b0ba464382ad239606b4101811901da1f146538b6525f232923e2c2eb0faa069a386d299169104f62558c0500c20bac09e82ad24424aaca5d81ad000a1f143868c0918e91c369f186750cc60c6c18c830f063a0bac4068b8f16ae1c32406d3e30ffe20344d88bd9193631140b5835718ba54ac95c49b185c217a44f9835715ca2efc5e8843d136127ce33a866305d627ca406cafd16122c9458d84af087a20323e2cc0509561f125eec2eb05d22bf44c0c2f506ae27823e2c061063a0c3c0628135027a4aac00293e324420ab4a5d86750cc60bac4c08c090f8a2bf45928b5786ae27ce2c2857713e51f1608e87c49303001418c831d163e07ac9fe80d5192504f6175813d181232aa09ec06100ea0c3c176831d05de2d5c1ec8047004204f40138ba105d22c5408e82f513012d5e18d8319061e0c745ee8c4b087a3dcc0138b569ee72ca4030830f063a0bac09a8bb3023a33061ab898296af4f8c18c830f06360c745ee87ff194612bc66044ab980a0c6418e84f9095607ac5ab8f732442328c3ff909703662f6a84bcb2900c20c3c18e813512f604745d94f7397922d240b4807b0f3e2114af74b579ee62d5c6199097208710fca414b57887e0c6418e84f903d612a47b9904300c22c541f384a9087e57c4a4188451086203c41985e916ad410e013922127c6330618d8319061e0c74660880d17b92ca60308b289ee7018458a831d063213e40f5922112e257c442288470f9a1e545d99397278200cc5df44ab8a6610fc602904318da57c44228847109a1e7c3ca87e1095651fc8238f7316664e5cade8033035a25c45a04f739ee64f8c00292ab27f62eca7b9c4a906360c64187831d27f6502438644ab980a410c63695f1108a1e7c21f806109563dcc592947f15de009c9f14b5796822d5cb048b5d0b1242ae15684530bde18ca255cc05208631b421f9483212e57c44218833108a20a417483e108ee492c5a0960916ba162494e85e30955425e03a82ed05de0f640238021004e2d22823c0611629410e03082eb05de4f3425e8cb502c606640d68b4917420594299807b0f461f7c101811d162940f62a78a0c9f2f0bb417783d925bd3c560cc8cb49dcf0f6417682ef004a4b7a604c4c318113ad626181629a1f04f40744cb5897a41ba63dc0eb068603c25e6c43526ea1c0c30d4bb1808e11341ec8075219e0ffc580859b2b652ebe2be93649747011c2268cb495631de43ba86bb0e420caa556caad2059168e2b285a2955f40f42979042955b14bc8154aab835a25c252fd1932a2213449bc4a4f8afa549a255c03311222114421884710521df4419879505ce582435084aa936326c444848558d0e215251fc5752afd282e14289ce93ef33140d249b1908a210c42388290f2a12aa4cdc1e1014d25f6380941492f309342ec493185b224be99d81fc925315b4a0a48b38e02186a449c0ad2645223607f90d690e71b94aa247f1939256dc4be47d583c20c0a3e2c40713091e0621b807527fa12f40cc93c88a0f141c9e04713a89257ba334c1cd0142108c0b145078a0e1f5443946678f3e211431bd5ef20a9099e52f8a3f045a293a098c929045a24c2069c17d01a5036e17a823281b31f943ee4085830e0bd4858808080c3018413386370f020934b2490a5210d018613582670c6e321c333806101b643fc41787fb0fd215dc334826b24ca04c43f88085004a00ec980929f082e1084043819501b21c4c04f81eb073622ca042c02529a2066c96982cf01091e06a3a86688ccf1aa432d86670d4a16142ec471380ea0aa4a62466984ce00ec31b80610cd24e0490e8c1f0e2615dc87f882f0fd21fecb2b829311664b4c106809e8e27411c7869077210657dc7b6470d97622ebc19546698c6e036c2bb86692afe3ba2334c66901b618dc2f4870d215a3c22386c5772afd19a606d965904d619a206dc26701b519be22894128cd711f425494da8cd30184011803b1a1e019a332cda9266637d2310c82725f1177e29c852b1b79177697c8df680df53a46fd406180c201ba2edc43f1c15127e12690a51bed0c2e0b58dbe84cf0184a74806f8c6e37ea031c1832dfd018631b80612532418a030c06300de01844fb826729a1)) (q (ReplayFast.packedGroup 6 0x211c3ca8843106601740f980332b3a58242f2955b06721e5c453849311061e2cb36812089df2bbc59e948f16811236a258c32805301e42f7802918f2521c220843d091a4754176829316e62bcc1299114891b0c3c18d826f05d22c245fd8b9506ba29f4a8880d1130d0bb603a82ed05de0f64ae3421398fe084c002802509de2dfc550848c963f064c65a4aa1888201f43cf88450f4220aca4383e30ada2a8458f933f2be22eaa58fc441232614a4a888477163e243c3259703166625f461c8c97297e328a599ccbb18a252fc6634b1f8a5230446058531282a1c046154aa197424cfc6028441121e192cb818aa1190e52fc63c4aa1987210ec62846698bde10d4a53448d891a2d22277c48d16922e8402e8669179201f43d287fb09de47bc88c81ad052645d4209827c89df114c643421380ba2a845bf86630cee0ba417780750076470410988f909de122c243819d01d113be3318677025a122a109c0750076470421091ef0852470c23b8b1f1666082c10984ef2a392cce17488e911a203445d04b1f825a596a550c05d0cc619dc17482ef154204b4074965b033a121a550c08f18fe123418d831905d20a1c15992252a6e2722246c05d0cc619dc90e8023087204d48918087091a06445948b3315d22a8458f8b3597a226045d34aa188722a82599c023243a01cc01d91c12a3a23e2596c27100cd2ca65ca8981177d2c7e58f8b258f564c7258fd0eb10524ca45c7829906ae09ea58dc06101992c0e0c8939495fb00b412c918a93f702b461b49e593de27941b389fa95db2eb44c08bd695434e54891819115412ba65b3898116d92b9621e936907d90d761ae8bfa95472f7457b4aa1972626045dc49ff80fa1e74419843d07da16248558c8693bf07440b1498185d60ba44c0466985d60bbc334405f8532277a02dc05f00b600824f1d37900fa0594a77480d86360c6433b831d10190c1632491c8812750fc163405d81260af402e8287060920362cb94052a710c160498be5057a0c6418783cd076a2732170c53929ea11f420794da80bb2f9404982bd06320c3c17089e3079a10e4011807305da0ba417783b514a223c440689fb0042184c02e830513fd2946011808890b70ed447842e193c604d404982bd05c20334a598bf315da31145c48039263a0a643d587ad217a43ac414877d106e210c13e83e107c6119ca9f95ef0bda17ac343883d01fe216a302c2990c0927ce14c94ae93c7024c4f1830f06360af413782eb05d227cc12989b706ce26e24f9c09313c60af418c830f079a0c6c13782531375278e15e8319061e0f3418d826f0cea198c1748b03076a2734182880d13fe184c2c249ad876a294212ec64904ba5672406c2eb05d2156e4f189ed06de28121aec25316110c164dd822d13c504f614c94a482530d742ff4093980a04f45f28093025104d6039813482532dfc4f486750cc604a45a48073101a0c140118f970ab600ac01c91c1188a1614b1f455b888242f404a81ad274e2f2417582ef15410c160948b49060a26b4406807308820bb417789f3032a2a8c0158039005a2c2457b8b2507b20084041855a954742f417582ef012a4e9c0d68aa182c6129c261940b194d27ce0948bc8935b1f145e88afd01aa2a82406c305169204a43c88843135a20348b58bd1163606540169397174d26b64218827060a2d24039812900463e5c5e487c5032a26b44f98c5d172927ce22094f4935b43fc64d4305969204a478a8bc8826b008c7cb412986320c740a081e706ae06bc17589ac81272f9409e813501262d245bf8169088206bc03f879d217a42e404a80012d31024e09a8c0517ca04f40948b49060a024a406cbc90f8b0c6418e82eb05de056ca1b906e8253301409e8be5026a024c18c831d05d60bbc5e484bd02c607bc64384bd196a059403b870d089e1f144068b312c0e04a2406c5ef11de1e748d78b488f8b19d433886630cee2ddc5a0844122da464423b8ae481270bac04987c5279a2f223e2c43505d60bbc5998b67171e01dc65a84bd02ca058c0d6807f0f3a42f48808b9527262eca181d4390f39024e04982eb0f8a11044068aef166a2ccc5a6807722d63b9c4218b41217a00e49d3809516a206b4181480d888201c4b748b1b17a22e9c03b8ee7187200e403e945114651f1633a86710cc619dc5798b6716da2e14598802500ee0b647cb8b768127024c3e296df1699024e5b38b3128ae024a3e2c2eb2dd2503459a8b33035a06e41818b50826b04f45f28c05050a53a44f9830f063a0bac55180c5023a04d4660828529d227cc08e84390f8a3c545b6802d21d2505c5ed47c581aa04745c28441005a1f148ce93a7035a2032551caa3163e45245748b29174e3c545c74b29973e06545e84ae995460c6418e82eb0282079c5948b9f15d22e12594c2eb15d22d9a58fc319063a0bac0138b67174e3c540f38b8f15d306bc4974aa385d60bbc5519149004e2d9ca06946b035a056c5504aa38a7210e4039816515462a8425794db08ee51ac5b380272cb604645748b1f108a211c3e6879527e230da58fc6750ce2198c33b8c5d16ee4e4c5c54ae98852470401590e90ada5242551c2eb05de06545b3940d035a06e40b184c317552a8629c8b6d171e45acaaf8027108a046441492432cb527ce579844113e62c6ca7a916b15ee211442180270f9a) (q (ReplayFast.packedGroup 6 0x128e0dc81af1ec10fe62e69140822b2c0401083f9022a128a44cc8991191321e1ab8f6a98ff207c1cf95ba98f30c7c188826e98eb562c04987ab0fca43ac636c22f06ce09ea632c1c125d12c862208b2122d506ee22e81bb295d312e8b69379250e1e7c6148c4a98a344043d98a44989721145224c459052524a61ec1cd23dd30e68ac957c96bb00cc5ae4c33a9ca30ae21688ee98531e7441990bd171a5bca612c2b1213130660bc8201a65211f41004c1190524be2606c3412bcd302e86290888c4716e4311432b85d20d0419545c78b8e4c7a603d5ef0f664e9a1bec03306f9226e9d387b311352e4e0d98b92965310d45944bfb8c86593a4bac20d12e92c3603b8b0c97eb07ccb234a8f8a723eda4b5d613151d0bb6176896a975f151c5d74bf381724f9a0edc1db18192f9600293fc97bb1144b0e469b86761a6a087c10f279d2f6e0148c6497b3112ca9c48098d3a202231cc44f0c712f5e03b93c686b70b941ad4bd382fa56b25e8c42d27e52f2696283e2977f07344b84bb9a17a440a5d9d13f0a412ebe25b94bc975b42f441996f2975702e40ca84c3035a05725d3c0390e3a113c5d0c6350c5e0a4c2c4916897331c74978844f25912e5622980a317c631225c9d3c10a66059c08e93b4971f0104a1d4b8d8f3a1e84419882b09ee16b41f14b21908a2c84421490fa32a243a5c5c6490aea0b8a5c4c25300a92e1e2bd8bae90cb0f8c43284d8970b16740864b7f84a654225bbc45d28ba4e625bad2ab00860ab405296e696e74aac023935e96db507ca844b67a556028ca454b5d887a55725abd15905652d562cb939316a318bc8ac9266884b109430c4b4d88fa53da5a4c70f0a092b8603089e8959b11f450a4acb8aee59ca502c47d1de108961cc83a504490a0e1418acd15962b845024acd8e761d0c39a8acc95c31d4439f874915c12d06829847d1ded2cf67ef847d1d852cd621c8b02966700948a340938532024cac546278c4e09242d14b31a86221a43d3947e96531c049be469f85321a7a590c7cd217a02d258fc03b19892c5640382ca96130744a734b0583c2148a57bc4bf098210b4227871d2956187431786fd281d2bce21a94528acf0d5caa1881306f5091612285670b492bbe03080708edb0d2c345876d0d812bb63508559185104260838109014111b623690530a5640d2502c73314092ba63a28a2288db14b4298902a82ab416c8168537209504362f8856a81bb04340aa80dd08d92b9699d883495a712dc97891711049144e88c83a50141143e289850f08652a8e21a870129552a860cd9394951f1134b0b447188e2043c06149ff8d1a1b023fec7fd0501277e8759419101d20eea5196088ae718ec2b98411290d2036023844d07fd19c63e6814c86bb02b43bf87cf186d09d622091d88427009487c402998fe00a410989e9005231fc109827500fa1e7c42295f100fa1e7402e818d18ea20342289445221a2f6a13acc7f0052277c109835d0b5601c403e879d106609d465185ef16ca114c95582ad187200ac572427580ba2c7c33882752bea2f6a13ac05d297619c413a8425223200ac4ff8c4a84eb017433894bb18e620ec58f84350c3254448c984770a522a3c2118bf504e92a3e03a82e905de446400280130866138407882748ce319c418c85ef08a60ab4a22932d17310d761ae8c7f0052084c5478aa128ae325a550c21300ba0bac58f937b00e22f5c1ab91bf13de0a4ca5d8408951f0c6c18c830f063a4dec590435d98fe00a4109806106ba15d403849df8ada0d7663f802921ee084e1ae856d13be2d2402e9391050a066ca3d821327c600141f18827106220ac85e879b108e2a3ca3984b515d12a3e59a95f1175626045e949df80ba2d2433bc19127210d7633b835c901b130c17582ef13bd19de1428b4886bb01745a493910872066c0c890ef04eb2ecc4c08bda84274e44a74819b03222a8a014cc7f042600a46028b1506ba0c3c18d826f0c9613bc2068253190e0174338866306320c3c2f7844b26b6165c31782750d821cac3f5856d07c620c43cd95092ad62e32277c25313790d76187831b04de19d4331840706ba160c3618ad318f10d76602830f063609bc1ae90e50f261e44414883307c64a3cb04435d861e0c6c137835d137912362c482f084eb17bc225880c8053084c63f802904ea2a3c02e848d290e512c519807d082210fc3d287fb04fa0a4c5508677170e13bc6524aa180ba2bcc61e835d1612301c015918a8cef4d6c5c58cab09df07648e5448d80ba2bbc59e8b5509de094c246959f05262cc48e58b5d03b219da547c79700b909d62d586750cc6160c18d830f0b5609d42ba8a8f04b2095458247978872448a014c2130cea198c18d830f005216ac13a858327ee2c142ba8259138112361648803100e43ac42590bf08b900a610980291542084c0148aed0f2e123427747978052084c576805d183e2a8c3cb8b2895db0c6ca768aa1962a2e2c8d28c248053084c63f805d00522a8457b8b490bde017418d831915da0acc8ea8c19234a2e1a576cc1f2ad62bb433bc44b0bde0c6c18c8677063a54e257bc44b0bde0c6c18c830f0cee0c7459091d52a7255ac1594af396120d74acf8b749543084c187831b04de0ba45508b9506ba0bd453e4aa184260ba43cb8af705ea279a3cbc43d08ba211441483e107c6) (ReplayFast.packedGroup 6 0x448c5a04125824a37f2648c47d299d0df6129837c824b0494184c3d90267101c47a4125a06a0f6480881f3277a049409985ab296600a4b818e8719224dfc833412591ea01342d5800d0026019c46885d50bae173c4828911121219f419e86b1115621ec452830902494ef647a83d90809422e324908aa777007c0068013003a575a9dacf71183241ea88ec00d002644725a0c489168223e27cbc45100ea13047cb53a593d237f2556cbf515594e260209494a70f01dc25e870ca253151c894537d9056211c52244dd8a6e13729bac443007206e404a93af245d4dae0c2971888b310fc22c4277887e09da775ceeb0a5a3b8a9a0c6451fd1366e9a08181030a05f46cd53698b6a22fa9afd4df25610fd60388e5c8217042c1fa5357a3023232382c6d10d121d6c38253419d6e364c0c58dba817b0c44189830f062e0c54a71403d80ee00f405e4b0589861144582533b9fc64c8e74080611ab14c7e7f292199d0601846ad436381f20e2489c426f85a609ba0abc15706c544ae1a382d5079d233e10b92188f930d1c16a83cc8d670cfc1e64651867a1cf407d88cf0f821f2489588b7092a194435946b5a776029a1c7c0f9071d049609286b48fdb18bc1248634848b09142d283dd00410cce1c3823906661fb298dc5ef0c5d4966241848524b14c2e0dc9440a56b404c9548ed290df21bc95a52818bde10d4229950b243e4a0465551f7885e32aa56dd1f70c512b66220860c958f2b6456d8749158d313e6278b28a6031cbc3b94c4f949e313a97fc1d32bfd4bd665d92f8a5e34a04b1643fb8d561aa41fd52ed862a0c440f7442f897210bc2118b86a5c312dc2a28ad309d94b7e3498486a5af1bdc37e921e93f3190c4fc513398f244ca969c439224147ce36991f290cb187c30e86e50ada219228cc5192ae1027eb4781cd0022027a968c3b705951ece22080950f6645aa25ac8310f36209c85e84b489af11f426b885f10c6202c41585e326164ac2964d1ff101e527c26c52c1898605722dac03300aa16d4b0452b5909257c2950d0ff1857113c4138c2b24154a7e04789e8a53b1e7c968529b85324e1a949c041080601b2945c79527354a1e2069580a50b42f4ac55283a99a4cfc8665275805a110498d526f8bd2576292bc0b9032a009c622523babe220ccb89522988de145c26452258a3225c28b3d1010f66459a394c7630e5109be1a3823f04dd054e0e08aa70962054a338caa7038212c405686710f55482e413882b29ca211c2948a44a3ef10b49d093d4822b01cc0118114a3b3144c0f5459f8096167c1ff51c98ada4cb2082c10502712dd62298b74a3874d049cd51ab8a6e55928d4c5b5117d46662069548a32317bc2a788b90aa946161d292eca2f71a34b0251758ebe0f3a8b8c15706bd0bfe34782fea2d31da41e751278d1a449a36cc6d922aa187a8abc3e322f254c28a9c26b2b6100fe8a9803f007a5a528a9c06900d6099485d5151a5f201c28a3c5ab00e130be3048c2ea2130a1498b4c57883a021a304c5770bd243fc30490f5105e0dbcabd4c2f8052315a4c0cb47026a30ba3fbc4a90a5644222ffcb9b13022f0a0a3d2d721f61dfc3d587f7012a051c2ff51358b662432886c02d22193286023844d1941445e228854703b247da109c2e905de084a886d0bd2a6127e622095f908b927ae4f5836713f143ee87594090efa05260a485fea1f300b487445b78b6e28aa78ecf7b1e3a3de2870c6e3243d436e18f8270a19f1a642c250c5873a1caa85ac39d0ec60f52031c0632ded42ce65182cc96ef11045bb50b18aea283a4e9c57713a510560e08414a15b10fc4874a17999609646e844d389a6285a84cc47d1d49011602280a0a12f243447282c111b927ce01c89f2a0df48ec2a050478076027a461c73d11853c76297852b1ee9230e35788c307213c6e21c86189b5f36bc0c281791e3936c65fa8f9a9b5f3eac0b58f5a93bb0a64b1a49a785322772269c16509a6269a6c8c4170836148a236c2b3277a0ad20aac46d02a92b5e56590f49453012c22592f481c30384adb496d95ae25b21a1c3432bcd18a620e8628861728a41858dae945305d40c08f1a944f1a94353876e8b6f16dc51345bd8b6a28a22ddc56d0b7a16ea4b6cdb102d63702491c3ab124636440bc8d9a924705c48ab43ab830e0eaa2dec5bd0b7224822ddc92312da16ec4b244d389aa134c5094a17934e2684267899e934f269c50b84d11441092e12591a90b3e51c21fac3f523f9214e19d88529f6f12a42958b4c966704b45994f978bee10ca7b9d0bd1016025425395009ed706e4b804f15888a54fc5d38491085a4bc2773c19f189d3ad68ac94a8974300e42228ba08d7b1af488b86890c31331e2f78437033212f414291b3273a187a660c4530076028c034806b0a260424ae84cbb8882209c41590bd1066211c8808cb5aa7e13f422d4cb1899e0f7a393c43d2a2d0e5639d83950d62230c38a46d98db21c9a15dc23f057532ae03a845321f5329e20e948c9043577c78b88211c693296273870899475044401487d90fa4ddc37e857d0c3521f630e861f0afa15ec43e4c9b99363fb41298d629937095412c8d348137026c339d0b504f5102e1ec840a8ac7158c115466d8ce619b42644c978aee15d47dc4569803e08ac339866d0ad25b1232fc6730cbe121a649d0b305b9)))) (q (q (ReplayFast.packedGroup 6 0x18cc0388e1127c604fc843860112091a6e15e88dd122a1d2c12fc911121a1a6c2df88ab118a1b2412f804d06111b260758731060e1d1c36489188edb0dac476474b8e961d3618488dd001a004c03585d1120a08b447b88e88e97003400983d912ed1d1e1ee83d9047208ec472909b1211097e19d825e8e6f0dd41b5893484bf097c3f7869a8427084ca6b42e1863a0b82394c39d0e6d1b061ce91748d1f0d148b445c5804e58ca28cc46f0a31167e225859e8b770e74b4940eb8dca03aa272d6a31561102e12d8808819342bc06443f9888a2e9a097c12f1e0d0efe20d8af685c30c549d542d5883a2f4211ac54515a5085e0bf82e0842b0614b13413187ba0f641fc40eb81c224dc39c834b01d616ec215842111ea102c24785cb0ba24d64360865d042a0e7485a87290c660b44098891c842b249c4b4822d127d03be0e08f1681d71ce43a38429083203bc272821b09ea086c00e800d043a03ac20c8087085208540ae852912461cca077c7470b7603bc18c839d072e1cdc4a5868f06de24fa077c0ef0e8e0d2c1e740ef81c2003400983d901de08d449282d5042e019c203895281df03842dd874b077e1d1c1a580ef29921ca2077c7470856106421083d901de0b4431985c50c320a3c077474b92e61d2c4b040ef8e8e0d2c2dd8429003a23dc499913f0e9a085c106816313fe10a420c800d003a03ba3a6c5bb126644fc3a640ef81de13b40d4474d92360dc449647398e7223c23a3c91101c21d1c4864749847a2392399d3bb043623522ddc5bb122a1ccc0704737885610a4191839721c116ee07087490e6e4d643a6876d0b7625623a6c0e10e6e1cd43a4876d12ae16ee24780e10b761cd44ad47378e9a1cd439b895c8e9b25bc3a0895e8e931ce407089510e6a253a39cc7391229139600683db003a45ec34689ff09ca0d1459747398e921ce4070874d1242258a39cc0e10e9a0f741ed868b0e7244c41b589489243255c247892126b224ea272c3db09ca24f24adc95b12c5102e88e840a92cf0f6c24347498e92038249ec68d090d227e21584210732227a492c419001a021a2ddc92512ce08b449e41398b7604e2597c0e9091525dea38961a8e931d2448849658d4e1b4490f47338e662442198c3dd0661256e490893b845a24ea49bc9371219254e4a989590e96255a4a6c52923251ce639c87430e9a25da39cc9730e7225ba4a0c743123124de48887471229247e019935290b700cca21469d86ae2f2a2d4c69711f11616af282028693311c9d481f925dd0cc63458582824b09042d440e1a06a0cc4092885b1fd203849d2412581c204941ec8dc51f163914b81944b171a01f2198c1251f4a40d4198812503020d242c28fe88693018403f87a110560f8c94c856d00fe1e7c42287a3220a10ac20c83d9069214e416c92cf2642409a1a4c12500ba1a744988b2f06911a7621583dd003210841ec8c53204e4d2c80c434988560f7400c84211af24d2c6b4433181c237f202bc03304a60bd411787e30fd21dec3cc882f00ae032c1f042358832003404441fb85ea08d20fbc93706de250209cc963123e16fc4b240e1801a25347f493e3129a3fa45a081250832003404380e122e2302c47688f116d64d5c47493fd06de1c2448a40e1824a25347f4895b16821064006808919862394043801f0026007446c81fb11da07dc47882d5121a237411c80e111d20dbc48a8709194a0684aeb81f911a2551c1a483210271038647b80e10d02244446889150d3a0cec34d838f116d07de0fb83671b1d07ee46c8125129a3fa44ad8b41083200346618087066223c40fb81fb1b1f234407088e8866310640068089227e10ac21082d5072e18d463f88a127fa245483d86f3211907ee46c801f001a004c00e81fb06ea575c1988914998710640068089010e0b444788c0b11b207dc46880e1189723a41b3837511da4d1c48a4c0b88320034043917111da0dac1b3891511d21c24af3819923012d0620c800d0026108405091190112021c168917111e223b41b58367122a23a4384869503420c024adc94d1fd204940098fc112b639449558fc292b704947e183d91f1610ac21088ef2ca925564748905045a23724a6c85b024a3e9249cc8e906ce23b242dc125057a16161e9885a82671114625807a824b04947f4842b08320f74006801308420f64099858523ca448c044808727c6064449c840928e245041678633276a3c4249cc13f12aa15d46054585927204cc709858525f124e609981251fd22b84b0d465b8aea06222c2c1251fd2004c2c28d8f2556385a2c2cb41206904ce2c285ab024a3fa4038800d02664f8c6fe41338832003432d91e522461c240998915127211f43798f0e9273182483c41338cb600348f281251fd21c241ec813308320034043912323ca004c05e826b09120be4033895b1272085c1ba894c96830f646f28429084232ec9058e0c8cb7161409293a51fd116165a080130842446414981251fd202840e98c2f0b0a196cb2b8cc28cb7004c2109119054a0f741ec92ab0b520184289909324e116165a08125185e3fa41ee85850026108488c82a5255602840e980610a260f6432d868b21265b025a0c1251fd2004c955800d27c62d042b690f71c2d2d06009842122320a941ee83d9255616a4030842b083218741679270824b1064006812523ca) (ReplayFast.packedGroup 6 0x1d4c070815711d20ba434a813082af01944788911066e1d4c01b829f116e1e3484e836711b223b40ab837311a9058601b88ed121a4d1c16188e482730e2c1c2894a81cf04e40738900827330bc470806501c25a8c01b92d7051904c64b28776824b019447840eb8cfa16bc35840e780ca23c43aa890c80cb04c40758037003e0034009801d11f2039c0f981252a3e453c19f86c111a2031448c81390d1e0f3c488876b2bae0194328849d11f904e60988037024a0cfc3608919229e03ac47c951f01ce04e446a8419001a021c21483db08420f64190839b17e6308c11088d9094a138c10e88fc824b00dc07588f90d2604e446a800d003e004c00e88e912ce138caeb812502c20e5c1b688ec824b007c00e800d002600dc07588f90d26039c4b384e32bae132c47481f30e621d7c48c806520de04920b0c03701d623e4349813101c20f3c187834b12ca244439e891881cf00dc07588f90d2604e446a81310832003404383dd07b60f4c0b081f70cf20c3c07341f7862e0c8c1e641318832003409c808701d600dc215842907ba007c1ed801308420074098875f0ed60f2c61788f92bae246446a869300ca058433c950b23b632b20b0c429003a1b5c37c81611b4504c601b8c2f03ee1a4c4b2813083ef03ac47c4139806e03ac1ed88f90d2613a42434125806e038414f8769122100661ee83d900321682075c03707ba007c00683db0026007409280e103ee1a9c36880eb2bae2434617874f0cf21a2448840eb806e07dc85488d9223e23f4080839d024a52a427c86d10d4e03ac12683dd07b630bc33c86910d1204e4429891083ef0494098c0e1006e2464486873b084e2442092c0eb006e007c0068013003a1d7c3b58769121a2464aeb89110b7e0cec33f8065072a230c47288ed07322282032c06503ed03ae01b83dd003e0034009801d11ba03ac2dd81171232242448681250e621dac3b495d7122219fc2d986af115621ec4628131120a1a4447a85d5196e32e496b857e8263045c48480370b762464009842111ce530c472830705a60e6415d871500ca0282092c03701c21cec48891370bae23d2075c8dd085610840758019026218ba075c89f01d60d1c01b842b07ba004c21083d90ebe52a41ea947322b60902075c42b07ba10841ec82d30481039e18c83cc80d715dc7f2406589f213ec3a588fc806f039c035803700ca1d32073c25f00ca237448a80eb0e6201ac0328125067e1a6c215842908320034009909707322384359942b0c320cc448282450d0623b41b886cb11aa1ccc0738975119e086c47c88d900ce234427684cf0672359437a8c9d04a20e3c46042458832003440f828d0322021a035c06b00ca049484b839911d2245434d842b00261084122836f11da44fc8b880a108da1fb415b428b819a3982035c06b04bf019446e825f1229091648a88e906f22352035c24500ca0c24345800d002601ac03385d10b010916032895483ef13fc46c40198856003400c8013084200741ec87ed048a18ba092c8dd121a0b14478406580ca17ec34d828b00ca17ec34d8419001a5992034c3dd219d0196215841903ee186403283412855019620c842b03ee245407580650c3204943b8913f00d107de34d828911c101a639b81f680cb019411f869b068e09c4137842b08320e1c30c861f0baa0e64006801300d21b241434387868e09bc1cc8419001a0a2c1e691e522462c0c827833d9de630647a8428b85162382198c9050c02243210ec50324d10196210842b00ca18d408b869b122a2464472890d121203ac39a915f118e21fc45786cd120a04943b8876f122219ec2d986b127f20cf447488d105d21a6410e87290d6504962e9833080cb01941ce87390e4204943b08915074623c2092c6a700ca0c641ee83db073a1ce438d86790e3e24541c388e480cb1a6c48a80eb00ca1d943b18124877b3064790412581d61cc4353842100264464214801f001a0074472890d2bae244433d83bd022e049448484f90e3208f42d986af115622b445a887b10e221dc366858d0b22241432a853f11ea175474c8bfb241632c437a453f81d61cc41ee83db18d214fc33c84cf0b510ef621583dd08420f64120c63304821694098c5cf11e9049633d80eb0e621cbc08b89090b661abc455887b0d9a241463385d511e9045e1ee83d90249019648a80eb0d3610ac00f800d0026108400e88f111ca2434161811700ca0e8c09887610c66575c7ee85331fed0e8e472890d058603ac398842b07ba10841ec89110cf60cdc1d18633048216942d585c90d62544c3a34065985e03ac03288f4822f1a6c47288f1121a0b0c617891501d61a9c1ee83db022e1c7438c8679070e15247bb438791e2243416180eb0d3610a420c801f001a004c00e87792bae1a3427688f9099e3fc208bc8e511e22434161838701d6108421581170ef204c431983a387461db208bc0eb0e621d84488867b066e0ef2032c6a7002600741ec8405080e1fbc93d80650a2a144408b47ef87b21de42eb8404893b10a41ed842107b212748fe81130a451d2e1ed83d902261292364c419001a233c043469b8d361b2413583088e8f16ac48680eb0e622414300864e8d93586c1ec83dd0d364504484890d0d9216cc2d6891106622412364c0610d360f641ee9141122a1b2416788e08d932434215800d0842)) (q (ReplayFast.packedGroup 6 0xc84184805d1f460e5403882d71b710e562f784532156542c2c982fa86430b5c7c38321072a0f566e0944d1f710e567c383db0bde0f541ca83dd289a10f45f78bed1f520f3c22d95f10a6e3ec41fc8fbc872b36fc6dd8d7d273650841ca86452be21e446e28dbd0e3a0e321eac3db06120f547c343db9f0e370c1ecd44d1f750c867d083090b560b5c7c383210bde0f541e683d907b6106403885de883301c46dd43db887a464ca9e8b39166e0f3c6dd43d9887a113c1fc88ef0f3a210c03e845b1b7614dc6e243d5887a42ac2c49609106a20dc3cf884700fa116c6dd85df0a6e488c6e243218b560c821e6c0711af90c8616b8309057a3e1c0198dc31f5a512428088bf0a6e0f5432788972b2e21fc03d879d231620cc453960885af0c847c38419079a003421b807306123e1c14283db07b252ac87785ef0cd22a8c37d856d05ad0f6e1848285173e0134204843707b652ac87787030b060c042af90ab1482386220cc32108323e82213c8451086211c41487952cda0f82210c1710ce110660068309050a10dc0398f87087a01747d194ab21de17bc3348aa30d221bec2b6857b2502106422d842105af0f8c5b68827049a0e34477862d218a0b5a210ce490a62394220cc28521de15b457d43db86120a145cf84371d7a022c0cc82f51e2e27241ab959118fe272a1cec4fd0bc90c861908f87073a0f367dc8c97060f0c1c1f1439d864201cc18482bd1f0e10f41428439073a52ac87785ef0d2215b42c1855f21560f6c1ee83cd08ba55d41ea43dd923e392a1edcfa92aea391a1cec39d1f590f66aba8fba873b0c247c3839d060e3eea1e7c033087a21144218847217a20cc3ca90c3220258242f28055047a0e4c08082570f6e20443eb88850b1a157440794f1095e071a190cf8706123e8c7d083210b560af4142843921de15b41ea83ce879b00340198843108e23bc1c687950846113c48986d100aa09341e643d5806610f41f190e9104e20c441588330f36211cb0485e5293a01521e7c285087243bc2b6805d17d60f8c5ba8e47185632ec7d343a3ade60f821cec439050a022499480271d790c86019883b117e56744228843108e095c414879500a60e7421e88330bca03ec19083a2879b0b5c3af90c487473eac0c482850872505a1cec43d117e210c41985e50066211c3ca805301f62114414883b2b3a0c847d643959086211c41987950b690e3601990bd106654c42509608871716b4b044387904a5b54b384385809a2114421882910660f8cb048407251d0c261848f7686c712dca44430986c6190c1848fa086c7523c7c3430986123dda1a2c28729210d061db82cc86330edc54443099f0e43943ca88470f2620a49a1830906820f8c45f83190ada192c2f7932d1b890d067c3830900e643943c888332c1216243ca8847217a1e4c4148253087a0974ace845b0c96003429483e307c215b4b79847712fa3f0c72885ef08a630e498d433b8c96370c7e18335929a03f2184c3091f0e0cd47bb43378bd20e349ff433584a65674198c6431f410c868d0818886334d0c6e143099f0e3e8c7cd83091eed0c5e12b912c861310f487282530f221e54ace8833108e192cb0495f108b616248de8fa5089e501a183d2a527350bf6a2e95f085f700342f7845300ea10d48fb934a85d7198426442d38dee4cba161c0611a550aee0c5847d14b10a7e0c78916851b307c6f3425f85ce1dea07ec701086a03f44f1842d23910946322920083df068425e80e8829317a487f882f104e1fec40581490ef5041e0668e5a81d302e401393cb02ba2fcc0f792ed020e4e0c17d80e8848b3cfc76f8e6f205a4dbc6f3424186f22762110c9f5134a0db44f3421d8eb60ae210dc33506c622720fbc1eb0d6905862d884f682af055c0b4918282af466c78b4139a35213da098c25304b23fca092cae52c11045e2958c5081d72c6c74140e7887a2914a2783ec81c3210c45f406991f63bca032cfa1023a3bca01bcff102f23cb200fcd171aca34a45908cec803b3a7c0bc8ec480330d1c86d87c8801b00340708065006e23c448680190ea224443448965061e575200cc00d01c20194478894112190036006803707ba0f6c398875d024a006400e8337003e0ba434a89190716039c96b86790d8e1c4446388af01d601a2073c3172bcd007e00680370eba246400e80190e62007c47480e7118e22bc89a93f881cf04941c5801d003200dc398890d11da16cc38893f90caa22ac43d858d268e1d2200fc12506ce23a200ec00d006e1d9c4884019801a00dc3b3891100322424354801d003e049401b83dd07b624e417586d70cf21a444aa401f803a003401b875d0856108408b86351896049200ec00d006e1d7409286a90d2a0f741ed82e90cf21b5c09c86c70e62007445588c50e22246200ec0370d521a541ee83db05d219e437c8125066e1cc4358867f0b4e23e200cc00d006e1d742d580191211004e368868926310036073801f003a003400995d700ca23c420c8087006e24343aa80e12d4604c447482fd181a019c184413180ca23c401b816102ae1a24098416186ce0582098c06511e200dc1ee83db185e19e41b386d711d9039e032803707ba0f6c07388f102621a943448c2f0cf21b5c476836711d20d14897406980d22412098c01f003a003400995d700ca23c415e80371222) (q (ReplayFast.packedGroup 6 0xc82360c43900e617bc1bb844f20791ac635986b11be504362c9810c8d631ac482646b59b622bec52246b18bde049402e8fdf076a1ac420c8e7d0072301c82584fb20a615541e9864b0fe5106621c842b08311ac67ef8125076a101c3588d5521ca094c1c28799148a201c5fa94ff058d1ace09290511bf63f9c62e88450f9a210cb3586b50d663bd235acc5d108a20a41f183e10aba3a12359c43922423d4c919968908a241621c2c8470f2a00cc9ae83848d6315541e991cf076a2b12357c02300764364a6546a7a8ba553a34dc44f2a1643c41bb41e3830a078c259468fa45a3172341c2f50dde0e0a33fc6e500e619fc1cb83431c4a0614259467f830a136425384af06ee113c2598e388cf700e4603843d108a210c41490bd10660f8c1f095a510aa54fa334c4532a1619a2338c64b117d19a60118cc08cab10e4329853918ba211442391ff10521e541f183e121ca15b42ae8ceb030a16ec25384d90dca5452329c273193626f21a1c5c50686492a328c6e50965157662e8843106642f401c8c070f66430c27b855d2a7d18e60d681af290a3d72316c03321ca4e5c762461f8c92521a092c1251f0d00f60d682930c710036006803c8c0300347cb45df801a4bc22ebc00d23e5174e00692ea8ba300348c24105801a041208ac00d0229016e006805a8b77003465545b3801a4e7a287c00d0a1d16c600686688b5f00345c345a9801a4d9229fc00d2af9140600691c088670034369442f801a529a1efc00d29890f360068bd6872f00348734377801a10ca06fc00d01bd00860068020824b049494c83768623190ca4342ff86a60d5c9e68f16858723bc4134241951e3eba0ffc43d2a22464c4f1813388ee14a449441258266000c0928db905862b841e68d288267090400182ff07be07fc58d8653026639320ffc1ff086a10f4a258311067717bc03e87a110560f8c2b682870c390c4619d8f8083ff3adc0ff916c85ff37046da82ff167610f402e890f1b7e370c1a28d7d050e2a8c188864b1b890d160068435195610bc1a242ff9b260bd421e81ab1b3636ec23e9329105e209c41687e910661ef406b800127ee43d411783ed1b7e15b412685890bb20bfc2448a4c84830e5c120812506ee14045708d288a032b840018125079b10f402e807d2326512ca8887a110560f8c97c8d2b18520f341ca8d26893b23bc29b884314890e5e1208377058704945708d29087a0494691818d232604cc2958d2d19ba349491182c286ef000c6dc43118bde10f445f8189108615b498b88ee8483000c143849d062212f405c8197279a2fcc4ca939d06c209044ec865d13920ddcb33912e86233c5c1ab89cb06ca431c40f83970cba276418889cd225e57a224ec003050e0f7c24e80030a0210f47bb8db92536464c722852b163e3e72280cda324f9127621e8dbb1ef23eac94d8e47232643dc6d8856d163e186c8638f172bc6069c52143df80060a1cb5d43d5a9be0f7a198c7fd1081000e24e827f025204940018d1d29d218247c44003886e1ffc6909595272a53a478b81650c12393475d803905ea02b400190f50efa1ef42ba87ab106a2114b5480d684ff3e1c24e83d506621404aca8f1706ae09fc7bb4331893a10dc1ea939502ca565478b81291f46391429f83311efd169e56a93388a7f003401c87ff00e619a429f80ad00061dfc3e887ad22fe4c747bd453f9d623ae4252c2990afd12761ea849d0c12008c9f18fa0893b3e1c7bb849d0662140224ecf871eee12747d185010a7e129224ecfa302523de429f849c8b4b2bb427b45a18a624b448ef845e8aff0d5c339938486630cc44f9455daad20a6c8a188a48a7f14047c3800d08724e7c7cd84410a0657c48de845a8a074cdc42145018252391227fd52d263913ee2f783f889c71bbc29b95a92a79129678b931d087a12bc3d5880f0bd617b43d68837105243ac14c8039094213dca9f86a104f61df41f082e50162435a243c43d090d12860e08116893b3c5c723846d85320d5c2364487a83606241f182c12a0911b6339931c88534b9c95c4129824a10a403082c32556001401593e31a5211b469187ff27fa33d478b8357015a04a2236c1250852018416192ab000a4f8c6949221055a34742f481ad087a114cb2686f31e2e078469284a90a5653c4a3b886d10be142426c870f02ca315c31a44299f4601741ea8429019a0426006959508a6500c01d8023266a028c039866903d60c54194810905f62cb2214cfa307aa10a4066842b801a4cd421c8cab02b24e52214cfa307aa10a47d183d52996008c01d840521b110a602e84190872033220cc00d2996114ca018023266a028c0398a51272a0a240d285ef2a16086413693d30ad246121eec6e106c90f6e254852b09b10f661ab884510861f9440a9543045e0afc1bd43d5824a348217dc00d0bde10e4655845300e619a417d842f0b263c6c9968eb526350f3e0bc9689104e217c190c3e309b215b43728f1a824b182409243098066210c12f8843079e20cc350960885af1aa4b5a4089a55600142298b7501121074a8541259f0e0b5c19083d506420b5c7c3843d024a36e41ec85ef0612470c03e91930f3a42f441988ef2202179422784fd1f610c26a268e4a824b0c8416b83091f0e0f6c1ec90ab0b1204921edcdbf1b864e6c85587910b125902190cfa10b56) (ReplayFast.packedGroup 6 0x132c09283870e521ce499184cb0e521ce438d87ff0e311ce6364853320a91ca621b805d0e721ca43a4874b033212f473f95ef108a20a41f0847725f613d42a987011d051ca602e872924311d2e02e874903d239fc299934f0ada3a0c2f7932d0aa61c441e9882114d91d2636680cc8e8f17bc995473989961b242998e7f0d9a415a1c3c12500e616c439c905d00e616c402e838724311ce603985b10e6f0334741438780e616c426586c91d06320c29e80cd20ca028c5b383868e6b2f94955473386ae27ba397c35725f91ca621b80730b620a1404494e921de5bd4674471b819a3a5a38cc43700e601742d8871902123a4472e8e272bde0ed417a817d108a1f3440a882927820e0c1f08e3b0dca11dcb1c47199a0233ac6b585bb2bde12f44228d150f9a4f02366c5ef05f6114ca8543b18c120ec232ac039272e04743c9879121d2557c4148bad07c10ec6831813380de04cc092806f0072301c1d88701086e4164579943d08ee06641f08f531772209a1d8c1250dea06d601c8c0718a2291407381b5108a210c41490bd10660f841f183b1218504ce83186550d9a0a1409281331aba3a147f3959500ce3d4c82c87158a661fe2099c701086e132c09981a1287a1b24368c53320b11b3621b8a511aba1c0430d856d173e049401990e9023a3bd2099c6cd0f261e54414884707c20f8c0998a448d9b00cc87293971d85195632a86d10d991c461da91868da30a140928d5d0e22154c1e986cb148a21143e686d1076a27f2388c28500ce3a12082c6e52409019e0118073280211443ff803b240e0ad491c83130486041403346cd8caa10dc5288d5c8cab049426586cd09f2195452286f58a7a419a36bc43700e612dc22883768da7183c56d46d19fee34f4aca92331e591a9e3538b888d9b132c36486cb8a7a14cc84246c9806610f45ae80e7148a04744228843108e195441488330f2a4d3c1f085e500aa15e4428468f9fd2094c5c4956d1e2101be09286c90d1e01ba091c6431ba901be03781231be51b2603781231bf11ace38e827b0a4e0d4c08781628247048c092868f0c7119fe93d82188cf70a648764123824a18e4091867b007214e43598c5d18a2039c6038845108606d441490bd10660f84861953f2d621b3233dc43d2b82210c85e95a5218620cc01c889b0a721acc0738817076354fc2b7867e824703ac09141b7887a5972091c125024619ec1d881b70d910ec609283b10d9335c4347c5770d650ec60928539087a00cc62e868f108a210c423884d16ba20cc3ca87e1023a047c08d96090bca0154350824f07621a8487586b584be0cda1d8ce971ff232bc8438453244206b40c296890efa081423483b128b119ee091904c83eb15dc09f8409141d06de62e8843217a430c4199609047a1a8421e85e5108e1e5442291ff281a06d40db8039180e14e4a84939904be095c0fa885c879b02e45f983cc8767113ca8691da874704747b54123887a049431c85392cd631744228843105242f44198123011e00e460387b32186569427b953f035a06dc11e86a10d6a43fc681801f290a35b2091c1250c72317442687e1108620cc42288292cd614e41d1843d21fe0f8423c867b0d9233b422992ab244200ac0d683eb0ef60614b4480ff040a080c3c183b30f86048a364c12518ba10f420386b08cf73174422882921fe35dc62e884510520f8423c843d0d6615bc2bc90ff108e1e5442188330a7200cc5ae96090bca015408d824f0cf612a465f8aed0d8f17b4407467b8cf6228a360d42f03f243e231cc609209d0e8e31c83a28d6b2d741f0825f276255a231ccc5d108620cc85e88451052033421e86b321fe15bc1f086390072301c86195a509ee54fc33fc8a3047a19ee42c88810b1918e6676868f1cbd0e8e1d183210072301c33d863920d652c47f54639948a0c849508c2b1aca3fbc316c3e107c643945d6879087470c8401c8c07087a18e433d8a451ace18b433f87930f2207e441490bd10660e8c874467b908a195441490ff1ac918e61908039180e10f4062867b148a359c33f81f90c7243a42bb906a8cff50bc974857704a63fba190c0cd1d1652cc72c406f864219fc35a812500c253a462e884300de17bc6c28039180e23bc2278df48d6b049433f83210d6a1b04668803318ba210c41996090b1238442f790ab1b12301c477844f1c111b06190867f0d6a10f40928c5d080e1ac466746b58d6a10e414290ef0ada1acc09246b5a0be10f40928c5d080e3574358c8470f2a00cc9ae86b08d672bec62e46b1908a210c414883307c64a3c1f6467f864237cc828904d08720a14a5590ef0d2215b402e85ef00e615ec35a8669889e10cc34d408988720a140448b728cab00cc21e88451086211c41488330f2a0f841f185e52ab64e5c2bc96e08abb359c9f18033000a009c77e9397084e1e4caf7877d20da02b46628f5c88330a4ca924321824a1acc358832118ba21343f0884b100e211441488150a72372c1f183e10aba36142b68dcb030a0ed4ac781ad23ea0a4c14382c710e6186a190c12518ba211441485ef00ba0c8420283e307c23f8c2ae86550cd23a02190c12500ba0c8420c843918ba211441491ff108614e4b3585ef07c60f842b684771e3619fc01c8c0711de15742278fe08643049462e8845105247fc29c85ef080e1b042538539030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35acafb8d00913b007c4578f6d18562272457c01f08724e540b288af26524cdc41348af9d5a0e1c27d841309c63aba456c43d1a2e344448784cd1a29228e01c889e8f6f007c5d28ba90f6d03864518d671aca17bc22784fb1ad2192c47780e09147007c41048a1a9e657c244fcbc7263920ee6b0883b19fd227675593291eb5007e3ff801e913717a489e488d82d621de0d7910306ae21ce39487aa90e306bc1ab816b179521763808a27189d21662fd802919b62bfc68c931d189e16c485e8d1b1a26210c325845890ab2c5c62744cd80f20f9c037801f099a02aa351d6890f21133603c83e700de007c428807907ce01bc60f80ff099a306479144cd803e3b0a07fc033087a439412987930f221e543be941b105220cc12f88470ade0f842f28a452be21a8c07f84cd15d6435a429ccf718323422428cc1f0bf600a421c8cfb265211f4413882d1056441442395f1107651cc002802b010e1dec0b280ad1a32210621c80730bde114c2dd950b094e0ca425f915d261e3c6a41dcc191a2502ae0558ce51cae43943c9882926523882055c1f310760c2445f8a452be214dc2fd91cd0c9e225c42b8ec3265211f44139309106602ac05784952a7d20ee4108cf71a7a4ca46158cbb1a6d208601c931d070e1eac3d690bd0bd617b4414877d106e210c99483e105ce54fcaf88af91119203e4139328901718b4522480987ce10243b3c27304aa26f2385c4532d11045e403957881d718ec3248fee803f03ac00f81170e162c6c3b38e8b0e4e3a223b3c70b022e1d9c39387efa0ee4be465d8c2b20d51d9e385811701d6182483846c1a5f232ec360470b822e007c03c83e708722a8403794e9087a243c7ef46c1887a243c97c81399fd630ac7f84117803e03ac08b813916360f9c09f80e3080a283a0fac90f2a2e397a09cc1f525f220bc413882b0fd220cc423813921b90e363b3812484ff106c20b843d121e4be465d920b2a2e3fd20fac01f022e03ac03c83e700de2a8420e8417025a066c0fa827f0a5214dc1138213079632f213fc12d087a116c6288845035a20a410f90ff1966084a0fac1f51ff243fc1618ffa83eb52cc82e4117803e01e41f38439154201bc1f38439154253a43d9827e803f01e421e83e7022e01bca8b81f5003e01e41f3811700de017409287ef01d610f46b28c9f28be216c32295ef148a41dc83c906b0a52113c38e838d1d160ab40518b67119a1c2a1c6c43d10b62914a2f80330d820e343c892c483eb045c03c83e70f91007e1f381170fde03ac0fa843d00f20f9c03781251012224442d80cd19da007c01c8c071ad9045e3f780eb07ce10243fe811690132024a2f825d0c763fba404c0cd1a6a339c4fc8d64822f045c3f780eb07ce07d483841178fde03ac1f38409022e1ff609f90b0822f066c3f780eb07ce102401381f5133a05e47b480b9183e51948d18e9720fa06b408b47f38c864172316d2750c591fbe07580270fde4f8c329c3e70812194a3f7c07907ce1e5c3e4c06f0f8704943d9c43d0ecf4654448463989f60ca43834503a7ee34d2269d0c121c903ae03c83e70b5601bc2698aa10872107420b86090ece03ac4778843148a413caf8853720ae0fe483244d380f20f9c2d5806f0c1200a426987672246107420b950b269a066c9c880270a063a0c019843d11de1e444138843244e291405485290efa4a5a281c07907ce16ac03786090052134c3b39123083a105ca85934d03364e446768d6511de1f0c4218d6d148a0fe429b8d7889a718243b3807907ce16ac037819b03e61ecc01c912329aa105c20e86390a060c245228529174223bc3c8882700a60f8408c8477044e134c076875f067e4632281d123083a066ca6a8d3b0f8635b428188bf0c960fe46bc47c38336535401384a1022e345c0d680b923451ede98e83870f561eb42f585ed090e20a441b857907c24ee4a9f47b38c1201e41f385ab00de066ca6a87368f33397c8728cec8f1b14ac73f4593889e0ca433487070b2650123c1d37f04da53423b6c0cd19bd1dae0668e568653113c194476989820dda3b3c60920c601e41f385ab0f2e01ba3b2d1cd1d091d8e228899a8ec315541e9875d8e2227f23adc3a928651d360308d848bef1c4452b4329898217dc1bb401f8a7233b4628966b035a007ca428d0286473cb40ca8ecc83cf078426193b7181106d6194832303ce4772037c12500de0ec40da871a8d9318fc6fe434588a617bc1ca8344836b06d436485330e9a37d49508d848e9b17ec58d8ccf011e43fc418879b104e20cc41787fb296610f4019955b00aa179408f811b049e1a8c35a46c9aca229120dacdf7036a14f42998df50d9236146fc84fb1bf91b2603a85b11bf106d602e84cb036a1b243a68d8508a62c6c03085ef068b542c1a2474d99a63324578839506891d2e03a85b116351ce603a85b08e370ec46fd467b80c2372a1d8c06f03de0ec232ac11d1c410e1e33d931c83df04941c3871b0c1207bc39c8039180e415c77794e90caa355a39cc039180e3f8482b81b50bde14f482d932d0ada121a0f7c039180e023c0f7808f10423d3488087ab06ae05ac394c7cd21d62f2a38dc387024a4a8422784b724160f8423b80730b621ffc38d92fb0a5206d238dcf51216e3bca1c3c609070d1c6622784b723b610dc039842f0bee068492c8ca6870f) (ReplayFast.packedGroup 6 0x16b411d8153003a10dc00f86711a0601849ca8e2902ca21da338c01f0ce238a4786939b24421e4c0b58357035a1ca2338d10325161eb2329c5ad050a53a411d85ab07ce10244e745ad8476054c1be86530542440c3d587ad217a20a441b884307c613dc2d688be8ca7054c1be801d0476007c0398339147e08ea2c6c575269d0ce62ba8ecd269e16c476342e78fe215d469e934f0b6234da11dc15303e6194a0a9c3e7024a054c11d801d243a0f9c2d58409033e1cca11dc37d003a007c48f867082a70f9c092823b02a50a860668e5e847705c400e819f243a0f9c203899c82a70f9c0928153003e00741be8ec323ca51ec0028e2925563c320a9c01f003a0df41f381250ce2067c90e843706ae101c0a9823b232e431c4f7415380724ce43d590eb02a508ee763947b1e05054e1ab80392672054c3d682e701621e5441b8055273213dc11d83390d4204843e0887b2272163415085eb04f919c690e8cf728f6340a329c3e700f201ba232c5ab08c916d613989bc86fb0df41f3807927ee0ec21bec43d06fa00740cf84370c86117442288291116194c30384a70dca490c27a437d86fa3d4421e890f0b6a015c00e8671033e0df4014921d003e2e4475482fb0d1d19c62da801d033e0df401491cd16de38ec62782532b3a192c71f45b5803a067c1be8029243a01cc68a8d190d9a21621bec37d003a48742d583e708cb102415e85ab0ecd0df615e837d019a16d21ecc17113490df6232801d033e48741f385b510aa00a40cf921d057a1d24056837d165605c417a8c4f07b219c46bd485588121cce0b8899c8b6b119400e8657015a48741be8ce488cb0af423280cd003a1194014819f243a007c1f385b50d1f00a415e8d0500663c245da948f189e192c34745b5a43a1b3496a840906be1cca232c029003a067c90e801f087a11945b485b51c52389c62787951c5a211c325845c88cb007490e801f10aa11948e68d0490ab47346814465805200740cf921d003e01cc2d8931d0f5a42f43ca884308ca291429890e51a02215468348adaaf20bd41ab8bd31005227642182508f0b00e43c24853815a0d5c3c2c1390f0a104cacc485185ea0d5c2dd8be3094e207c09c89e100560c04a3986610cba1322404c5ab101120ee01981388f9302b41ab8c3705ea1f4c3f487fb2191195e05688a28ca7190c965845c8b6b439466c4465a1ca33fa1c5c4651d5503ae1609508803b01e41f3801d00de0174092801f087a16d432b80eb0f92545c329838b107653a40308e8a907710f400f87c92a2e214441d438b80664e5c08e879121d220cc1c548519aca02246b3483b99ce1fc62ba968c8f93388ca8b8efd01123bea075c0eb0ca701e41f3801d2cc201ba1c0c023070103ae2da807907ce007403785ab003e03ac21c81a5272a194a32bc5b500f20f9c00e806f024a00e460386c10cae3d5c7ae957525423444a7487ee8caf440c60887aa8b6b01e41f3801d0f910e0621c81a5010d0076304801c84030d5c4f84147807210f40a341c7a202430c27b953f072608f408081c70cae1f5a067c43d24dd014e41388332c1200cc418879b00aa08ec029843d0bca03ec415884726d249d4a4c401d8052007410080cf07023d6c2da8e3701123d722dac01f1d4e0bd414284b50b6a0f8406587f08703080482780cf040200740148381107600cc1c0891f050a4f8c002801f0efe2144044947320d92146744952305ea0be44e4483b815a16d614284b507c60f8401984272aea16d45224381a7c600141428439003e0e047119593103e46ea1c0c4b507c615b48778efc819f08047a5801d0402033c1c080ad00661edc1be8feb1cb231cc14988508f6f00cc3bfc4b1027305c405683570efe1f3c91e40cf8d820e0406780ad0066109c522870b24ea04e2385c03307c20f8c2dac77d0b4d033e05680e1197607041f080cf2a99080600e8033087a080415e85b5265211f441388311056533c419879b108e0fb41f5805326d2015452295f101f608eca4d45b5809a007c1f3840714163bca2d3c7ab106a5bca100c01d04023064026801f1d863bcc12e84cd1de10806019804d087a0804994847d104e20c4a6788330f3616d402a833d099a033471e8b7f1e550cf61298f288403013400f843d1d3e3aac12e84cd115d007600f83e7003a08046aa94e9209d0806244820129d20cf2100c407141211f467d40e18072169a00ec0e110a63c8c00f8b3d04024e0400e8e591d8a00e4056930684033f7c76195cf0a563f82070c01f087a0384100846d27021c2c7538e372bb60f8401c9285104d1c2e00f846d2702227471a446d9e963a94994882b17063d32100c201270211b438580ad114639f2385c01f0f6e388a236cc192702007c2368e20840300a41008381015a228c73e803b004610f4638890f209a41445ca8be301460c546544381803e3bb2100cc19003e08047108eef2be2210c3858ef48403128477740e1915a0e040708ce5019a10e4a398005010e05941008d54870322b400f838119ca20ec2508d54803b3064257801f1d96386c00e84e31d9a13ec7f44853803e214c69a485186ae2fa2100c0cd003e10f4428890f04023402457c90f1d510e060668439003e22b44578cfd05ea05c46b084b106ae359c87a923d0b7615b43e9951510321b941c048af819a007c21e8851121e)) (q (ReplayFast.packedGroup 6 0x174029801d033212f4055966300a601e41f3806f1652038c3258e8681c7523c67240ab80ba52cc741409580ae339202ec053003e01cc03c83e700ba17ec09e80ab012a4874092815f02650256055813d00a600740cc805d0bf6007c039807907ce025409280f5026502561f38053003a0174055813d033212f45948fe9012a3fdc0cc80e2812b02ac0478053003a12f421b807307ce13e4298845506ee178c5228039087a211442190bd1066025462d953e815704f4029805d003e01cc03c83e701564874092806f02bf28fc19c40ab827a014c00e819900ba007c039807907ce02ac092806f01eb16ac19c840902fa2672055c05d003a014c21b85b3027a066401c84bd087a2ca47f480ab0c8a057c45f40ab80a600740cc805d097a2ca40f984370b6604f40a0843d03ea0c8452280ab01e90c860298199097a2ca47f48531148907d601c815f908642f44198095012e13dc0d682930b12057c89d8630827b04f4029801d0332017425e83e700f201bc594921d13e6192c8e68d5e82a71ec414c8b1480bb054c7f2805300ba48741f38079027a01ba0a9c05300ba48740a9405d80ba07d4b3195751a7507d602e8053003a066425e9167035a057400493fc815711dc956405d83ea3f941f3807900de0074029843700e647346bb805d015635b2184c62d28f907d64fc8fe707ce01e4037801d00a610dc039805d1fc232ec87f40f581ea209c1f040e39612151c0e894c7021e2eca055c43d1ab6439412987910f2a4ba4419884719690176584842f0a8e074408791a680a7014c05580e303ea0174a7480610e4e3a2a02ec1f501c616ac0558053003a0f9c1848c1f024a0174204832101121572190c5ab0ff90c2648f8ce683eb038c0558053003a07d418480cd08563fc4b3180e286130f9c00e80530156038c0fa8c1f024a16ac00f827319360c2476287f11a690c262d583e7051710243248a9083eb598c72c40e38156014c00e807907ce01bc60f819101c64e443048e8a81c7007403c83e700de307c055805301c6339c59a832081c7014c00e807907ce01bc60f80ab1cb2007c02b8e22815710f41f381f5071a07d42d580ab00a6007400f8c1f03224e4409f80e30e4e268c0c58e2883eb02ac029801d00f20f9c0378c1f03224e440dbc6091d0502ae029801d087a0f9c0db80ab071a10f460f8b3503e902ae00e843d07ce02ac60f838c81571c9c00e843d0156243c21c8cdf1cc216cc18441b780a6007403c83e700de307c0db8b351d06007403c83e700de307ca598e56836f007403c83e700de307c029801f036e0a2c2668e5d1c4e33ac1bed329254a4392145c79927d238a20dbc5fb2966386c0db93290c7e20ac1458fe9108e2f54af8810686134e6c3ca825d108e57c472d40ab9cbe09746764053803e01e41f38053024a01bc05587b30fde0c2436094e91dfa1fc46b3430980f20f9c029806f015604943d987ef087200e400e801f0d8216cca748c071df21fc46b0427f85ea09fa161caa504b2434213fc84510861f944198161845e058406d40e19e1a53a468240ab80f20f9c029808d8e4e01ba029c01d003e06440299391011a16ac09f87270fde02ac78685750316268a055c01d0322014c9c8808d0e4e007c3f785ab027e4be42ba882b25ca268c423864503160382046c0ab003a06440299391209e02ac00e819100a64e440f98141003e3bcc0469328815700740f9814121fe02364138cbb01e9014e304808d2aea0234029801d003e04f40558d3c81eb42f441981c6811b0234029827f1ffa03d47f8427fa39a0232055cb03166a105c20d82c2811b014c00e801f011a35dc786907716064ca420b841b1976482c841408d811e007400f8b350156359a029c0532aea0232128c64928410236029801d011a04f469d827f1605023600e84390b662cd409e92f51a6d014e04691cd011a07cc00f843d04a23b2c7f783092652117422d95f10a6e014a128c08d0072007400f843d087216cc07a8feb1d8a109c65d845b07c20f8c128870a81eb0134047801f0155023600f808d082e106c21c80f505873b2c7f793291976482c7fa40f5803a023421c841d082e007c21e84ff0c9623bc41388432cd2038677d8f0f2be22f54781408d803a2c0c0468d391a6a133469d408d811a002400f801d160603d42f7819101c252ac30e939d0ada108c16183e2811b0074581819101c2023207ac8211ac9038604780e1003e0a240558b1911464c741c382f5015e1eac3d685ed090e1f9441b85790b4a08ba070c01f19fa02ac681401d8c1216b407a80e1003a007c1f386530ce251ec1be83b1024919c675582592ada4e6a329c5ad01c2007403c83e700de51ec7a843b18fe23ab21bec437050a43bc2b6830684a32eb406587912ab503d62d680f529d203847a840f5803a0df4070825107ce01e41d885ad086e007c68b82851a3233cc87794ab15461a4468d83010c8a03d22d6c37d01c23c8a128d21d033e34249c88d16847707cc03c83e728c60ec20a9c07907ce1c9c1d840e18c120df40a9865301c20134446931e82cf1eac3e690eb10e1038633886530476054c07087f11aed038600e81530476194c33880e102ce16b43f880ad19da4aac910802b035a1cba070c167015a440c90980e10f5a42f46b68837108654fc1288d7709220d8c6bc46718ca6) (q (ReplayFast.packedGroup 6 0x7ec0fa823b05ae57c429588451086211c0738b5d105220cc3ca83e30bca01544538493062d07ee02980fb185e00740fd826d003a014c07d83e700de08ec61781ff044e14c45228845105243fc70a8b5926990b5e6178b4f269a3812136c3951bf508ee6178b53269a382a113cc2f1c2e2d8c9a641ff80a60f9c07d806f185e00741e5854b2d464d346fd41fb81f607d20a6c01d01f637da00fc0fb003e0f9c07d806f00a607ec0a68061003a36146fc81ff1be637ec2f784fb089e12746fe41ff803a01846c284351bf617bc22785b30b622e846d490a3231107ee0a68061003a36146fc8df50072089c65d83e107c611dc2b687c71bfa14c45228c51108a06b40e0877d1b5202a4a73414d80c243fc00e8d851bf632ec9508df481f703ec49880fb00fa014c03882d925322bbc00e87a10f3e20ac42283e3148a57bc2b6853d029a35846b28d67244635a20a6c14d1ae235cc1738d74829b023c15e8c2f263e0d146ae40fb87ce04940a6807d15ca10f401983eb0f3a1e843cf879510562114871955b07c20f8c12b80fb2476118c2bc966d2e0905360298071011e0af499d805300e22bbc6178b17269a3572081c19d042644a207fc2ad05ae4d32029c0ff00a65c0c07f8fe301fe040c0fd814d2a2201f43ce87a10f3e1e54415884507c63f7c91d8d3283f75c0c08180ff03f60f9c09281ff05b23f7a0ffc43d03fe1c044d88fe883f7040c07f81fb07ea4e047f9823b1fda4cfcaf88ec9108a1e7c41494cd07c22f04794423b887a07fc380884f1fd107ee0a68e571fbe4e0421e8fe103df14ac8c9414d980a00747f383451cad040e94c80ff2e060a8207fc103003a37dc08183b10c9605340fd83e700de007407f8ccf087a0c2487240ff803a07bc11d8cd701fe381a11dc01d087a0ce46c2823b0f221e54419884704da57c466783211be909b600e8df2847700748728cce83df52cc014801d07ce08ec6c68b6119aa385c62790e503de0e140b2819d03261e4c2488a451b3e36cc3e691b7015a382c27e93be83f752cc00e83e71c1e334c1888385101505361d894b307ce040c037801d07da37dc325801d029a07ec19c85ef044e37d41fc8dfc844f007465d8df307c24ca425084771b3246c46d441fb8c96053400e8435067207ec1f1856d2bf907ee21a864b296600a400e8827197630ac85e8b531c1a430c6278747058206742b681fb1b390536a598029003a10c46fd85ef044e21143e690eb1bfa361401d938108a622f4051950b187a47bc88c8c49035a0a4c136827d29a2104c491846d029a02b46cc42278bde007452285291b0a4e04229815501462f8ca858c3d2176312413683c929a206a411344319bf608ee11d8d8487db00746fc40bb86c620940ce80bb03aa47f21f4c54d14390ec600e828713ad0c460668d8a8207040c9a183b107ce0c4409282d91aa90c4621e9703020601f4a43864b232614a43cf88450f3a20cc9a183b1062257c46ae8ce51abe355c0ec82f10e3a16249e8852086234d0c6aa4103876210f4188802907ce01f43ce87a12326521cb8190b9106620ac325873702060fa4092853920990fa6a8884772e0610f48c983e707d217bc1f6803b08a6028c5f1950b2176101457a843087db14a421e8e891d364ca42958e271d2246c4227871d1c76119431743e99d3241cc9c0852b20fd040e21e83112e0601f43cf884523265444a43864b0e6e024487b85790ade1e7441990b90f4a1fec01483e708aa049429c95ef1b6241448298c6f089e1c74055931b0526162413e83ed07d2550c367810321a911562b69703087a464c22a848702aa4e0474344878bde10f48c98529090e00ec22988bd01464464a858c4904da1aec1e49240890f10f48c98529087a39f43c6844f0e3a2f5498d8e3508cb16241f683e900021244a7d81ad0a411156742938120a214ac82c43b1887a0c44a43970321ee192c39b801d0ada10d421e91930a5203f4afe9066871b1bdc3b84339803a37ea190c48d2ae50b9e2f7932c847717ec014834483eb00746c241ef887a439497b85e482bf12445a4413da31e57c2036c24d058a56ac03641338c96585207ac44f007242f4419809722020a4c0d68633257a4a32055c5ef11710236325853715b1017696e88b880a700746e5403d807242f44198097007a440200fcccf003b0174029843701ea4e540468133003a4e3c6bb401d827a04cc1f3807901ea02ac037801d024a014c00f843d0fe2216c71595ef17ca3314782413d82660f9c03c80f5015601bc0298437272a55d46ae41338266014c21b805d01ea0f9c03c80ab00de007439a808d272a331c48f8cec82670f9c03c80f5015601bc092801d00ba014c21b93950b561024046801f198e04fcaba85751a0605f452d40f580a6066400e408d80f20f9c04680ab80a6007c00e8095a3ca002421b84bd25c50176029801d2b2a03d404a8053003a007c039807907ce02ac02e8c1f024a1c6c173833880bb03d404a805d1cc103d600e80532b2a025402e8053003a12f421b80f50157025402e83e70eda0a84055823b024902ae02e80950156007207ac5bb1cad02ae60f8e56812b014c00e95950156017400e807907ce0254404871a812b007c60f80951c55038e0cc84bd086e13cc30791b3273902ae029801d2b2a014c00e83e70156307c23281ee8157) (ReplayFast.packedGroup 6 0x33349f58db683c717bc00e84fb0a8213fc72a8d831c8610e42d98e7305ea0ed498181e310ce1b943f48f1b0ada036a27fc01d09fd15060658b351b0513fe2158de689f7387c2158d9683cf079c27bc01d205512b600e8fd9273634c2236d4cd28fe3c5a13cc2790b0e08ba18bc8931e2d0b5e01c835c83cf079c04782d7062e12740384317862e0b5c0f3801d08da37b40398439050a1e5c87794ab1f264b4c2b686910c7213ea236c31703ce12b42368797003a13da214c357038210a2236c3e7095a102418b82d703ce023c2f7801d08da01cc21c828525a643bca55856d0d2218e40f484fb1f223c5c8638a6889f750b4266c039003a4e9c8818f4288db00e400e8ccd1b6e11b45088791104e2f22256c31705ae079c01c85ef003a53a42568db725f2209c85e88ef2202108c22781ad1bd64b0c99c8da6895b53a42f7862108db00e400e90bd11de4e9c2278dea862f0b5c0f3808f062e01c49bd831682c30bd40b0431785ae079c2f7801d08da0c5c7728ded08fa0fb4142844f22122b9c9c8903f0ada1b940b284a907a90c5e25685ef003a13341f6818b09ee0a149c88ae703221b9418b44f7aaea3332256c5ef003a133499483ed1062113c25693ed27f6353a266d57519f111b600e94e91bcd0b5e0f3846d003a3f6416b95751a610b5e00e846d1fb2079c16b84cd26f60c42266c039003a10e45508f7525f2209c85e93a722063f5c2d98f2089270d5c1f7c1af08510b5e00e846d09263b04188843918323c8458185b31eea4fec7eb41e78bf60b5c236801d099a3f6473a845300c242ac6a885890066063403d87a50f3a1fec419957307de10442218491207e079cad78f44899b17ec24e82d6895b1e6c9cd8d1e89430934852449d831a581a24ac01d267e3b7a249c01d267e3b02246c7d10f5e440a243d02d155a4dd2239c01d1dbd11b600e8469a7ee40ba18bc01d07da0c5c227930482a7054cac54467830651fc3d287a3100e1f7c1ddc3bb05964f14102446598ce1152231c4c90ad211cc010429f835a0a7a22ac66d099219842c143f980ee02e401043ed91de203a1f5c25503160fac1db921b0d050c365ab863285af0c3474183f907da10e42f782850c3a15b4a74830d05ad10c678d82eb88660bac38343f9861a3a0418693f71cad0fd600e8e6e86934ca441691050f7a209c85c847d27f60d2473985b31c650fb61868d84870b14bc3fc430d861a0e121f5c64706810e1600e9030861b0c341c243b18b6e16fc2de4385803a0c441c2815b04e60f9c1cec40913790e1635783e708090ce638892371ee90c2600e83088643270c4e085b913890c7e00e8fd91aa23b947c98f4504a600cc08e8307815a2b8c02841df881216d40adc3071aa24fdc69840c388a601d401d94cb23da008c9ca82af02b206949c081d30ad2008423980c2802316cc39581df184a00440ad431788fa537c9944311803a379a186c061003a30bc04483099bda247c666430784a609647ec42d984a6285a16bc01d1cea0c1c67142c9a6a20f8a13fce7527ee3952136c31f224a456212ecec127ea3dd211dcee527ea3e4a04fc2ad013d07fe3cf94cc83f7192c83a41f59a6a19246b1403d885a00f20e3c18302f63bf20a3c64920bd02ee09680ba828b1014583410183b60f2cb518363104a59c40ea86bb054e2c9c2cc90a681cf0b9c7f440558f2a4932029c4af24e5007e2f98768803b051c00f805527361e44080843d0f2a211c029801d08b614a40a280e71be9051e00f805527361e44080843d0f2a211c0fd845a820304040a2801f00aa4e6c21e8791106655cc2c4946300a600746fc90ab1b09040602a801f00a6007412e8dca819f12b4363405580a600746678101019e014c00f801d028e05142f781c71bea13ec2278dfd11de01520e3c0cf028a17bc0a380390202014c00f801d07ce57c46038843024a42f4419910121864ce427b81ad0526162431984231b524b0c13f8d98828f014c00e874d028e040400f83e70f86014c00f801d2cc635fc9c08dce828f040400f852b028d0406029801d0202333a0a3d37d25f10406067814707ce0404092803900a600746fd8c0703e9040600f81c7028e19140f98039087a4be4413882b197642f44198847220254fc22d81010a8221d442b849508d21dea0fac5ef00a6007c00e8df509f6113c6fe88ef1139071eb30801e829b0d5c495414780a600743a68053003e00740a281470c92372a0a3c053003e007445f884b100e36146e5803b08a6095488c829305910516029833881f733540308d8c819f014c00e8df90e4e007a065c1cd29c101be0308e8480ab210c8d54053a6f6007e0a6801f009a0f9c07d806f00a6007421e80550196033c0a28339080e13ec3588a452bba37ca0a2c05301f60f9c037801f00aa032c02683e7080e00746fd88f30b61032e0f9801d019e032c6fc40f78d9237e2073c44f1865033e00e81f5288a37ea02ac01d01f60f9c03781f3003e039c02a8df48197015487f8827217a20cc88081c7019e05140a34055806610f465d83e3019642f4419825f03f6430c8809573148a07140e186a1047a211c3ca8055114a095c18640cb99760f8c1f0868700661e44421955b00aa2914af882570b4e1df407b80cb08ce5c120fdd0bd10660e7488040e7803e00cc1f380fb00de07cc029801d087a)))) (q (q (ReplayFast.packedGroup 6 0x5d404087a50f3a1fec85c80f51c3e02b41ab8b1d02a103d622280f4819f007402a80cf248e078c0bf8deb1b6e48cc3e883090f5e01848818d8282ff0f9c02a8c2f086a00742f7816f05f60ab422990ab00c216eca859433214605fc270861904da4494192831303ed0bee7218e732a4248ca0f1c01d019e491c02a8c2f072a078c6f58d831b6e123491941e3803a05bc72181e31ce505be00e816f27463e420bfc40906ae294a067c01d00aa0f9c0bf82951e7e00740678d831cea0a5e0ba9606819f00746f3801d02ea05bc81640a7803a033c00e8039014e00e400e817502de224c771429580ea0ab422990ab01462f8ca19912505ce14fa0bfcc2f02fd09160388d8282ff01541ca85ab00e20c420b7d111257d0416040879d21720912067cd831ce6387c258816e814f37ac3bf8d9680af05e46d34055803a3f4c02a8057014e10e4039817f09ee17bc082844f06520e5c1bb84a706ca1e5c00e83e7080e033c1da8d4b1e7e094c1ab8a8122662af2082c05500ae029c21c9121020a015402b8797014d033e00e8d1f1e2e033c87283570822277c3c9410580aa13dc0bf80a7003a17bc93b82951a9e3e447a1803304a643941da82c90f2615b440a81051e350a56221801d019e0a5412990e528361e4c2b691ff0ca23c6a14ac3851a19033e00e8d1f17c22f7c78b803304a64394a0d83570f261e44aa185790ade1f943be80cf052e0a5411780b301621964179881085d305e401c8445085105fe00e8fd300aa079c02b85ef014e10e4550817f085606542d987c501d2131c262950d22ba3c6c96f834282ff015402b80a708722a84039802503ce13dc00e85ef24ee05fc227950b05d239bc01d9403014619bc177c5010cfd0ba600e82e91e7e00e4222849282ff007402a8057014e10e4550927709ee153c0bf902d003a0ba41da852f05de114c8f694031b5627f2177c3851c650ba600e8f8c82cf4b243ee40a7814e0c4204dc5ef06ee118c36a86db0c3217243174055886a026c02a84bd0b760fd202ac09b014e007402a8c051b92395436681091fb2056c25687930fca437202ac5ef086a029c04d816706fa01cc217801d205a0f9c00e8167014e026c1be843507ea0ef423982530b7612ec1b280550342009c17486cd04e60bec79f42e985de0ba418e830f1a1d0bee36683e703bf0d5c1f6405587ce00740b380a701360df42f7843500e610bc1c38055178a2f0c17d81de80ab0f9c00e8167014e026c1be85ef086a01cc217838708e600cc2dd84a702723acc5cd8b9d24660bec3e78055063d11ce21a85bb09760d945888b0f1a1a0bec1ab827302b60fb62048a80870f338c7198e73006612c43ff8386877b1e5c0ef85ff0d990e1e09c8e1e86fb00746c18b47068a0c220b3c09b014e00741888e6f0213008c90e807300761404084409b803a3f4c05381670622066404d435d835a0d4cb174167886a029c00e85ef02ce0c44039842f205a12941ae4167803a059c14c857f1e7d059e00e80a7062217bc21a8073085e48747a18f9102ce133204dc03906fa44043d582990efa026c054947886fb00e40d6911b0152227a1aec039003a134c68640ef837203ba146c18702ea3a8a12ec56d05cd03261438aa2814f0324053807d0f4220ac1f1856d086a01e4afe41fd8aa627f20f1d54b22e648ca064c01d01923f4a0b7c35702dd032600e807d0f421e548728d4a814f00747e980a70191063e2f796ee82ff121c7c641738172063c9b940c980fa1e7485e801d263a39ba053c1e700ae13dc0128075007614042f784532a161e0c22980750bde00747c680c90c66029c9ef81ad004202a405c8c951e7d03260c1801d00fa1e8c88287a50ff601d403c8293055e09ec1a991bf1e7e02e43ea8021205a158c25986e5050e186a063c2532b16430406487ac80af0074815849500ae13da057c3290d35015e02b80af0622031c0bf40c981920142063c5ef003a11f40f18d3126520fb44138831089e4c2485e88330f363f5c8808173018e4e620f1c5ef003a07f41be8d0d095e078a0fec4390bde00742d9837d1a9e12a40f1cb2508fa47fc41492b10ada3c6c372818b09b505fe00e8ec1239a33e2057c05703ce0c44239801d015e00e40bf835d1e4105fe32b8153803a3cfa06bc47d295643bc372856d26bd02be00e818b087216cc59a803908fa02bc7ba93e11fad02be59a84390b6617ec23e818b007216ac00e80af27c23e32057c18b0072111400e8c5f18c23e441da958b070e17ac2f680d702a61eac209853b0c9a47fc3be889709b602bc378881c82e712a4a6d84fd2a7d035e01c84452b160e1c3d5841303f9015e00e80d71faa3b846f48e710186015c6a640d782fe035c18881e3003a05cc72a837d19c505ce21c81e7003a05cc12e837d0779097600e88511a1905ce00e817306fa09720b9c47d161e343468f8173015a31046a7884110be42e461b41e3803a3b0470f8cf91d46114c35190e481af05fc00e81e3062210e423e939502ca030c71982f5015a035c9c58c36818710e406185ba83c717bc70f8d9700ea114c21c80c306ed05fe00e81e308e60a340bf8c1f1cdd05fe00e8e6f087216cc0f385ef08a616eca8584c5098e00740bf8f7506fa347a0bfc01d02fe4fac6988b0f1a9e45749818f1b10ce1b9440c963c851b00746c1828d003a) (ReplayFast.packedGroup 6 0x79a042c18f03c60214a5f8e7d093a3a02042d4bf008209140428173209a09b61128a3282e709b47f1808d20c102160b98279209a02147764279831a01ec3d087a30f3e20ac882884525f2555c8304245a97e2f541228279209a110430f8fde84f31104a5f826d03de4152136d33f162611044878ec2848b2f54a5f804102e601f43d0882b048a09269bd904c848b4be47788fb720a90896324934083ff19242e141e3831e52fc02081e3093e498a0f1cdf7147e36620b9c025025a02f40b9418f83c600cc0c78dd903ef10d419d41e7888214c48889460829b0a1c40f814c83c705fc019818f03c6376401990070066399403e879d0b56013401985ef1f8e02340c68b2303ce3cc488890092bea22e20f3cbd502dd078e01981e31bae4dec80041e38066063c0f180330345078e6c08ddf1b8e06f6220890e831f00cc0de818f0d521a9462183b1214906f601985ab15de37620c7cc2f006610140c781a380fa1e8441592f92015063e6ef857521ea506c17a824d1b2a4a549d9417f80663ffa0b7c07d0f3e2114af8900882c310fc2208e6882a70aac38f83c119250546296866a8243152422785ef11721c7498d8249044a0aca081d0a51fb104062f7844f077e0dda06bc12d004a084c10f85d10eb64cc2042c5750109033e20b8423273a1862058c03b004a0bba054c435097a16ea053cc191c4101567178e591832386a028c02500ea114c01d91ef2a16140497f94d08073062c1db86ef242e206c341403380aa01441428439185e0224a748073003a17bc01981e728f62e7c2178cc70072338c7398e1f0f6e38ca01cc01d007202a2019c0a700aa30bc0288089003a02c47218439050a52ac03990ef0d2217bc2bd86691ce600cc73881850a5e12a44324033803a015402894e9185e0224671803308720a14a55807321de1a442f7857b0cd239cc5cf8cc71c3e1dfc71940a781ae014402a8285019e0074a7483e7080e029c96984892a0e2aa207acf8f206e0e8c77040a780a210e402a8285295601cc8778691185e17bc2bd86690ada50b405340d7819e007401c80510872015414294ab00e643bc3488c2f0bde15ec33494e92722448c0c880f50202015402893910322059421c9123050a52ac03990ef0d2230bc2f7857b0cd215b400e82c901ae0934a364101820240da06bc5ef260a035c775886482033b842108f4081eb00746868d4d05ae33e2067c01d0072014421c8055050a52ac03990ef0d2230bc2f7857b0cd253a4a3d8b9f198e02a605387ab0f5a1f343ca80a926924e5c77192331d4502a678b8d1f1f22108475940a7a20203bc00e84cd1f21014618880a7003a033cb1180a903ce16ac0288055048a42ac03080ad0b1202043ce8833205a110cab98d4a815b0ab40f080ac819f02a405381e70163007402a8c2f0bde02cc73740a9814e02a2056c44f098650cc89f919e8153015405681e6814f00746f3805100ee17bc21a84bd0b7610bc00e80a70162033c0548e6e819f12f40b2962507424f345f98c6706c102a695f8039003a42f44199101019e06b48f880a901021e943f48160819f3e4c9d3903e816316ac21a8051097a16ec038805481533acc9d38ee2814f10d402884bd0b760fd4a818039217a44040d694e701521dea028c153003a01540678051034e49dc053844f016237a46db835701ea360c15694332146266207ac44500720fba058c0a7089e033c00e8051034e49dc8df829301e9029e0678051034e00742f780a71bd637a46db844309620d5c297923303661f4c3e887cd0ff61ebc436827b220214241498d830e1e114c31a40a7803a49dc02a816f02020bea028c0a700aa033c0f38c2f0bde02cc0288311089e13e42f78055185e079c05981f3003a05d40818e71095e01f41ab91bf0f4a1e743d182930ff642e44199105117218cca0c8bcb186e39ec2c48393000202c437783f10392136426d87d710ae23fa081c18f257d014600e80511bd637a41748d8280a3031405680508167114ca85934c80a305d40f982bd003a39cc7388b7916f6110c0ff807d06ae46fc3c987a50f3a1e8c14987e90ff6206485c9311220a2f2c61b85eb0bda5c641c981bd000202cc73d82792d960bdc1798ce3107a0a8c3c5824f02420142056c08f228d029e02a80cf003a029c6cb80ad1bd20184257883b1999029e06780551246029c0a8844f03520074040879d217a42e40bf8103055a03d20bfc01d0072440c18b8eb282a3007402a9445015a02043ce90b9031e040e73889fb1c3d029e0678923035201540538101855a114c07ad43321460d5c4cc40cf803a01542f78435019e113c217950b00ea03d408081511b060c24081888d1b6d05462f78435085e01d42278175003a02043ce88ef02fd040607a85ef086a033c2178075089e0154a85801d0202360c1ab8151248e36dc0d78873220505461f3810303b6101c40f8942820316ac2f78435085e01d402a801d02ea02043ce818f048903d62f78435019e10bc03a801d020202b40ba80f502a102b66cb8d83015a0d5c3c240f5885e01d400e817501021e7407a817fac0e39d2080c5ef086a033c217801d0202491c0a8c1a311a504062f78435019e10bc03a801d00aa30bc0ed8547103e04040a88d971b0637c40b882f506ae03d44a3894510261d541bd41518bde10d42178075003a)) (q (ReplayFast.packedGroup 6 0x4be4481882f18ce1fec1b2835704f6251c1498645015637120d1c00d00364e1ca5f800703d2068c0d58e09094614cc4d9855304ba4d3a0d5c007001a52fc00d938703d2068c2ba92f9269e20bc41380d71b59068e78b8dbf1b7a15d407792f9105e209c41587e90ff642e442382771b8a0b9c3808c6706ca0d5c535823306f22f2a00dc00d297e006c0d181ab03c64dec74441e3a8fe1e849868e808357006c6c241a38036001c722401b801a52fc00d81a3049237ca0d1d6e90345069e0c09606834745ac42288290bb905ce9ef840080370034a5f800700363ea49bd8dba82a736f46df810ba55e4be200dcdb9093a3e7a006c17f00663994003800d29d2006c0a9817300e616c40928033201214cc09280330372042c0d1816b1e61068e0dc922f0fb6063e85e82992a35042e03985b1024a10e401987ff033212f4085817d1da1042e085922f05ce1c043ee856d09ea20a41f24173801a53a405a4153824a10e403985fb005200cc2f78fc702a6113c194950b06ee12fc8ae8f1b0b261bf426f876082a7401c8048299030a06e40a990091f8e06e4299922e829b14f42999020801b00cc003801b0b56003414388df02e605347324173824a00cc2f7843526da16c41e984df0e2207f20a6c033024a0a1c80385390ec227440b99191076a0a4c0a6400d8066001c00d8e65057a00cc09285ab009a17bc0068435031e068c0b2816b030205f46d28d95072e12f405c939d16e1068e21a81a30b66376403d87a50f3a035c79841a389be376403d87a3201240443ef81b9077258a20c7c43505ce1c042b692e1034606040c741a38882063c048807b0f4a1e743d18c3520121fa485e87df037208c4ad2951b066614ccb14418fa69e3772006c033024a09ac15e85ab0bde401c29c8185001a05cc2aa818f14ea291c0d383971bb24044a3f86ef07721e9455b88190c2255145594173830a14e422085fb0e6205cc1498c31186a376498a960328fe104c32787a5220e22543fd847b08f20d62006c1250066401c0c2800d004a06ac768848908fa267a0b9c185088217ec39880ab186230d48048dd90fee580c59886850dd22b7432784790bd620e2006c033024a17ec0148539030a05cc20b8617001a155451086ef202100362f7950b04d600cc2fd800d2322153c15582d10e3a4c6c3b8924f0b964a420b9c125030a14e401985fb005217bc0b985551342069c1cb818fa01237640d8901082e70af42d580330bf61cc400691910a9e0aac27c85b30e3a069c40f89a513522664327889907210036398826b057a16ac50e89a1137e193c0d3889710fe083c50d86a90b324f7c006888705ba18ac92982a682a74ebca8d414d850e271c8a589cc824354cc97c410585ce408a05ac0331f8d006e00d8007006602d47318fc520023e141da825505320b1c40188010f3e1f343f290eb217a21c413d827d1e5e0d4c208822f00fa026417a8dd7035a58ac76740b580663994019801b020a001c09280b5201601cc220814d0b6204820a6cfc70c92095422095791006201c3e690eb109657044388f3282573f245908f1e816b00cc00d8105000e049414380b515460f4c38889cc820b00cc2f7810508720e5c0b08007003639942f78439072e00cc8058125006604867e390090c92095414c930a82170f4c2a985f6820b006c1438405139d02d60928dd900fa399405a900681af1fec85c8870816b11043ce90b9217a02d4798401ba9d200cc0d18dd8800f001c21c8023272a0594550921d166a53a4039801b297e035c082902b1fa6042c76f83eb2069042e7728f45208a0bd41db8567053239d2082c073091204140858e7d037a4132085c10b06520d9409080a7814e38d2090c441121e3bc47a7847d0401042e0aa854d021639fc74380391c41042e220890f140a284a082cb3d1fd20f8441687bd220a137479292791d89035e2f792a3297e112c02080c9097e1524055871d0242436498d820b02161482064c5ef2546112c23286190dee02de23184c908de28a200dc00708722a8490e8b3529d200cc7e38489200e3cc476880158f922b32003c18f01ae4e1c00a94bf000e379c064801b1cea3d140ba92030f3a444405b903e80373f4c81a8f3f02ea191c1db82552ba5001e00a818f01ae4e1c617801b000e379c146810481af00540c794bf0082379c81782790aea40ac9c68ede810b15d457d8276802b00540c794bf03c64dec7404015831e021400a80c9270e52fc026803301ae09b409590550b62076c40f828712560d5c7a7412b9fc62c8c7a7864b02e5035e6fb8441044a196a05bc5b103b6053200ac18f0bf600a40428007003611049c394bf016e2b846fb857525f2062441786450fd2035a003c44b008217bc2d881db002a001c00b8153025607540244153817a542c80296f1054e092a05bc2e70a961c041e580b70ef20c5434586c281af036c6d040b785ce152c38083cb02a61de40f8868b0b024b1a00dc44b0bde542c0208025025a067493180bd04c24dcc00a801b016e035a042c1e3031e02140f394bf1d020b2414b8e3685930634a5f96071d01079ea5f804d0066079c1248441048a3f8c7a7807d011a06343ce8b2322224154151d5f5015509162ba8a5e83cf52fc0f3904d0082091413cc4a124c509161d5960683cf063403d87a110564be4577417382ea) (q (ReplayFast.packedGroup 6 0x51fc0c187a30f3e4414422955682af515c058412b887e07ba003c00700564aaa04dc0330136376403e87a10f2a000c0198d3f16fe3992090c29302424022084d01b0156408a061c2fd16fd026e0199007000600cc6ec809b018602440388d2f1ca62ff478f812b2505035e86694cc818702c40198afd1cc902c60198d3e813700cc04d80b11ca63f247e596e9267e0494a328ebe816300cc058803300e24be42ba882b26f2211c0c191ab024a030caba8e6917aa39b2061cd4317aa352204dc091028200cc04d8d2f1ca63f245fe8018813700cc04d80b19a8212ac733409b821601c2028c1c10a56519a00dc42708b50066016852b2be2519c4228847084e070c0e288290f2a0f84a84847904ae093ca2d400785fa43f2001c033000e0184001801900f204244c080c30036114ca0194cb055e11a403c898100c2300410c824d0205006604d800700060064028807d0f4a1fa4a5f90df205d026e0018de680a301847e94019800605fa006d29d28fd000e2fd8029000e00ec03084530066003421c842b02124e5499a94cb280616ec0618165035a0a4c15791712246006c02880032c26086428c824d0802162400c8f9f1e9e41348fc8539035500662ba81fe8007000c9fb801880a301847f1806125f220bc41387e921720144b098219049a4372028cfc92d3a3c7a00dd4cb055e018408480c308a6500c011842b087200ec03a85ef2a160864058866f013500660308c431e6e08641da835704e20d1c4f6400d800e003400c80d7003652fc030807500a201f43d0879f1056211497c86370b623d3c826807d0f4220ac97c803b08a60514151906080a301442ba8fe280a307cc9bc934f02ae05a42d88f268037035c00c94bf000e01449c0801a80a3035c003801900fa1e843cf882b108a4be40284153a3b20282028d4bf2c2617ec014803b00c2114c03a91ef00a24134af8905480a31c3428c805081af006400394bf0cf64fdc6fb4051886a17bc616926d050e52aa00cc0070066035c3a59007019600cc003800d00a2035c00c81250076114c0a28f31054640420a2c5390c96119a06bc05101ae0492090c0ab2021014600685fb0052001c01d8453006617bc9c091ef223206b41498121028a0c1403e879f108a054c805834500a24ad47994153a70217bc0a98051267e57c476a4153a70257c480d414588a647bc0d6938100c23f2c78f8bff25523afc3c18144824300cc003800d270217ec0148061168a37746e38da502420d143c18ddb2bee3652090d3f71bbd00360038061006602a4006812103c247d41498153297e069c124853928fe1e943d087fb10564be413e827b08260d4c5a687d51de1069e05481a71c024fdc6e641a78a72372c5c58df682a70a4c00c8dd900fa1e9440387fb247e0a4c0f0845309861acc8084121801a001c054812102a652fc0d3866700f9069ea5f8df682a715d497c883110561e9c42381530c924dec9a7888f1bfd054e03091d328fe0184b2f4121801a035e065803300fa1e7c42295ef2011032e0198dd8803301847e3400d800e02a40658061024a52fc00c81e123ea0a4c7bb8f9f060a003200cc0cb024a52fc00c801ba6f63e7a00cc1531b7500369fb8db4800f006c0d3812101ae00349c394bf03c600640b58006803301cc2d894e91cea40fc2528fd8800f0034a5f801b02424e1c06b81a700e616c40f194e90aea001c7398e5504aa08c48799232800f001c00694bf003604849c380d7034e01cc2d881e303d21c3425d80730b6253a40d7836503e23f5c1da825506ae299c530801914c907c688887e321be3f4a0f1d4e91c663c847a283b50aea095414c8231100a0b1a0d3c00d02424e1c00d8007248e035c0068121270e006c6f38e6f01021e7485c87a50ff621c479f41a3a4664c343e74121801a006ca5f902f024253a400d93f71fa5048600d902b00360034a5f902f01ae006c09081831bcd04862ba93790036379a08bc65f0455035e0038f8d00370034a5f8007003601cca7480d703464e1c2d881a7022e397471d87151d21045e090864925f2095408b882e834f392c72090ad1c91068e06b800d297e3a04003801b01ae3914a748e57171614e473e41218b1a396a06bc00d003601cca7494bf000e035c9c385b103d2068c09084a3034e078a0f3c7dd0fb61f3485e94fc83c701cc2d894bf20a906aeaaa9642834f16c4299934f0ada0b9c38883d3034d04860d1800d01ae4e1c00d80730b6211042f784392546129ca74890f0241069e2a98a6c824311042c68f27035e05ac97c8827217a42e4a7e40d7801a52fc0d1812101ae41345908f4e81af0034a5f81210346006c21c85b3034e41a4299953d0346006c21c85b3001a52fc09081a720d214cc2f780732546112c42190bd107e035a0d3c00d003610e409094bf0b6641540d1916b034e210a090c1a30882006ca74890f0882520409041a7834614e441f90bd003610e400685ef00e64a8c22580d683470034a5f80071f3e110400d94e9000e243c7bb40d78882129c0dc951b0a120a4c387943280370034003801b01ae068ca5f93870356069c74041ab9c960a5c78b41a39b0a035e006801b270e52fc00381a326f63e7c185807b0f4a1e7406b8f4e8347003400d9387297e001c0d181ab1bee4be441788270ff642e44388da8835716c478b8dbf0aea) (ReplayFast.packedGroup 6 0xb04886400f8066000c69f4007800600cc0078d3f000e003c05640078896001c2fd80290bde005c2cb931b22b206ac8a680718b56026a00bc007001e000c03880b1270e02340b48016811b10fc8c9807d0a5214c43ce80fd011a09b467840b180e227a2046cceb2ac23452038c0072b4e07da00bd37b1ad5003e03880cb00e2001c2fd80290bde112c04685ab26b60d142cb931b22b206ac00790a10802208c00b8293006617bc186890711ae23ac11b823f0d42164446d888504a6095c1c7952f1afd005e2cb844b0bf600a498d85ef22b206ac007801726b60a4c9c380b1016a10fc6c2802d2a6242f4413884307c6116c2b6853105ce37f205acd871b5a00b41ab86732a610236038808d016a37da046c08d00e2001c00195a705b242946e8941b0ada0b9c70981058c96034622c884b100e0d02046c08d00e2001c00180b50bf600a47048d89021a0344016856d0526455a046c071000e01d42d88df480e3001c04685fb00520d142d5807103ed023604680070066057c21f812b03923f3487b94870ada192c08241c9887e01c414a91930a6604920afc08d000e00cc0af807d0f4220ac97c901b0e7201c2046c007011a07da0d5c5ef2a1610d41bb853f149e0b9a0afc00302d24dec0af41698b621034479415f82623fcc03e87a521ee201c2b682e72102192c1a0408dab4e0232068c10d0b62003c25b844b0bde542c21a94330c661c8c2ce80d10e061a5c20684ed0a22496a086c5b1002e003c22585ef2a1610d430c87030df62e14068c679092e02ce206925a8163112c2f7950b26b6165c155931b05c210043919093054e125c8ae85d9021a1ae2046d45700e1001e001808d000e355204dcb6500e1001e00380d104b2072400380b301a210fc30f808d1fbe0234058809a8257096485240d1800e0234095808d1cfa026c003808d0166057c048843f09f2112c001804702d24d6c2cb829326361004387849100fa464ca8887a50f3a2ab47ef8c6f100e1fa43fd883f04fa094c4c39355058e08bc209802f0062034410d850a82d310fc64d8fed193201f44c393550f4a464ca88802f100e1fa4299822f065e52dc3e0955922320a4c1d782c682bf569c03840b3800e02340599575025700b49aa808f00e23f7a059c08d013602c40598e7d000e023404d94bb05260c147ef40b38136001c04680b10166412c73e8529000e023404d94bb052601f43d2879f0ff621140959053217e11743258fde8257112c38e931b160a165c8df8f58816702c422580b303563964744807d0b2e1e7c98d88450e3a553c74740b3816641a2058d5a71cf9023604680070162110412240b182be02c40018ce4811b057c05880070136000c0b48ce50256112c6ac8597263634cc0468d570e3a357a0e1c6491385057e0af81c30a5610fc8c980068387001c058809b089605a40f7935b0b2e0a4c98d81c3267a09d20f7ce81005a4d547f141e384a60726016918a838739fc38e8e571d0e094c325911482d302c40388006821311048c940b382124d6a058c09b000e02c429581aa8163001c04d85fb0052000c0b481c32b4e355ca5d8293016214e429b80b30b2e34841788d5e816702cc69341c382d2026cb098007089617ec01495a7038614e429b81c903ca52ec14981e30b2e4c6c170871d27ae3e947f48c8f065a094c03e933f21ee54442bc856f23161e9477b8479005e00c43fd946504f60d6c7aa41e39f3e02ceb0981d920c202cc45841c9a9760a4c7f0825300fa1e9440387e90ff631b416341c58a3610020e1c09b000e06ae08494ba82d3001c04d800302be569ca5d8293060a34ca0afd457000d055e0bb84af23a1042614980b180fa464c08487a4800f37cc0ab84a90a5610fc003809b0162011c22595f1108620fc6fb859702be4c6a0abc0070162026c0ab853702d237d46fb8dfd0b2e0bc20abc09b0162001c05680030356070c04d80b1000e17ec01480ad000606ac0ab81f32c26011c047844b006637dc9ad859705624c6c2008df503b20bc417087230a22145c24b93d70b7645740e28a631536176454c834b06a215645438a350b160e2407c88830fb207220e2c26f069e372c6fe864b158e185c55a415782ae070e1298dca82af000c4b880470896055c4de89bf081a153c2cb85152635055e001844b04e6165c98d8157080106ae22585ef055a2d9431a91cb1c12146c8cc415f82be1002003c003013602c400380ac82d314e46dc4007800e4fdc6e54007889617bc1568007239618d42d5840d2a92055e28d8df48213104497940b1813602b40588d85016a17bc084802d088237dc6fe91d50a6e0a4ca56845a8213112c6fa8df70e3a165c98d40b5aaea3612058c0ad087e14ac22d88431b0a00b4028825f16960062056c003199d026e04d8033200d026e065809b000600cc05680b1012202d429c8fc704a601f487b898723161e94a8885790ade00bc3f4881908f21344267822f065e52dc3e08c352ab21e3c1d7835506fd02d600180cb013602b40588453016a094c03e918b0f4a464c01587fb0822482488c40b3850e0efa056c5fb005200cc2f782bd0256055c04881090166049429c947f03060034a4187a50f461e7c3d391b526f210443fd9105108a11ec23c856f259e05a491180ad2aae069ead78f3c82d330fc8694109855a406c0849445024a))))) (q (q (q (ReplayFast.packedGroup 6 0xc04680070022057c05b8273009634cc0fb81c384aa070a05bc07308724e4c22585ef016d057e008808d000e17ec014815f021b01cc21c9393098a131c22585ef0b2e542c5a8915d021a3c6a0afc0110096023400181e5000e10340fd81910162057c240854d03ea192c568415f8162112c1fd859f04e601cc21c93930bf600a42f7830d0b3a2f3c37e951517ce1a640af924b057654a20f2c1e51a6907ee2a7818b141907de6758d6b094a34520facd75021635ba086c6fd021a2f3a058c5031ac50046008800700e610e49c9804703e2000c20695490a3225c2008c0070bf600a400181f5001701cc21c9393098a131cb09844b0bde4d6c2cb915d0562524478d931b06c202c4005801083eb307c0c5854f081a2832005c07308724e4c05885ef0c261bf400541e59a72042c69b415f95222a2c51c8a9509aa07d2080cfe90a6e3f7a065c357150102d608081ee8097023405a80cb0096001c03984392726129c22585fb0052000c2f783dd015602dc139840d03ca1af45498a91150208940af8c870a6e1cec546850f152d02ae22585ef2a1601cc21c9393097e0ca4055871d0c5e1fb42ce82b30cf20e6437e87710d163c6a0f2c2531936096419e8fe902f2138c72e40b38fd21eec454404b819602d4046800700e610e49c9844b0bde02dc22585ef019602d4046800700e610e49c9800308ca3c6c21984c908de012c00280b2809701cc21c9393089617bc02580b7a6b6165c0f882470619012e03984392726112c2f7827308ca3c6c21980b700960c341fb89bd04a6326c12c833d0262014472e40a3887201cc3cb8027014502de22580b6831746f42958db08147011c22580a312e2054c2b485d28197000c046800700e610e49c980b5008e07c413984a7089617ec01485ef03ca0324ab5818a819301cc21c9393008e07c422585ef08ca032478d9491010610cc86384c90cc20c040fb80cb13720db44db41f7932e268c116899283e3112c2cb931b08021b6c91441e5800e009c3cb80b5011a01cc21c9393094e112c2fd8029000617bc064818b83ca180440f80af031507be30e91452c31062e139818b04a6326c12c833d1fd214dc1e7418b87a6062c0e4c56d2835062e78d87070d12270c4dd89b9064227143a88c86815f001c03984392726112c00185ef0e3a4c6c2ce80af0dfa3c6c345876f0a1a4662064c04700e610e49c9844b0bde119406484308197094c12c80ca82d3009c0ca9148816b001c2fd8029011a112c2f7950b00e610e49c984c5098e130c0a08003016a15b48ae81c9011a001c03984392726131c22585ef2a1617ec01484c5016a45742b684c3183e02b205ac0070bf600a404680b5089617bca85807308724e4c261814100063c6c0b4810d179e1bf4349834316aa07242ba80cb04a6062c0af959f1d11062e0c58e2701863c020b4c5ef000e3c6c0b2807308724e4c261808d089617ec0148003183e002c37e86930d2a0d0c0b4855107a609cc0f78259044a2a241b98a7c83df0f4c065825303de41d40af831883df2a3c53d8373150d032e7f6818b1d9102d622585ef2a16001c03984392726131426384c3028202342fd8029000602d430e96190ada45743488bcf250e072205ac00700e610e49c984c3028202342fd8029000602d40f7856d01960726a0d82592836094c0e48c9a83df02d4003844b0bde542c03984392726130c04685fb0052000c78d810d179e1bf4349869506862d540a0827303de06442a88273015a15d40f88c9b1d1241a46358fa883e32a3c0e48253137d07be133815f044a0724129864b147611f478541c99836305c72e80191fe50436225859d0ad608a418640b5800e01cc21c939309860234253844b0bf600a400185ef183e02c405a861300161bf434986950aa20d0c0868169a6b6165c1589267263504361398267044a04340afc22503f63fb2086ca8f29b228f41298ec88017112ca858bcf0b3a15ac0058086816b001c03984392726307c2f784c3011a17ec0148f1b0ada032c05640b182b225c2056d41b04a60964098934f1ef902360038003011a17ec014939100e6112c2f7950b08720a149c996190866187434887070202022405684c908de15b4225845526b6165c149840100560f8c41390bd2a623392056c1650872129c0c8861d0ada02b46b0934f1a4502b643285392cf50236003939102ca001c2fd802900e6112c2f7950b08720a149c996190866187434887070202023422a8597211e4c6c2ea875f05bd023621c85ef050a18742b683e3104e42f441787e90bf600a4039844b2a164e4cb0c84330d221c1c0808089094e13145e7915d0abe18cc149808d04ea5b94744408d87c620b488286e507aa0f6c23b847d06863c04aba8e2480e331e4895400780e2001c0bf4071800e379c046844b0bde165c8ac931b015a01c48a68287154614fa056c007011a112c2f7859726b6000c05680b11fa602d41298d4a8197112c2f7950b0afa15ec30a8bcf272502d6143830d047e26d2058c071011902b6003808d00062d946a580ad04a63f4a056c44b011a165c98d935b227e2d94143800300fa1e943f487e7045e15b430d80130fd609bc4e583671399026e2ce862e811b001c0468ded01364fdc6e4409b800e000c0468ccd1bda569caba8d82811b001c9bd902e802f01f48c594870f3a) (ReplayFast.packedGroup 6 0x2ac12e941a81533c7c72981c1154e45e4073401b806600440078007005617ec01486cd00e616c40b0804b011a006c1298199097a02a459491cd0157041473640a9887217bc03984bd06ee0664092934f27fa15b400480ce803706642fd802917fe394c0168c07024a313c3ff8fe91d7e14c400d404b8bf600a436680730b6251ec6638285024a2a8c5cf814d015604340779466805700440038073001e16c400180330056012ca608d45121e34ba025c0030066001c0078011005609cc03985b1009602a40638259051605847e58f1f18ca394a063d01b1e6e39ac2528fcc815300cc008800700e6003c2d8804b02c2000c0158273097a0664054825905163f2c7298c6b2a1204943ca8b29108e09dc7f440a99cd63f3401687ff018e3b5a025c0030066001c00780110056012c21f812904b2243c00384390b76003c05483dd000609cc008803303be3c7a094c007087216ec00780a907ba000c0198011005609cc79b8fcd06ae094c1f6404b800e10e42dd800f01520f740018273002201cc2d880331e6a04c40ef402b80e616c42fd8029087251ec0448cc7050a52ac09281e915462e7c0a6802b1a86342c67081c1009500ae0158259015631ac086ce1d172638c2008c00700e6003c2d885fb005210e42f7844b272612e408680112a1616bc1734121abde54ac919410d800e003c001810d0bf600a4079827300e610e49c985ef161a16c41ee81210bf600a407981c31a6504866b58d151a720d5c38a8d270f2e067c4cc81711a0104360958007001e048412980030bf600a407982730bde2c340398439272616c41ee941b0ada0b9c086819f081a094c51c8a81190e0db41b4864b216504862fd802901e63f8a073d46707c614c42b680e6821b0f4c086815f02423c5c7de83570251057e7b08fb121023c0432588ac821b0f4c0d0810d02423ef417f8129876e29fa090c5330e2229fc8f0864b190d04367b089ad1f6103ce03984392726112c2d885ef050a52aca858aa324da16745a840b18dc20d82005c00b021a02da005c07308724e4c023800b03e101c62b695348057406c79b8b931dad004622585ef0b2e2d42007c0110056003a025cd0b218e24ba015c02b002217ec01480070066012c05680b1000e17ec014804b015a10e42f78073089e0ddc25f84a7065216cc0158011006601c4a85915d1e36164c37e8121088200b4094825301e504a678f81e51fd104867298e6d04a614dc05ac3b70c964782038c0070bf600a402580ad087201cc19485b3005600440018033016a0d948e68070816b394c73585752cdd02b621c85ef00e6113c1bb8329050a542c05a404b80560044019804b015a02c67e491cd1ccd02b601980070bde02b404680c3016103ce14c8c7481632ff45fc8018815b394c73492b304a657c42b68845108e3c6c8ff87e510521e54372932907c201641ed8e1d08ee0464079822e811b39a48e68fca809700cc008802b000e10e414290ef0ada012c73384b507c5012e0038439050a43bca5586910dca00cc008802b0096431c046812522460c044e589c905ca0bd470e8ed5172e0062046c161030a14e404680ab9cd251a479a404b800e10e414294ab0dca00cc008802b02d2012c33b8124809705840c285390096023625991052aa5012e06a8ed48033014400c402b800e10e42dd804b0b660f7425f8073065200cc00885fb0052022400185ef005635046978b0b1a160d5c0bc808d22ba3c6c2c986fd1a9214dc1db864b15862afc8be8a54811b02ac69740719e3e0d5c046402b800e10e42dd804b0b660f7401980110bf600a40448073000617bc056825300563ccca0d93f706ae15b480a90ef1e36164c37e9019076e192c4e18071157d00ae05682530066001c00885fb0052022402584390b7612fc0398329094e114c00185ef0162542c8ae8f1b0dca164c37e8121024a1e5ca3980050056021c0b28b890f261e548ff87e5108e5a1caab8edc8243094c27c8185076a14e426c8867100e55e4163864b024102c6139839c815b00cc00380110bf600a40448fc6815709cc6a28255137102361398fcd04b226e2025c0330022001c21c85bb094e114c00185ef009602346a08d431a1614ac1e7408d809600cc00885fb0052001c0448439011a02ac79990130e2a04943cb88511da502ae2f78033000e004422984390b7617ec01480890096000c04682532a160f742538073015604943cb8b95015a072478d40ad85d61bf41e48301080e2792055c539030a0ed4129941b29b615b42bc856f08f23c6c37284d910ce218c88288190f2a21241c1837f171257bc179802f00623cd461f835a811b3f247e591ad1e3e3064295845b02f20d5c75f88450e521e5c0d98128809700cc00880031a7e00440038c1f025210e42dd84c5098e00cc2fd80290112129c22985ef0096542c8ae8f1b0dca023412983b50156404c29991e12bde192c4259019100e1bf41638419179d02ae1da8453030a14e426c886710d2201c3f082c7248a48ba046cfc91f960614af7920f07b5012e0088007183e00cc2fd80290112000c139840909de3f342ba80ac8023000c0468007087200442d9815f016e012c21c85b300e64e4c25385fb005202c469980ab27ee33ac68a8d7503cb05e4271415f8006001c008807308724e4c2d9804703e2103491295488023)) (q (ReplayFast.packedGroup 6 0x3fdca3d8e0a816700dc01c8003016503860ba8357237e020414987a50f3a411c3fd90b9035a2f2a059cf65237e0a4c00e94bb203d02c601b902d007202c401b80b3183e37d2059c003007200dc058906d0a6e000c5df8879232502c601b80032082000c01b80b11c161e5c09840b1a0da3d9429b86ef2c41012e4218458806f04a401b8039000614c432580b30162307c3cb819f243a012c68c83d91a09012e32582bd0e62094c8f18a1113860eb42478c790e5a012a059c5310c961cc41f440b1887e192c298860d1bf500de00190330072000c01b8fe7000651ec0688dfa810b0bd4258813906ae05c491e87d301661f3a01bc003010a3fc40d88dd5183e1e5c796803701623b32042c0d1010a14c46fd8439183e1e5c9c8828527c605940029593103e03848398f5d1dfa548c1ab82f508ea2a72070c43f095253644328ead0bc60d5c19840d1887e213a058c357177a5374b8c409380063f9a01cc0d10072000c82040398162034407080031fba39e42238039243a354c0168253076e024a01cc0031cf2111c21c903b076e00e47748aa11aa600b412980928163034407080031fba39e46f78447016201f43ce90bd0f4a1fec14c91bf04f602641ae8f488163000c03e879d217a1e943fd903b016212a45a68ee9088e0a6413d938501320d4c14f8f4881a3057c0ad80e10006054490e810d0c960584677825301a10586001921d02c204362988e611a7a519c0d681c1021a47c4796415182b60384001815102d3000c74241518a6205440b0c64b087e0a642d04151990a10e47f88e6102a22cd45508f2d082a3b320adc15b02bf000c82c415b81c2000c21f853102b614c47f3864b15b237ea0adce611b1a192c3064151984e3fc400c8d3c821b10fc298802d08b61a9c2138ecc81c3000c086843928f64e44891819101c24104001903b016239e47a484151dd10386086843900064e440c8912328f60384098d06d1e0a30647b240e18872000c9c8819102ca448ca3d853101c23a340a88e2a81c310fc14294e9087217ec0988d6701c2050e25484d6826310fc016946708b607042138eac821b0434095c0031bf504360868129800640ca086d147000604340948a331cfd04a6322907e821b021482f40b1a07614b482040778162207c03b8376820b105c2124103842e3b42056c103015a28ac39e8a2e8207288c50f873b143902aeb3f80aa812b064404a40f58d964f6a079c1812b2d039e25f93c2817f12fc05f40d98cfa102a064c16f1ffd02fe05f8498818f05d40c38ea0800f001c06380c91e263e42067c0ef2e2e390a003c007155e3e62065d25d0e8a2ba43a98a30819314d42968f8e818f14f454785311f4d02de78e8533143102be4fe8a1d0e86288a056c74f0e8228c2025c04b015a1d443a18a30815b28ac39f8a2e8147028c5608ab906e22aea055d13f0286207a051ca5d14a60dbc525408d8d560f5a02bc38d265e1dc2025ca0114061cec5034021964e238c28d87ec80371fb415986348023156c4f5836b06ea2782007c3a9074a18d2005d6c700ae37a2003cc030481000e007817f000e10e403985ef08964e4c00585b10972004400185972636456402581aa8007003c0018007001600440ad82730bde2c3403985b108724e4c0108d0d1a9e34c400d8ce303820f749248a61053229e48b283a511c628a2010c00f0006001c00580110bde2c3403984392726006c1ee802081130a64054402182b609cc20680cb1e424734719401b800e01cc21c93930bde002c58683dd001e000c008815b04e6006c5518a7100420da41b6837114e629bc3408a76804328dc0cf833907a629ca00dc00700e610e49c985ef00162c341ee800f000600440ad82730036198c33a8c631786160c2ba83571505006e00d800700e610e49c985ef00162c341ee800f000600440ad82730112001c00585ef161a003c001801102b609cc206804700e6167cac09549147208ac23880830041006e0058007034201cc21c93930bde2c341ee800f000600440ad8273003602262069613089610e403985ef2b022a0493683711529006e2068a38802330bc079400b800e004400d807308724e4c00581f1008e02da005c44b0bde165c8ac807308724e4c26184c50016012e18e831b17b1006e003807308724e4c22580110b2e4c6c36d85ef2a16000c14290ef295630bc0f7875f211e3e5416f40118006003c6a5800f0022006c001815b04fe4734081401b8112001c0258003002209cc00d956b0191006e00780110006056c00d4089800e003c0088c2f0006056c1398797011202bc19c83d3081a2a12044c04b0146001a025c00f00960044001815b01120232054c02d088e54243d48096811b09fca8487930fca20a404690dd2071023699495751dc9022696980068097001c21c800f0006004460f815b2242006a015c20901b208ba00dc10327ee08ec81c4011800e30bc039843908960a14a55843321de4e4c0568455000e30bc9c880ad001e022421c828521de52ac348844b0bde542c0399393179e06440b4859d0c66006c0168293050a05a40088447012e1eb43ca802a806700149f1402b805a03d487e823a8037003c00384391ce2387c1a48e42802339ccaba903e801f000c00880331a7e003c003802b002200cc00d85fb00521b3402580730b6202340548253239a) (q (ReplayFast.packedGroup 6 0x21d420883af0069030e5ea9381018639dc8018f4702ee4c9a061c69f270239ba01ec71d0a921114061807f035a1e7401e88b081932094217820d09d6494200dd2310035005604b8003019210e459a8aa1243a41442448fe71dea00547a940f1895e12a479a40e1803a378a065c01d201d032604b812b0196025c00185fb005203f4070815f10f2032400e85fb0052057c0bf9010819300742fd8029019203c20afc03b0806584c0eb40f1807631dc804840303ad032600e800302be2c1c20180c9200d038607e809701e205847f4854b086a1c04b0880e11e45058606580970006058421f937b20fd058604b800301e2032c0bf908b290d03c607e80cb012e000c7f3800302c203c40af817482c305542a6908b143903f604b80cb02d605847f4854b0006063421f80fc82c3032c0b58161012e000c82c80970006419c21a85fb0052152c380885d2c2205940ce807b0f3a42e477a8e8526de3d4a0c6c0fd08823a520bfc54b01f905ae04b8093012e000c0b5905882eb412c99f8eee82d7032c04b800302c2057c0968025003a322c742900f20a24a4c03e82650f3a0fcc7a98b332df6073c0e5832a82c3032c04b80030245057e77a8fb720a1048e74281bd20bd03c601d8075004a04b458392650a021014b09844d297625c4289823f03a60cac8e2909f2b1203b4078865f212a1002065c129012d02060409113058d030e181807e818334ec7ed8c1d184200641504097812e02247f240978196022404b8fd31eee030c0af80cd1cae06e406094671a65030610380ee812f032c0448fe9012e048c7e98c151a6603347ef8e57005a030444d8f2282bf02647e941238196022404b8fd3243a30547ef40c38a663dda054cf771a6604747614099803a3f1a04bc0890196033404b8fd3003a02646da8d7f1b8e14cc0dc94671996081c6e894bf0246483204cc43f2a2e3f8c03e879f108a026405495ef1c8102a603e879d217a3ddcaf68d32813300740618fc6812f02640448fe9019602a46e5843f019a01f43ce815f02c2064c04b8e2f290e43dc2fe9332812f025c791416180fa1e7c2a580cd1a664a5c72b415f887e545c00e810b9f8e03be7f180c3a97e3f9a054c0891fa5026606580890132372c03e879f108a57c47ef4099819a3f546e48e5509520634223808128161e7204bd5610f3a480a044c0970e6e025c08580990186032c044815f02d61ffc07780a902fe519a054cd291a2e57ec6814089812e419404c80cb0186025c085815f0a96067c044801d087e05846ad927507c211dc97d8ca704a64ba405481c1052647547b64161a39a351a0afc0970216356c0f18df8811310fc0ba8089121e35c20adc1bd2111042e04c80cb012e042c0a58186821710fc487905c819f03346724097a966026201ac035012d026681881ab0216026406180cb019a056c0b581e9019e05843ff83b5135e3c640af897a82d710dc0cc828901150586b3c8d1e82b703340ad81b905220ed44e691771355056e34f8db68133032c061810b035603340b09595019e02620a8c447096205ac0a84099888e02620a8c1e72c85042e08581508183067c21b854b097a4becb0886ff273a02e40604151acf2352a085c0c3019a054490e8de68187056c82780cb0362056c08580cd1d06030c6ad410b819606c40ad81870296042c82e41b1a062056ea59815a8273190c09c415b82b640aa0d5c0cd1cdd056e0668e6f0196111c254815a822b100c9c495a127be045204cd2db05321eac04c4187803a40320bfc5331f4105d612982551ae105c600e8dd882df14cc6dc4167aa9250748e540f196022b7c07841618d3e379a0afd6811a95056e2f482992599054634f8e6e828700742b98ddc827315dc512410d890a120c2ef40fb90fe1642065c0cb1fc103460ca80b91889032e82b94b3205902c6011840305d902be305807c815b181c14c9214808b011462440a58006417a01cc15f007204a2050d613189900e601b80390c961cc42a980b0807300e40688531006e0284398800307a63e042a987310eb9028621a85310e62000c05280cb01f60a1436c93e3011600140cc80ad09ce186c57380a12aa20b7c35f8282815b4f8c0028731050a1b6439880ad015e0d2c64693d907a103ee047843f0a62000c07d845b269e21342b687e1077204846d983a11b3e0474b1b40cb800614c4052812b050a2e7ca74843f0a62032c6778e2b08b604740be83b92469032ea7485310372519c6ae40a5824a370ca7482851a562e7c75e80a51c9e11343c080851e2d029601684272a7900e601b87310aa203442988003007201d40528ff11baa3e0421c83d30e221bbc564915501961a243838433089a02ce00e8fd0814b14c421f80b30e62116c9a788450ada47fc0868439050a442436c80ad014a5b44057410da6d63812059cdc31f5a10e414293e30116009c0b281431d7900e60598ff11cc200e47c040b3816604e408694e91c0a363401cc1b9030a00e410a4139887e14c422d8845108647fc85e95ed26d63a32086c43f0a6233546b38cef0772061421c8285095206e40b38204816732146e18fad17ee393ca7480191a5502c62988a1c80732184b8c4037806e000c82080390162000c01b81cd003a25c480f40b1816200dc00180b3021a192c7058f650f2e067c1ec8f04821b00dc00180b10166) (ReplayFast.packedGroup 6 0x3dc94c89e90282030c03180031f42410c82b406381e6000c07b801d2532403461780f301ee050400189e9018605c41569299239606b40f0806308da4de43ce87a30f3e42e43ef9105108a325c29c9483040a4b3c207836b029e02ba0b8c00313d2007494c805b2019050694c817881ef03cc07b814102e237ca0d5cdbf040e36f20b8d5a7003a000c6ee843f095257c442294091bc105060018df9028205c4a228df71b7218ec2b8853905c505c60b8805b88a60ab4023805b23950506a22801d08a60ab40018e031b76376c02391cb00b638046509517221618ec2b88589082220bc17185250f0e14a429e86030b82381c37286ad237103de07b80f31be6000c6fc8d851b7259448b540f781e603dc6f980031bf237d46c284a92be217a4b5b884281ef37cc07980031bf206cc6c2814117aa11040d580f7192106ce6c28da908825932079c1b31bf6414499f801d037a3bd4079812528fe520c3d2841110f21fec140835306ae1f5479d40f3837a07040e180f300f5070e3cf88452be241620e0c1bd174611b43d287fb1f463d4c16d9482837b0074807956b177e25c403e95a3035a1e943ce879f0ff642e442295f10d3a3d920d9cdfb09563a120d8c84308b506be5df8db883573664a328da8834b4a646fd4193886e01cc21785f50896067c5d78547232e0b542eb849706c505be09b898281bf0194220802d233a037c0d78f6902de3aaa06fc0df1e2d05e6001904e82df0bd4161416b804e594a06fcebb00ca037c183415f805a37d46038db8829710340a5415b889a011c03a85af092e5a2caa4414b92d62034aa4831506264d820a1c54b0796011cab5896b2b261aec36e413d84ae0cda09cc16f1be904d609a95f102463fd209ad5871fc104a60c281791e2d048e31f8096821f000c6ad410b8006357203bc3610dbe01da077c11d1da102b6ad380ac81bf09647dc40ad803a02b2065c43f0a563152061c0ff288a569c061801d00f201f43cf8845201657c40a140c3803a48840e694452b4e000c80e8f39027a533205dc0031bf102be0018f50815b000c80640a780063a0a043c28508724f8c0458027034901fe0c8844f03a2130c96094c7001244fc0438527083a18bc2cb810e80bf0474aaf405b8b2e0714318405388a200ec03a843927ca5004903939507020ad491c92650486037a01fc43d2a1d00de5198e56806b10fc82c4015860223dc17c833f0cba4c02005c0150126002c01a8015006e4e04001864b1d0a0adc02f40358252005600a8fe51636016c00acb1b006a00547418187007b052c01f4035802a002c01a864b243a2c6c03f8053007a52fc742403d807a1bacb2540539cca39f4325853700a501fe3258604806b00d47f280351636016e00a8e57003a5b640854053887a458a01fc1bd20b900d600a800b0c96483200acfd32062005458d8e6e802b002c37686410159002e00a9381006a3a1c00a800b00fe00d40298fe902be1124020802300e64e0401f8003166a048c20193892b625684a7c847127be016a01fd21d007e414a029c15f0082448c908843908063fa44fc815a807f1c2483286430de628b201ed3f71d1100d601a8003002a4e0400585fb005200fc01e81231fcd00fe01a80030196002a01ac0150a9201fc01180af006a04d40208449080656c41ff808d007d00d605d8015270201fc2a4803500a6487400580a7003a399a057c0bb00fe487400a80532702030c05780ef014e3a2ca128e88818702ec03f921d002a014c2a4800b270200d42028e57091239f40d5864924d62b3a05dc0150a9201fc011816b026a0104224808d018604e201fc0bb007d04e609c816b01df01fc90e8053167a12240058a1501de18ec7f24139801601fc90e8053027219243f941398912285409c806882d7002c03f921d002a014c2a48035036205ac59e8549286a20d478a81931fbd06c622081b10c86061a0d8c01d08ba2114414900726523b420d5ce3b1832389a0c9cecd18323cb20b5cfc91e3e306475f407f80fe05ac0c6c00320cd05ae0b5809300fd05d6a668f2282d701fc0018dfb002a01fc00585fb005205ac01e800302e900f60208449011a152401e4175a7023a140a38a3282d7002c03f81618006032a03fc07f1fca01fc005801501324e0407796d91cad057e00e901081fb1104992407f802a002c07e8df927020074131807e81fb002c321920c80ff417474184410c3d002e7e9800b00fe10e45508b35000648748158ee918323d2203fc01500fe4e0473d90490532595a03fc015001648748158053015e01fa061c4032b6200fcad080bb8e420f0c2e6877680ff01fc76f40af8a92064458181d1298e44fc6c8407f98323cfa01ac1911606130c0e880352581014e011969e807b100c9c4803d2b41002e094800a807b126c24b85950b36471416984e480173f4c6f39035001640ca01ac10f2d35002e8188015006a002ca5f80150e3a113c2a4807d0f4a201c292902f00a618f488786e50bc62222005cbd52702002c01e8e711c6602bc70f8a9f0f4a1fecb69403d807a01fa005cbd5051a002c057c025017500f63d287fb17aa00f4b698f2e80a740bc31e8571015d00d68188015270239bc265801517aa002c06194bf09f207cc03f87a50f3a1e8c4038819217a4414b06829918b23cfc81780530c7a150c8e382cb2b9a)))) (q (q (ReplayFast.packedGroup 6 0x4a640248b5f16b600be87f802f2c9220bc413811b023e013c12787fb0d69016e8f481f30c1225b46fc807d26f21e943ce87fb00ba016c565405da1723db428e92bb0d39012602d94b51bed0116000804500923e82022c01d288a55ac022900c8093049494c804500b632847c18dbe808b4a64070956b1b8500060038045009201740318077050a2e7c73f934f2bde15b4422884711661ee43ca8001007238b203bd47b1c89018e02e8049008a001c03b809b2bde211442387b90f2a1ffc0318001823a4e5c00080d280ef10dc03b9123012a018c04d8609010a38f204dc6091d25018e3048e2880bb01240228007005a01741428b9f0136301c777802d180e0a1408e92132abe43e429e856d1166018c7b3409b850a2e7ca3d809b00c651ec78b84211f39026e0018ebc80bb0124022800700ba1ffc0168c070136047455292132abe1e4c294882907c211dc97d81b31ec5026e0168c0703663c0a02ec049008a01740034063886e12f40cc95cb001205749ce81ad09e614a4a33405d80ba18247d0405d886e067c891814f012a0f8c031857700ba415a031c02d0882018c95387ab1de643ec7524063a1fe0e2a02ec4211ea1012602481690092001c0228c2f00ba01dc3ff806280ef182472640638caa3a0c5c08b7d005d01266178007008a01740248003050a2e7c04d4049985e001c022801d005a110402e84b7086e01cc05c844f085e178c05d8137015a0194aaf9399233a43e429487930f2206b42b683b30f7220a47b987250a460f8403b862508ee58c427684710e0a018c06f8049292d02ee21b80730652113c25b81a10e3206f42948545036a557c92c81192cee06fc07640b98c12418a056c1b3088243fc413882b217a211c953845d035a18fc4128fa48137026c1f084771f463bd408e92132abe5a447a9409b8882209c418882b217a1e6c42392a727325b6c7d14063824a3b649158f3880bb51ec0cf8baf0a8e11dc1f0882900ba018c043c437033e465c5d78547096e01cc22791db0bae064c11a40638c123a7202ec441252d012e31f804a808b27a402280bb1bf5011694c80451b0900be2bb90ff2cae43a4417941b047200bc3fd813c808b17ec87f828f096900ce24b80278cf248c404d401388825972008cf650f963c12003c0110c1202b43048063002230bc0228033000e004c9f1802700b9004e00e9024800f0114009808727c6009c003843f0185001e1428439011605949f1802712e252ec1528047089a144cb0980730172077400381108173011c226851312e207ac08983fd0802153c0c584890b8e284c07b9098810f011406a801329760a9422680472c2601cc013807f01720442019cc2f00c6004430480450026307c019801d01e221e4812901f08720a143cb939102ca007429592b329b215b407b8ea080670044617896b078a0c5402395932c26018c30480130066418a022c013003a01140439017024a404c21c828527c614cc9a795ef01160014013856d109a059476987e1023a4c5c2c24087808a004c4b881ad20ee3eb48368439050a4f8c29995ef0116009c42681651dfa1f84865400782b20ddc00385a31941001eaf983c7000e15444e84045983e004c83b8f5d20da1e5c0428efc80670a14af9814a80270074019801301a20114043902481a300cc00980d081ab3c3406a8fbe81a325c40d694bb0526011c6628451010e36bc7b68fbf2d1214e48fc81b0802755aca398013080e12240028a0927c601a2019c01d0066034480b8439050a4f8c0458005004e27da068c047198a00740198087209d00ceab594730066405a061cfb5042e3c1205cc047004e065405c8c7b022e0fe2057c01d024a407c053c577269d01fe023844d12e2054c08981730ba5017600e8125042e3b6a022c01d2b1a07844b881030249004ea39800518e60aa40ec84512246066c20d812f17ba0112008c0f300221824053401180ba03cc00180630c1200440a08003002655d482e40138026000c82b8c7d19020062009c07f000602bc60c8ef2802300b400180270022004c0688b2122d6301c0618f6281a3009c0168fb300a257c478b80c3908a03444234013837a000c0578b211f410046001912302d6066c0a783e30ada061c565841d082e165c8eb862f059e0b4489f87eb002623dc008405d81e6018c73e805d0006413c0d98f9a80bb030c02e8179005a15dc87f8b6d104e20ac12690bd108e54c4a9e8293256e055202ec003209e00b4220857721fe0624413814f0c7e42f40c892a72a6206b4149805d1ebe214c77f40c3829205c4001802d018643fc4158847031654f20a4c003209e06f40b88148837b1104a4281ad2a9a4a9c08c87ab2bd617120a4c149036711042bb90ff21f2209c41590bd108e5b720a4c02d0882052478b41718006066c0a790ff209d053e220882b1052211cb59929681e703cc74240f788b621148ff84af0f7e511a079d05100c600b407980f702e23ed402895f11e2e211442388290f2a4ca40a78ebc82e300b410b8b2122d6301c7b28845108e495c782414f804e508a07bc06320a203cc07b8fa3042e3bd207bc06320a203cc07b814f25a63e8c5908f52829f3efc10b8b21281a3c345d58f6c82833e8410b8ef281ef43fc415884722d63e8a079c60920c60a143cb84b526523bd2061cfab180e41aa031cc2f01e6) (ReplayFast.packedGroup 6 0x1c8410e898d0c46263a010c00100121cc404b80010012008423b8dcb22c23f92010c0050042209425b8545089e476c38e836300020024066801b003a01540198497185e016c37f86f9004d00ce066803f0065016e278876f0eea0d2c4ba4055896e151422791db0e3a0d8c4128c2f00aa1bfc02c8dc71ca65b7c092405589e21dbc3ba86bb12e9008600080091baa033400d80211cc1012e22484b7092e55bc05f956303da147a010d6df1eed006e39880010012001400d8021012d00ce00e8fcf2a2e3f32010c19f086e01cc61784b7175e465c04386ff0df202cc22483772d0617e4245401b8e6200040048097001200040668005185e00cc23b804b06c611ac25b854b089e476c38e882503b6008437f801a804311ac5ea871d089e49443b783c90d1a48c4010404b87c203346ea916d02ca053c730403380020014004854b019a30bc02586ff0df20144227882506c61c745ea83b3035a0154019801d1b8e394c063802d01f9016622784970b2e49fa02ac82503aa152c1d9871d03b6113c3da819d083a1fb49308f6e80a300047f3404b896e152c27884ed083e10740648fe6808b1c0402581990089012e380862909e24cb42948070808b01cc21a80490ada0f8c415884708b614a427680452c310126039861b008b020c03f404383421c0403984352c26113400c8377265a15b452783e31056211c22d852909e204342af8ca0802b108c88c851307ba0ad400a83270146313c206401983421b4c5cf40058086001400080091fbe033402280b7005e116c4228843105242f4994801900963b1c02495ed1d61006641483e3005e033400c8e4100a238ba025c1952242106c0744045809603347bb8045037a395a022c0cd008a2244422882907c63c8c028d1ff0a7212bc590816d288e179c150404b9eee085c7614043808600047ef404380860004004802f0096013e091965c809703047fa401980963c9c5db8bbb0031012e016802f00a2303c6098ff5024606ea024ce5b1142386a021c00100120124021809880930334022c4411cad010e7f380cd1cae3f94a8b8fe30b2e010c59e83e1299e209c31f90bd1fd24a9c0d68c3a80875194b268f22800b00040028dcb1fbe024c0668f772dd2395a017c441087e041a002c0011fbe00bc0008005026a2114414806b07c50016000802f000a00e47f4402f8002372c000800502023f7c01784411fce000c3b5402fa67e116c4228ec30f3e51940ba4005800a00260008092800b000400380050131001e3988096800b000406680051fce2cf45ea83e100aa06a40a74005800207cc0629465000a3fbc6e982a11842307406b8f2a800b5194000844909f2007406687310522069438e80050b56165c0558c3b0c62272c8b289db13aa0e4411b80fb118d0016148813f13a500066178007000200bc3ff8009000a51ec0244005985e001c000802f00121ffc025804f000a049400e814d0086409c80e8ed902fa0ee4adf95ee8087049405792210e6a4aac229804303d6003c2f18044800b479400292ab0171013e6178007000200bc00487ff009230bc0038001005e012c3ff91e5033e152c1e5800508fe5a8411192ab009e027409d834d05b9013eac983cb2d461b741a89312809700243ff95b90093049400e8034808b007487f882f10561fec42396cd034d00d6203813701de2612004c43700ea569c023844d297625c42898781054a0114142947b011600240f58113212255242e388b32aa200d4313821106ed00d62e782de80134f8c0048437050a022ca5d86d7006a584c0ad8bcd0c3613a40734045ab4e02e201ac627194100be0008007185e00bc00180450092007401a88790096053422d88450f3e47ac00e80391bc9012e0018879003a0cd46ec403580920114025803500725124af7905a806b0cd400180348097011402480391bfa000c2ed81f30e0204e422d88451086213441487e107c20f8c23b856d265a178c314816512e206b4101811d1b320e843324049808a000c024812510f2012c00e817f000600e4814404b80060384024c0450006012402c804b02963eec7e18fb50c8a10fca43404b8006012c0274059800600e402c805d1f4a25aca9182692a2201f48c984770f4214a4415936300b5017621f908480b71134b09843500ea5054307934b06ee165427081270bb101660018143009f0cd421f8fb4809301140248db90097000c0a54049808a000c01c8049028636e2024c0031c2d01160b080450256000c023843500ea114425b83770bc6060403d87a50ff633144858280808b12dc21a8003008a04948db91170a8e31cc337916f09da0aa457982b8808b000cab58fa2805f00040038c2f005e011400e8049009640743898de08097007494c80a71bb901266178007000200bc02280491bf21c4c82b4049ab4e4a640538e0a808b01140c38045024a012494c8dfb013e37dc88588270bd21992024c0ff25320382022c0452b4e418a022d299008a06acad3814a808b4a640d780472556370c2f48db31c16050c999804b044d00be022801d0002013c024802f1db237849a291af023a0162024c04f008a01246fc81f300ca3bcc9a291af00b305ec3d287a126f21fa43ca87bb115208b402c404f808a0074000804f201a00be00e808f25322d0c59f802e809f001c000805b008901260008045011e)) (q (ReplayFast.packedGroup 6 0x1c21a8441002a1124008807306ee178c013845f108a43ac96c4027800e000c29480e313ba3d4a00ac01d002a001a010c093000d006600c800d801a000200dc0010806010400385fb0052009445d93ad2525003e00b800f00024a7c0054019811e5464422882922a1005e0138006801f001c001800f1f4500460958006801b0034003400f8002001c005800da9d204aa004c29924a9001e0038001163606da003c0090c12000401e8006801318240c340078c123f940008b1b13d218247f2800703e61824000804d001237e498f8ef300461ffc0c3904f0042454c0c28195027e2b2c4d140098c1200046fc802305ea0074806915315ad001e0048001163627a400e80090c1200a4000800d0046320c7d0900d0082454c82e8acb25f2418c417844b000e1fa406d8ef2801b18246fc40098c1200040058f7e800f008c05e9123025a066c931841d0426087c9b98261001e50a2002c2991d31000600380010c861814002400180120004087400980023572002c005000200240034001800a000400680190022005c3ff802d088257143218065053254ba00bc01702be005c93a83e3005a110427c8df90c8652bc3c4959f16ee117414d829d057e212c421886b217a4a9c0d68dfb104a190c07c825b169603646dc8dfd102207e43ac875711961b9c38b4011801a00140008019003600ac00891a4805700b422095c524ea0f843218069037a00867d0904f16423d4200dc001000a00344fc801a80330004006802d0882001400c80112b89006e6fc8017805a110400b4019801a00044fc8005003a4034000800d04a2001482e80050002003483191a50b2e2f6c93a83e30ada110432590650e3a152461d8b99076606b402c92e90d6e25e2006c00129660032008c2bd0c960222006c00500020af439b4009857a033a002c10b02c2006c004800d00220004002801900420af4001802b01ea1184425880704a655e405a8fc28057113460f819f23f653b41af831305f20882010c0030f2e068407a881708c211dc9b34019800a00240069613002200042fd8029000655ac36b801904a63bd417a8ca32af20b341db8fc2800b00ac2fd802900020af4008800d004200240238003000a00bc21f8ef51f6a094c17a8ca32af100be0c4856d005d00ae00887ff001900860018020801300240008011001a192c2fd8029000600c421f84571dea419c02382bd000600840028fb504a60bd40be811d076a00aa018c0010c96000c8338001057a004400685fb0052000c010802f0ada59ba002cc1f033e0012017c701086a4cb42168ee7008a11dc1f0882b108e116c29480e3009213ca010c7012c2610d436b943d15e617c4010861b02b61a5c2c14021808e1134b098075010652ec4b894ed0a2619bc06e831307bd00260008011001a192c2269613086a17ec01480030f2e002400c86d70042004421a8075089a17ec014961300320ddc25c86d7000219240018043265a10fc2d7907e804342147e181211ee10046008801b8002000c3b2400d801a04aa008c0110027000c82840118022003400080031bf6004c21f9059000610442078fa3042e3bd4001800d1bf656340008185076a000c7a9835713be1f74401825300424aec16340138006004c00d884d0fc2009c29c8aab2b1d009e0018fa2803757c44488fb480273e8c29c8891108621343f082170026563477a40139f4604a491781ad23960a4c0094011801a000400d82bd0021006e00680031c0a1e5cab58c1f02623bf40428f5c8023011c226800302561e5cab58c1f23ce10044b88491035a004443780ca801b00340b040158006403a006c001001a01f43ce90bd0f421e5400d8168801b00040068027290e10fca5d829300fa1e9440382cb076e0052013c64b004e0056001801520b1009e001843f066a419a00ad4bb0526011c21d8cc5237e3dc2006c00d0029006e51980eb04e90056048800320a24cfc6448bf11d0900360068003003601f2006c0470002000c00a8971198a06b4828846d0f461f7c7a995e31f46055c29c800d058a081200ac00129760a4c0019051267e07cc048800300fa1e7400a8c89217251947a98177095e094c4c393552b9202040ab8031043500867d18539245d006e3cf884520b257c48284015a0a24cfc77a40138a3a3d4a004c4bd032e0f32003c007000218246ad40078002042a002c0030e02152c00a8b28800300040048005005e013c7f240058002001c7f480090036001406680130ffe008431f80a916ee395a010c2a11efe3b2c29e805e8027006c00080071fd20024010863f019a004c72b40219ba60a847bf84412d9e14f422d401b800a00246178051010e002400080071fd203347f2863f006e372a003c0010012001c00280010012033400d80210ffe10dc0398c2f096e15140138033089e20941b1871d085e476c089846b224e17d4ae1877305aa0e6c92f4033804e11dc1f088310f3600140008009019a006c01087ff01524e647304027800a151425b801b00421ffc21b8073003a30bc27686ff004e113c1b1842f23b648c424b80350249009e00284b7004210dc2a284ed0df21bfc97d84f900020024066801b0ffe01cc398801d185e02cc224804b23b60ddc05481370cf20adc863816f130a155c2b2856112fe10344c589890b5608f42c7887b110222ac46483911322) (q (ReplayFast.packedGroup 5 0x22ec406859b0b2a55242268005000e000c00e80a1002200b42fd80290936125c9e98b8f23960e9c1cf8399028a1f548338f5300ae0064b10401f800200340078017002200b401d80070006071c03d87a50f461fec88280131dea4c0c5a68c4720b2104c7a992090ec5004e008801280331adc372867926ee0062008c00d0002002400a8403101a1654008801f004a2ec200fc00d0002002400a84032a920044580801700561244406859b001e001415e800700063bd482c807d087e1e8c28387df1ea612f400f81ad2511004600480150002100c006880d0b361654aa4844d001e001c0018005003a028401d8075002e17ec01484b7092e16a400886f50042009445d93a127a605948e5807b076a0a4c3d287a30102201c3ef806d059500860038003002e005400886f5001a0004226800f0076001477a807d02f61e943d188070fbe419c32583ba8023001c0068003000a003c00e80a1001200042019549092e01e415e8010803f472cb228162802f001400082bd0016005a007c00d000e000c0008009002a02c46fd4005800e000c7f38005000e000c007401989821b8a008c007086a00242fd8029050e21f2004c02f26f60022007c06f00010026006800f27ee0004030800b000e000c0048dd51fe210e49ca80531fee068c9fd8322801f003400a8007000637ec0008061001601d4003800300465654033807e801b00140b480068013001c001800100163e02002c005001e5ba40028009001e007c3258011001a06e403e818f0f3900460c68006801b0014003800320a210ec82c4005800e000c002800f011e07cc00685390032132c2a78021056e269a002c0070006005400f90510032001c01c800320ce00640038005001e00ac006808f00061c04008802720b206e40a88f530ffe06649b88ef502fa0bd415b82991491009e0038001020a045200fc007001a024a002c00f003200ac0038009001a1104047800308b621144218829217a007c324907f03720014a8d401fa5f23fea00cc00d0012003c00385fb0052000c00080210c96009c00a80410892100c046938907fe125c2ca8dfb01ca10e400f915d0cf20a6483380070dfa1adc00c402f814a001a013c009001a001c0018147004100662f08f1b076a09342f187f5058d0036006800f2dd2003400784410026006401591928027004c0034019801a003c003800308761bd40844009804e00640078441004200b422f884b100e0022016c00700061b12013c02d004e003c220802b0c1900b60138019001e1104003800300420044015845f109a1f8482c81b925121ffc77a402b800e000c36840279466003c00c8021096e) (ReplayFast.packedGroup 2 0x140018609000240c2002d0330003000400680610016003c0088009000e000c00b802d003a0284002801508062034aa4859b0922007c009818328fe1e743cf883f108a00642a79059087e12a43fb81670266141437290670e1e1dbc3ba85cd0732006a00cc00f002e004c0048001001a00ec00a8403003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36247 : (runProg 6 (evenMask 217) (s36247,get4 s36247 0) p36247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h30 h34 h36 h38 h44 h55 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u22 := (R u30 (R u21 (R u18 Z1100 18) 21) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36247 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7772 u104 104),(R u1 Z9 1)⟩,⟨(R Z798 u8 8),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1817,(R Z6464 u104 104),Z1817,Z1817⟩,⟨Z2764,Z7023,Z2764,Z2764⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3789,Z7845,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z5353 u36 36),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2140 u44 44),(R (R Z6643 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4024 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1358 u82 82) u94 94),Z5969,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2395,Z6760,Z2395,Z2395⟩,⟨Z3198,Z7283,Z3198,Z3198⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4738 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R Z6143 u44 44) u108 108),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6892,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3322,(R Z7432 u55 55),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7790,(R u65 Z34 65)⟩,⟨(R Z825 u72 72),(R (R Z4887 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1894 101),Z6483,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R (R Z7046 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z348 u72 72),Z3837,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1162 21),(R (R Z5433 u22 22) u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2220 u108 108),(R Z6665 u55 55),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7179,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4300 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1388 91),Z6014,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R (R Z6786 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3247,(R Z7335 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z715,(R (R Z4761 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1591 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,Z6916,Z2641,Z2641⟩,⟨Z3375,(R (R Z7471 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R Z7810 u55 55) u104 104),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),(R Z5089 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),Z6585,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2874,Z7070,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1208,(R Z5670 u36 36),Z1208,Z1208⟩,⟨(R u101 Z2316 101),(R Z6702 u55 55),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R Z7230 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R u91 Z1422 91),Z6066,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2458 u44 44),Z6850,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3272,(R Z7371 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z739,(R (R Z4793 u8 8) u72 72),Z739,Z739⟩,⟨Z1641,(R Z6261 u104 104),Z1641,Z1641⟩,⟨(R Z2668 u36 36),Z6943,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z7487,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z182,Z3743,(R (R Z7829 u44 44) u108 108),Z182⟩,⟨Z1021,Z5196,Z1021,Z1021⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6611 u104 104),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),(R Z7116 u55 55),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z497,(R (R (R Z3992 u8 8) u22 22) u72 72),Z497,Z497⟩,⟨Z1254,(R Z5871 u120 120),Z1254,Z1254⟩,⟨Z2365,Z6739,Z2365,Z2365⟩,⟨(R u121 Z3150 121),(R Z7266 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z669,Z4672,Z669,Z669⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6096 u55 55),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2519 121),Z6869,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3296,Z7388,Z3296,Z3296⟩⟩,⟨⟨Z765,(R (R Z4826 u8 8) u72 72),Z765,Z765⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z6319 u104 104),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2699 u120 120),Z7006,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3475,(R (R Z7668 u44 44) u108 108),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7777 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6469,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7027,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z296 u72 72),Z3810,Z7850,(R Z296 u72 72)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),(R Z5369 u120 120),(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z6647 u44 44) u55 55) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),Z7159,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4032 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),Z5994,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2406,Z6767,Z2406,Z2406⟩,⟨(R Z3208 u94 94),(R Z7288 u55 55),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z689,(R (R Z4745 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1559 27),Z6158,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6897,Z2594,Z2594⟩,⟨Z3327,Z7458,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3633,(R Z7796 u55 55),(R (R Z87 u82 82) u98 98)⟩,⟨(R u65 Z872 65),(R (R Z4895 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1898 101),(R Z6488 u55 55),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,Z7050,Z2847,Z2847⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1182,(R (R Z5464 u22 22) u36 36),Z1182,Z1182⟩,⟨(R u37 Z2278 37),Z6680,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7184,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z593,(R Z4320 u22 22),Z593,Z593⟩,⟨(R u91 Z1392 91),(R Z6022 u55 55),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2435,Z6790,Z2435,Z2435⟩,⟨Z3259,Z7339,Z3259,Z3259⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4767 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1598 91),Z6211,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R (R Z6925 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3382,Z7475,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R Z7816 u104 104),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z5102,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),(R Z6593 u55 55),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2878,Z7077,Z2878,Z2878⟩⟩,⟨⟨Z462,Z3884,Z462,Z462⟩,⟨(R (R Z1224 u8 8) u22 22),Z5736,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2325,Z6713,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z7234,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z637,(R Z4500 u120 120),Z637,Z637⟩,⟨(R u91 Z1426 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,Z6855,Z2471,Z2471⟩,⟨Z3277,(R (R Z7375 u55 55) u104 104),Z3277,Z3277⟩⟩,⟨⟨Z749,(R (R (R Z4800 u8 8) u22 22) u72 72),Z749,Z749⟩,⟨Z1651,(R (R Z6266 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2677,(R Z6974 u104 104),Z2677,Z2677⟩,⟨Z3439,Z7654,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3749,Z7833,(R Z189 u72 72)⟩,⟨Z1033,(R Z5248 u36 36),Z1033,Z1033⟩,⟨(R u57 Z2080 57),(R (R Z6622 u55 55) u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2937 121),Z7140,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z506,(R (R Z4000 u8 8) u72 72),Z506,Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5919,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z6743,Z2374,Z2374⟩,⟨(R u30 Z3168 30),(R (R Z7270 u55 55) u104 104),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z673,Z4692,Z673,Z673⟩,⟨(R u30 Z1503 30),Z6104,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u121 Z2532 121),Z6873,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3303,Z7392,Z3303,Z3303⟩⟩,⟨⟨Z772,(R (R Z4835 u8 8) u72 72),Z772,Z772⟩,⟨(R (R Z1786 u33 33) u36 36),Z6325,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7010 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3495,(R (R Z7672 u44 44) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R Z7781 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z809,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z809,Z809⟩,⟨(R u37 Z1880 37),Z6474,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,(R Z7032 u55 55),Z2796,Z2796⟩⟩,⟨⟨Z317,Z3817,Z317,Z317⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z5378 u36 36) u120 120),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2170,(R (R Z6652 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z7163,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4040 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z6000 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6773,Z2414,Z2414⟩,⟨(R Z3233 u55 55),(R Z7292 u55 55),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z699,(R (R Z4750 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1566 27),Z6172,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2619 u55 55),Z6901,(R Z2619 u55 55),(R Z2619 u55 55)⟩,⟨Z3351,(R Z7463 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z91 1)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R Z4902 u8 8) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1903 101),(R (R Z6573 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),Z7059,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,(R (R Z5470 u22 22) u36 36),Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z6690,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,Z7190,Z3074,Z3074⟩⟩,⟨⟨Z605,(R Z4348 u22 22),Z605,Z605⟩,⟨(R u27 Z1398 27),Z6030,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R Z6821 u104 104),Z2443,Z2443⟩,⟨Z3264,(R (R Z7363 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z727,(R (R (R Z4774 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨(R u30 Z1609 30),Z6224,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2651,Z6929,Z2651,Z2651⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3713,(R (R (R Z7821 u44 44) u55 55) u108 108),(R (R Z162 u2 2) u8 8)⟩,⟨Z995,Z5127,Z995,Z995⟩,⟨(R u101 Z1999 101),Z6598,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2917 57),Z7081,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z475,(R (R Z3976 u8 8) u72 72),Z475,Z475⟩,⟨Z1229,(R (R Z5770 u36 36) u120 120),Z1229,Z1229⟩,⟨Z2342,Z6727,Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4548,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z6082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2485 u104 104),(R Z6859 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3282,(R (R Z7380 u44 44) u108 108),Z3282,Z3282⟩⟩,⟨⟨Z754,(R (R (R Z4806 u8 8) u22 22) u72 72),Z754,Z754⟩,⟨(R Z1655 u94 94),Z6270,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2687,Z6978,Z2687,Z2687⟩,⟨Z3446,(R Z7658 u55 55),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3756,Z7837,(R Z193 u72 72)⟩,⟨(R Z1037 u82 82),(R Z5315 u22 22),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u121 Z2106 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R Z7146 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z510,(R (R Z4008 u8 8) u72 72),Z510,Z510⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨Z2378,Z6747,Z2378,Z2378⟩,⟨(R u30 Z3177 30),(R (R Z7274 u44 44) u108 108),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4718 u120 120),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1510 30),Z6109,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u34 Z2553 34),Z6878,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨(R Z3312 u120 120),(R Z7397 u55 55),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z776,(R (R Z4840 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1791 u33 33),Z6337,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u101 Z2732 101),(R Z7015 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3515,(R Z7676 u55 55),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3603,Z7786,(R u65 Z30 65)⟩,⟨Z816,(R (R Z4883 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 Z1890 101),Z6478,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2800 u120 120),Z7038,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3829,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),Z5397,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2209,Z6659,Z2209,Z2209⟩,⟨(R u121 Z2981 121),(R Z7168 u55 55),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,(R (R Z4048 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1383 91),Z6005,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,(R Z6777 u55 55),Z2421,Z2421⟩,⟨Z3240,Z7301,Z3240,Z3240⟩⟩,⟨⟨Z706,(R (R Z4756 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1584 91),(R Z6201 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R (R Z6910 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3357,(R Z7467 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R Z7804 u104 104),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R Z5078 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),Z6578,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,Z7063,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1198 u85 85),(R Z5588 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2307 101),(R Z6696 u55 55),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,Z7197,Z3093,Z3093⟩⟩,⟨⟨(R Z614 u108 108),Z4436,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1402 27),Z6043,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2450,Z6825,Z2450,Z2450⟩,⟨Z3268,Z7367,Z3268,Z3268⟩⟩,⟨⟨Z733,(R (R Z4787 u8 8) u72 72),Z733,Z733⟩,⟨(R u30 Z1622 30),Z6246,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2658,(R (R Z6939 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3413,Z7483,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3721,(R (R (R Z7825 u44 44) u55 55) u108 108),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1005 18),(R Z5148 u36 36),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R (R Z6603 u44 44) u104 104) u108 108),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u57 Z2929 57),Z7112,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,(R (R Z3984 u8 8) u72 72),Z486,Z486⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5847 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2353 u38 38),Z6731,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3142 121),Z7262,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z648,(R Z4584 u36 36),Z648,Z648⟩,⟨(R u30 (R u21 Z1456 21) 30),Z6092,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u57 Z2490 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3290,Z7384,Z3290,Z3290⟩⟩,⟨⟨Z759,(R (R (R Z4811 u8 8) u22 22) u72 72),Z759,Z759⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2695 u120 120),(R (R Z7002 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3465,(R Z7663 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z247,Z3763,Z7841,Z247⟩,⟨(R u21 Z1057 21),Z5328,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u34 Z2122 34),(R (R Z6638 u44 44) u108 108),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2945 121),(R (R Z7150 u55 55) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4016 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1354 u82 82) u94 94),Z5963,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2382,(R Z6756 u104 104),Z2382,Z2382⟩,⟨Z3187,Z7278,Z3187,Z3187⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z4733 u8 8) u72 72),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1519 30),(R Z6137 u104 104),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z6882,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨(R Z3316 u120 120),Z7428,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z784,(R (R Z4847 u8 8) u72 72),Z784,Z784⟩,⟨Z1811,Z6457,Z1811,Z1811⟩,⟨(R Z2748 u85 85),(R (R Z7019 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3522,Z7682,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3546,(R Z7773 u104 104),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z799 u8 8),(R (R Z4856 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1854,(R (R Z6465 u44 44) u108 108),Z1854,Z1854⟩,⟨(R Z2774 u38 38),Z7024,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z290,Z3791,(R Z7846 u55 55),Z290⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5357,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2150,(R (R Z6644 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2951 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z532 27),(R (R Z4026 u8 8) u72 72),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1362 27),Z5970,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3201,Z7284,Z3201,Z3201⟩⟩,⟨⟨Z686,(R (R Z4739 u8 8) u72 72),Z686,Z686⟩,⟨(R u30 (R Z1526 u22 22) 30),Z6145,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z6893 u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3323,Z7433,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7793,(R u65 Z62 65)⟩,⟨(R Z827 u72 72),(R (R Z4888 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1895 101),Z6484,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2805 u120 120),Z7047,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3839,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1173 u55 55),(R Z5437 u22 22),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2221 u108 108),(R Z6666 u55 55),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7180 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4304,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1389 91),Z6016,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,Z6787,Z2432,Z2432⟩,⟨Z3251,(R (R Z7336 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4762 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1592 91),(R (R Z6208 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,Z6917,Z2642,Z2642⟩,⟨Z3376,(R (R (R Z7472 u44 44) u55 55) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R Z7811 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),(R Z5090 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z6588,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2875,(R Z7074 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1210,(R Z5689 u120 120),Z1210,Z1210⟩,⟨(R u101 Z2317 101),Z6708,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R (R Z7231 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z630,(R Z4474 u36 36),Z630,Z630⟩,⟨(R u91 Z1423 91),Z6067,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2460 u44 44),Z6851,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3273,(R Z7372 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z742,(R (R (R Z4795 u8 8) u72 72) u120 120),Z742,Z742⟩,⟨Z1642,(R Z6262 u104 104),Z1642,Z1642⟩,⟨(R Z2670 u36 36),(R Z6944 u55 55),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3433,(R Z7488 u55 55),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3745,(R (R (R Z7830 u44 44) u55 55) u108 108),Z183⟩,⟨Z1022,Z5201,Z1022,Z1022⟩,⟨(R u57 Z2067 57),(R Z6614 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),(R Z7137 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z500,(R (R Z3994 u8 8) u72 72),Z500,Z500⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5882,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R Z6740 u104 104),Z2367,Z2367⟩,⟨Z3155,(R Z7267 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z670,(R Z4680 u120 120),Z670,Z670⟩,⟨(R Z1496 u94 94),Z6100,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2523 121),Z6870,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3297,Z7389,Z3297,Z3297⟩⟩,⟨⟨Z768,(R (R Z4827 u8 8) u72 72),Z768,Z768⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z6321 u44 44) u108 108),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2700,(R Z7007 u55 55),Z2700,Z2700⟩,⟨Z3488,(R (R Z7669 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R Z7778 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z804,(R (R (R Z4860 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R (R Z1868 u98 98) u108 108),Z6470,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7029 u55 55),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z297 u72 72),Z3811,(R Z7851 u55 55),(R Z297 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z5373 u36 36),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6648 u44 44) u55 55) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),Z7160,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1376 27),Z5996,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2408,Z6770,Z2408,Z2408⟩,⟨(R Z3209 u94 94),Z7289,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4746 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1560 27),(R Z6162 u55 55),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2615 u55 55),Z6898,(R Z2615 u55 55),(R Z2615 u55 55)⟩,⟨Z3337,Z7460,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R (R (R Z7797 u44 44) u104 104) u108 108),Z88⟩,⟨(R (R Z878 u82 82) u85 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z6490,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R Z7051 u55 55),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1183,(R (R Z5467 u22 22) u36 36),Z1183,Z1183⟩,⟨(R u37 Z2281 37),(R Z6682 u55 55),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7185,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z596,(R Z4322 u22 22),Z596,Z596⟩,⟨(R u91 Z1393 91),(R Z6024 u55 55),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,(R Z6791 u55 55),Z2437,Z2437⟩,⟨Z3260,Z7340,Z3260,Z3260⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1603,Z6214,Z1603,Z1603⟩,⟨Z2647,Z6926,Z2647,Z2647⟩,⟨Z3384,Z7476,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R (R Z7818 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z985,(R Z5117 u36 36),Z985,Z985⟩,⟨(R u101 Z1996 101),(R Z6594 u55 55),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2879,Z7078,Z2879,Z2879⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5747 u120 120),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7235,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4512,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),(R (R Z6075 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2477,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2477,Z2477⟩,⟨Z3278,(R (R Z7377 u44 44) u108 108),Z3278,Z3278⟩⟩,⟨⟨Z751,(R (R (R Z4801 u8 8) u22 22) u72 72),Z751,Z751⟩,⟨Z1652,(R (R Z6267 u44 44) u108 108),Z1652,Z1652⟩,⟨Z2681,(R (R Z6975 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3441,Z7655,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3750,Z7834,(R Z190 u72 72)⟩,⟨Z1034,Z5256,Z1034,Z1034⟩,⟨(R u121 Z2093 121),(R (R Z6629 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),Z7141,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z507,(R (R Z4002 u8 8) u72 72),Z507,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5927 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2375,Z6744,Z2375,Z2375⟩,⟨Z3172,(R Z7271 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u30 Z674 30),(R Z4710 u120 120),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1504 30),Z6105,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2537,Z6874,Z2537,Z2537⟩,⟨Z3306,Z7394,Z3306,Z3306⟩⟩,⟨⟨Z773,(R (R Z4836 u8 8) u72 72),Z773,Z773⟩,⟨(R (R Z1787 u33 33) u36 36),Z6328,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7011 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3496,Z7673,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,Z7782,(R u65 Z27 65)⟩,⟨Z810,(R (R Z4869 u8 8) u72 72),Z810,Z810⟩,⟨(R u37 Z1885 37),Z6475,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,Z7033,Z2797,Z2797⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3823,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1148,(R Z5379 u36 36),Z1148,Z1148⟩,⟨Z2188,Z6654,Z2188,Z2188⟩,⟨(R u121 Z2978 121),Z7164,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4042 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R (R Z6001 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2416,Z6774,Z2416,Z2416⟩,⟨Z3234,Z7298,Z3234,Z3234⟩⟩,⟨⟨Z701,(R (R Z4752 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1570 27),Z6186,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,Z6902,Z2621,Z2621⟩,⟨Z3352,(R Z7464 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R (R (R Z7801 u44 44) u55 55) u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R Z4903 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1904 101),(R (R Z6574 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2855 u120 120),(R Z7060 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3862,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1195 u85 85),(R Z5488 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2294 37),Z6692,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),(R Z7194 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z608,(R Z4368 u22 22),Z608,Z608⟩,⟨(R u27 Z1399 27),Z6034,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,(R (R Z6822 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3265,Z7364,Z3265,Z3265⟩⟩,⟨⟨Z728,(R (R Z4777 u8 8) u72 72),Z728,Z728⟩,⟨(R u30 Z1618 30),(R Z6226 u55 55),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2652,(R Z6930 u55 55),Z2652,Z2652⟩,⟨Z3390,Z7480,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3716,(R (R Z7822 u44 44) u108 108),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1001 18),(R Z5128 u36 36),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z2000 101),Z6600,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2921 57),Z7109,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z3978 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1232,(R (R Z5775 u36 36) u120 120),Z1232,Z1232⟩,⟨Z2345,Z6728,Z2345,Z2345⟩,⟨(R u121 Z3136 121),Z7259,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4564 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6861 u55 55) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3283,(R (R (R Z7381 u44 44) u55 55) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z755,(R (R (R Z4807 u8 8) u22 22) u72 72),Z755,Z755⟩,⟨(R Z1656 u94 94),Z6274,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2688,Z6979,Z2688,Z2688⟩,⟨Z3447,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3757,(R Z7838 u55 55),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1038 u82 82),(R Z5316 u22 22),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u121 Z2109 121),(R (R Z6633 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),(R Z7147 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z511,(R (R (R Z4010 u8 8) u36 36) u72 72),Z511,Z511⟩,⟨(R u30 (R u18 Z1318 18) 30),Z5958,(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2379,Z6748,Z2379,Z2379⟩,⟨(R u30 Z3178 30),(R (R Z7275 u44 44) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z678,(R Z4720 u120 120),Z678,Z678⟩,⟨(R u30 Z1512 30),Z6122,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u18 Z2554 18),(R Z6879 u55 55),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3313,Z7425,Z3313,Z3313⟩⟩,⟨⟨Z777,(R (R Z4843 u8 8) u72 72),Z777,Z777⟩,⟨Z1797,Z6338,Z1797,Z1797⟩,⟨(R u101 Z2734 101),(R (R Z7016 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3517,Z7678,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3604,Z7787,(R u65 Z31 65)⟩,⟨Z819,(R (R Z4884 u8 8) u72 72),Z819,Z819⟩,⟨(R u101 Z1891 101),Z6479,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2801 u120 120),Z7041,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3830,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1154,Z5398,Z1154,Z1154⟩,⟨Z2214,Z6662,Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z7169,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z570,(R Z4132 u22 22),Z570,Z570⟩,⟨(R u91 Z1384 91),Z6006,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,Z6778,Z2427,Z2427⟩,⟨Z3241,Z7303,Z3241,Z3241⟩⟩,⟨⟨Z708,(R (R Z4757 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1585 91),(R Z6202 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z6911,Z2630,Z2630⟩,⟨Z3359,(R (R Z7468 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R (R Z7806 u55 55) u104 104),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),Z5079,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1958,Z6581,Z1958,Z1958⟩,⟨Z2871,Z7064,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,(R Z5615 u36 36),Z1199,Z1199⟩,⟨(R u101 Z2310 101),Z6698,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z7199,Z3096,Z3096⟩⟩,⟨⟨(R Z615 u108 108),(R Z4456 u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1403 27),Z6044,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,Z6826,Z2451,Z2451⟩,⟨Z3269,(R Z7368 u55 55),Z3269,Z3269⟩⟩,⟨⟨Z735,(R (R Z4788 u8 8) u72 72),Z735,Z735⟩,⟨Z1626,Z6247,Z1626,Z1626⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,⟨Z3415,(R Z7484 u55 55),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z175,Z3722,(R (R Z7826 u44 44) u108 108),Z175⟩,⟨Z1006,(R Z5151 u36 36),Z1006,Z1006⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),Z7113,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z489,(R (R Z3986 u8 8) u72 72),Z489,Z489⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5848 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),Z6732,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7263 u55 55),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z665,Z4616,Z665,Z665⟩,⟨(R u21 Z1461 21),(R Z6093 u55 55),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2493 57),(R (R Z6866 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3291,Z7385,Z3291,Z3291⟩⟩,⟨⟨Z760,(R (R (R Z4812 u8 8) u22 22) u72 72),Z760,Z760⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6286 u55 55),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u120 120),Z7003,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3469,(R Z7664 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3784,(R Z7842 u55 55),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5345,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u34 Z2134 34),(R (R Z6640 u44 44) u108 108),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u57 Z2947 57),(R Z7151 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4018 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1355 u82 82) u94 94),Z5965,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2388,(R (R Z6757 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3192,Z7280,Z3192,Z3192⟩⟩,⟨⟨Z682,(R (R Z4734 u8 8) u72 72),Z682,Z682⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z6139 u104 104),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2568,(R Z6883 u55 55),Z2568,Z2568⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩,⟨⟨Z787,(R (R (R Z4849 u8 8) u36 36) u72 72),Z787,Z787⟩,⟨Z1812,Z6458,Z1812,Z1812⟩,⟨Z2753,(R (R (R Z7020 u44 44) u55 55) u108 108),Z2753,Z2753⟩,⟨Z3524,(R Z7683 u55 55),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R (R Z7774 u55 55) u104 104),(R u65 Z19 65)⟩,⟨(R Z801 u8 8),(R (R Z4857 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6466 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7025 u55 55),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3792,(R Z7848 u55 55),(R Z294 u72 72)⟩,⟨Z1137,(R Z5363 u36 36),Z1137,Z1137⟩,⟨Z2162,(R (R (R Z6645 u44 44) u55 55) u108 108),Z2162,Z2162⟩,⟨(R u57 Z2952 57),(R (R (R Z7156 u44 44) u55 55) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4028 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1368 27),Z5982,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2403,(R Z6762 u55 55),Z2403,Z2403⟩,⟨(R Z3206 u94 94),(R Z7285 u55 55),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u30 Z687 30),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1554 27),Z6146,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6894 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3325,(R Z7453 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7794 u55 55),(R u65 Z63 65)⟩,⟨(R Z828 u72 72),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1896 101),(R Z6486 u55 55),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2843,Z7048,Z2843,Z2843⟩⟩,⟨⟨(R Z350 u72 72),Z3840,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1180,(R (R Z5439 u22 22) u120 120),Z1180,Z1180⟩,⟨Z2222,Z6674,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7181 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4308,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1390 91),Z6018,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,Z6788,Z2433,Z2433⟩,⟨Z3257,Z7337,Z3257,Z3257⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1596 91),Z6209,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,Z6923,Z2644,Z2644⟩,⟨Z3378,(R (R Z7473 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z7814 u104 104),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),(R Z5091 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),Z6590,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2876,(R (R Z7075 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1219,(R Z5710 u36 36),Z1219,Z1219⟩,⟨(R u101 Z2320 101),(R Z6709 u55 55),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),Z7232,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z631,Z4486,Z631,Z631⟩,⟨(R u91 Z1424 91),Z6068,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,Z6852,Z2464,Z2464⟩,⟨Z3274,(R Z7373 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z744,(R (R Z4796 u8 8) u72 72),Z744,Z744⟩,⟨Z1649,(R Z6264 u104 104),Z1649,Z1649⟩,⟨Z2675,Z6945,Z2675,Z2675⟩,⟨Z3436,(R Z7652 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z187,Z3746,(R (R Z7831 u44 44) u108 108),Z187⟩,⟨Z1025,(R Z5210 u22 22),Z1025,Z1025⟩,⟨(R u57 Z2070 57),(R Z6618 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2935 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z501,(R (R Z3996 u8 8) u72 72),Z501,Z501⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5891,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,(R (R Z6741 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3158,(R Z7268 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨(R (R Z1498 u85 85) u94 94),Z6101,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2525 121),Z6871,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3300,(R Z7390 u55 55),Z3300,Z3300⟩⟩,⟨⟨Z770,(R (R (R Z4828 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z6322 u44 44) u108 108),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u37 Z2706 37),Z7008,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3489,(R (R Z7670 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7779 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z806,(R (R (R Z4861 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6472,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2786,Z7030,Z2786,Z2786⟩⟩,⟨⟨Z298,Z3813,(R Z7852 u55 55),Z298⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5375 u36 36),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2168 u98 98),(R (R Z6649 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2975 121),(R Z7161 u55 55),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z5997 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,(R Z6771 u104 104),Z2409,Z2409⟩,⟨(R Z3210 u94 94),(R Z7290 u55 55),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u30 Z691 30),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1564 27),Z6166,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u55 55),(R Z6899 u55 55),(R Z2616 u55 55),(R Z2616 u55 55)⟩,⟨Z3339,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u1 Z89 1)⟩,⟨(R u18 Z898 18),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1901 101),(R Z6569 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,Z7052,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z411 1),Z3859,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1184,(R (R Z5468 u22 22) u36 36),Z1184,Z1184⟩,⟨(R u37 Z2284 37),(R Z6684 u55 55),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,(R Z7186 u55 55),Z3052,Z3052⟩⟩,⟨⟨Z602,(R Z4324 u22 22),Z602,Z602⟩,⟨Z1394,Z6026,Z1394,Z1394⟩,⟨Z2438,Z6792,Z2438,Z2438⟩,⟨Z3262,(R Z7341 u55 55),Z3262,Z3262⟩⟩,⟨⟨Z724,(R (R Z4772 u8 8) u72 72),Z724,Z724⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,⟨Z2648,Z6927,Z2648,Z2648⟩,⟨Z3385,(R Z7477 u55 55),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R (R Z7819 u44 44) u108 108),Z141⟩,⟨Z989,Z5118,Z989,Z989⟩,⟨(R u101 Z1997 101),(R Z6596 u55 55),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2880 u55 55),Z7079,(R Z2880 u55 55),(R Z2880 u55 55)⟩⟩,⟨⟨Z469,Z3891,Z469,Z469⟩,⟨(R (R Z1227 u8 8) u22 22),Z5750,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2330,(R Z6723 u104 104),Z2330,Z2330⟩,⟨(R u57 Z3118 57),(R Z7236 u55 55),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4520,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z6078,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6857 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3279,(R (R Z7378 u44 44) u108 108),Z3279,Z3279⟩⟩,⟨⟨Z752,(R (R (R Z4802 u8 8) u22 22) u72 72),Z752,Z752⟩,⟨(R Z1653 u94 94),(R (R Z6268 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2682,Z6976,Z2682,Z2682⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z191,Z3752,(R Z7835 u55 55),Z191⟩,⟨Z1035,Z5261,Z1035,Z1035⟩,⟨(R u121 Z2100 121),(R (R Z6630 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7144,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z508,(R (R Z4004 u8 8) u72 72),Z508,Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5943,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z6745,Z2376,Z2376⟩,⟨(R u30 Z3173 30),(R (R Z7272 u44 44) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z675,(R Z4712 u120 120),Z675,Z675⟩,⟨(R u30 Z1506 30),Z6106,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2541,Z6875,Z2541,Z2541⟩,⟨Z3309,(R Z7395 u55 55),Z3309,Z3309⟩⟩,⟨⟨Z774,(R (R Z4838 u8 8) u72 72),Z774,Z774⟩,⟨(R (R Z1788 u33 33) u36 36),Z6333,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7012 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3508,Z7674,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3599,Z7783,(R u65 Z28 65)⟩,⟨Z813,(R (R (R Z4872 u8 8) u72 72) u120 120),Z813,Z813⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6476,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2798,(R Z7034 u55 55),Z2798,Z2798⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3827,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1149 21),(R Z5380 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2193 u44 44),Z6657,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),(R Z7165 u55 55),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4044 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6775,Z2418,Z2418⟩,⟨(R Z3236 u55 55),(R Z7299 u104 104),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z702,(R (R (R Z4753 u8 8) u22 22) u72 72),Z702,Z702⟩,⟨(R u27 Z1571 27),Z6198,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z6908,Z2623,Z2623⟩,⟨Z3353,(R Z7465 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),Z4945,(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨(R u101 Z1939 101),(R (R Z6575 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2856 u120 120),(R (R Z7061 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨(R Z1196 u85 85),(R (R Z5490 u22 22) u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2296 37),(R Z6693 u55 55),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3076 u44 44),(R (R Z7195 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z612,Z4424,Z612,Z612⟩,⟨(R u27 Z1400 27),Z6038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,Z6823,Z2445,Z2445⟩,⟨Z3266,Z7365,Z3266,Z3266⟩⟩,⟨⟨Z729,(R (R (R Z4784 u8 8) u22 22) u72 72),Z729,Z729⟩,⟨(R u30 Z1620 30),(R Z6228 u55 55),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2654,Z6934,Z2654,Z2654⟩,⟨Z3403,(R Z7481 u55 55),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3718,(R (R Z7823 u44 44) u108 108),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1002 18),(R Z5134 u120 120),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z2009 u104 104),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2923 57),(R Z7110 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z481 u2 2),(R (R Z3980 u8 8) u72 72),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1238,(R Z5776 u36 36),Z1238,Z1238⟩,⟨Z2348,(R Z6729 u55 55),Z2348,Z2348⟩,⟨(R u121 Z3137 121),Z7260,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z645,(R Z4568 u36 36),Z645,Z645⟩,⟨(R u30 Z1451 30),Z6086,(R u30 Z1451 30),(R u30 Z1451 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6863 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3284,(R (R Z7382 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨Z757,(R (R (R Z4808 u8 8) u22 22) u72 72),Z757,Z757⟩,⟨Z1657,Z6277,Z1657,Z1657⟩,⟨Z2689,(R Z6980 u55 55),Z2689,Z2689⟩,⟨Z3449,(R Z7661 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3760,Z7839,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1040,(R Z5320 u22 22),Z1040,Z1040⟩,⟨Z2112,(R (R Z6634 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R Z7148 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,(R (R (R Z4012 u8 8) u36 36) u72 72),Z512,Z512⟩,⟨(R u30 (R u18 Z1324 18) 30),Z5961,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2380,Z6749,Z2380,Z2380⟩,⟨Z3179,(R (R (R Z7276 u44 44) u55 55) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u30 Z679 30),Z4726,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1513 30),Z6134,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6880,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨(R Z3314 u120 120),(R Z7426 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z778,(R (R (R Z4845 u8 8) u72 72) u120 120),Z778,Z778⟩,⟨Z1799,Z6339,Z1799,Z1799⟩,⟨(R u101 Z2738 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3519,Z7679,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,Z7788,(R u65 Z32 65)⟩,⟨Z822,(R (R (R Z4885 u8 8) u72 72) u120 120),Z822,Z822⟩,⟨(R u101 Z1892 101),Z6481,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2802 u120 120),Z7044,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z346,Z3833,Z346,Z346⟩,⟨Z1156,(R Z5431 u22 22),Z1156,Z1156⟩,⟨(R Z2217 u108 108),Z6663,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7170 u55 55),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z576,(R Z4256 u22 22),Z576,Z576⟩,⟨(R u91 Z1385 91),Z6009,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,Z6784,Z2429,Z2429⟩,⟨Z3245,Z7304,Z3245,Z3245⟩⟩,⟨⟨Z710,(R (R (R Z4758 u8 8) u36 36) u72 72),Z710,Z710⟩,⟨(R u91 Z1586 91),(R Z6204 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6912,Z2632,Z2632⟩,⟨Z3372,(R (R Z7469 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R Z7807 u104 104),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z5081,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),Z6582,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2872,Z7065,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,(R Z5653 u36 36),Z1201,Z1201⟩,⟨(R u101 Z2311 101),Z6700,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),(R Z7200 u55 55),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),Z4464,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1404 27),Z6054,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R Z6827 u55 55),Z2455,Z2455⟩,⟨Z3270,Z7369,Z3270,Z3270⟩⟩,⟨⟨Z737,(R (R (R Z4789 u8 8) u36 36) u72 72),Z737,Z737⟩,⟨Z1631,Z6257,Z1631,Z1631⟩,⟨Z2662,Z6941,Z2662,Z2662⟩,⟨Z3417,Z7485,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3724,(R (R Z7827 u44 44) u108 108),Z177⟩,⟨Z1008,(R Z5155 u36 36),Z1008,Z1008⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6605 u104 104),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2931 121),Z7114,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z492,(R (R Z3988 u8 8) u72 72),Z492,Z492⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5869 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2355 u38 38),Z6733,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),Z7264,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z666,(R Z4660 u120 120),Z666,Z666⟩,⟨(R u21 Z1467 21),(R Z6094 u55 55),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u57 Z2499 57),(R (R (R Z6867 u44 44) u55 55) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3293,(R Z7386 u55 55),Z3293,Z3293⟩⟩,⟨⟨Z761,(R (R Z4819 u8 8) u72 72),Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6288 u55 55),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2697,Z7004,Z2697,Z2697⟩,⟨Z3470,(R (R Z7665 u55 55) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3786,Z7843,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5348 u120 120),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u34 Z2135 34),(R (R Z6641 u44 44) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2948 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4020 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1356 u94 94),Z5966,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2389,Z6758,Z2389,Z2389⟩,⟨Z3195,(R Z7281 u55 55),Z3195,Z3195⟩⟩,⟨⟨(R u30 Z683 30),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R (R Z6141 u44 44) u108 108),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨Z2578,Z6886,Z2578,Z2578⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩,⟨⟨Z790,(R (R Z4852 u8 8) u72 72),Z790,Z790⟩,⟨Z1813,Z6459,Z1813,Z1813⟩,⟨Z2754,(R (R Z7021 u44 44) u108 108),Z2754,Z2754⟩,⟨Z3525,(R Z7685 u55 55),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R (R Z7776 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z802 u8 8),(R (R Z4858 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z6468 u44 44) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7026,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z295 u72 72),Z3799,(R Z7849 u55 55),(R Z295 u72 72)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),Z5366,(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6646 u44 44) u55 55) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4030 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z5993,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2404,Z6763,Z2404,Z2404⟩,⟨(R Z3207 u94 94),Z7287,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4744 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1558 27),Z6154,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6896,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3326,(R (R Z7454 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7795,(R u65 Z66 65)⟩,⟨(R Z829 u72 72),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1897 101),(R Z6487 u55 55),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2845,Z7049,Z2845,Z2845⟩⟩,⟨⟨Z352,Z3841,Z352,Z352⟩,⟨Z1181,(R Z5443 u22 22),Z1181,Z1181⟩,⟨Z2276,Z6678,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7182,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z592,Z4312,Z592,Z592⟩,⟨(R u91 Z1391 91),(R Z6021 u55 55),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2434,Z6789,Z2434,Z2434⟩,⟨Z3258,Z7338,Z3258,Z3258⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4766 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1597 91),Z6210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,(R Z6924 u104 104),Z2645,Z2645⟩,⟨Z3380,Z7474,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R (R Z7815 u55 55) u104 104),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R Z5095 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z6592,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2877,Z7076,Z2877,Z2877⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5734 u120 120),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2322 101),(R Z6710 u55 55),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7233,Z3105,Z3105⟩⟩,⟨⟨Z634,(R Z4498 u120 120),Z634,Z634⟩,⟨(R u91 Z1425 91),(R Z6070 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2465,Z6853,Z2465,Z2465⟩,⟨Z3275,(R Z7374 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z747,(R (R (R Z4799 u8 8) u22 22) u72 72),Z747,Z747⟩,⟨Z1650,(R (R Z6265 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2676,Z6973,Z2676,Z2676⟩,⟨Z3437,(R (R Z7653 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3747,(R (R (R Z7832 u44 44) u55 55) u108 108),(R Z188 u72 72)⟩,⟨Z1032,Z5247,Z1032,Z1032⟩,⟨(R u57 Z2074 57),(R (R Z6621 u55 55) u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2936 121),Z7139,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z504,(R (R Z3998 u8 8) u72 72),Z504,Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5918,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2371,Z6742,Z2371,Z2371⟩,⟨Z3160,(R Z7269 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z672,Z4688,Z672,Z672⟩,⟨(R u30 Z1501 30),Z6102,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u121 Z2529 121),(R Z6872 u55 55),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,Z7391,Z3302,Z3302⟩⟩,⟨⟨Z771,(R (R (R Z4834 u8 8) u72 72) u120 120),Z771,Z771⟩,⟨Z1765,(R (R Z6323 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u37 Z2708 37),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3491,(R (R (R Z7671 u44 44) u55 55) u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R (R (R Z7780 u44 44) u55 55) u108 108),(R u65 Z24 65)⟩,⟨Z807,(R (R (R Z4862 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨(R u37 Z1879 37),Z6473,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z7031,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),(R Z5376 u36 36),(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6651 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),Z7162,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4038 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z5998 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,(R (R Z6772 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3211,Z7291,Z3211,Z3211⟩⟩,⟨⟨Z698,(R (R Z4748 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1565 27),Z6170,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2618,Z6900,Z2618,Z2618⟩,⟨Z3341,(R Z7462 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z90 1)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R (R Z4900 u8 8) u72 72) u120 120),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1902 101),(R Z6570 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2853 u120 120),Z7056,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,(R (R (R Z5469 u22 22) u36 36) u120 120),Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6689,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3073 u44 44),Z7187,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z603,(R (R Z4332 u22 22) u36 36),Z603,Z603⟩,⟨(R u27 Z1397 27),Z6028,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z6820,Z2439,Z2439⟩,⟨Z3263,(R Z7362 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z726,(R (R Z4773 u8 8) u72 72),Z726,Z726⟩,⟨(R u30 Z1608 30),Z6222,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2649,Z6928,Z2649,Z2649⟩,⟨Z3386,Z7478,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z149,Z3708,(R (R Z7820 u44 44) u108 108),Z149⟩,⟨(R u18 Z992 18),(R Z5123 u120 120),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1998 101),Z6597,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2881 u55 55),(R Z7080 u55 55),(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨Z472,(R (R Z3974 u8 8) u72 72),Z472,Z472⟩,⟨Z1228,(R (R Z5757 u36 36) u120 120),Z1228,Z1228⟩,⟨Z2341,(R (R Z6724 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u57 Z3123 57),(R Z7257 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4540 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z6080,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6858 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3281,(R (R Z7379 u44 44) u108 108),Z3281,Z3281⟩⟩,⟨⟨Z753,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z753,Z753⟩,⟨(R Z1654 u94 94),Z6269,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2683,Z6977,Z2683,Z2683⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3754,Z7836,(R Z192 u72 72)⟩,⟨(R Z1036 u82 82),(R Z5314 u22 22),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u121 Z2102 121),(R (R Z6631 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z509,(R (R Z4006 u8 8) u72 72),Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5954,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2377,(R Z6746 u55 55),Z2377,Z2377⟩,⟨(R u30 Z3174 30),(R (R Z7273 u44 44) u108 108),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z676,(R Z4716 u120 120),Z676,Z676⟩,⟨(R u30 Z1507 30),Z6108,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6877,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨(R Z3311 u120 120),Z7396,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z775,(R (R (R Z4839 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨(R (R Z1789 u33 33) u36 36),Z6335,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u101 Z2729 101),(R (R Z7014 u55 55) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3512,Z7675,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3602,Z7784,(R u65 Z29 65)⟩,⟨Z815,(R (R Z4874 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 Z1889 101),Z6477,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2799,(R Z7036 u55 55),Z2799,Z2799⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3828,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1150 21),(R Z5381 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2207,Z6658,Z2207,Z2207⟩,⟨(R u121 Z2980 121),Z7167,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R (R Z4046 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1382 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,Z6776,Z2420,Z2420⟩,⟨(R Z3237 u55 55),(R (R Z7300 u44 44) u108 108),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨Z704,(R (R Z4755 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1580 91),Z6199,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R Z6909 u104 104),Z2626,Z2626⟩,⟨Z3355,(R (R Z7466 u55 55) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7803 u104 104),(R u1 Z100 1)⟩,⟨Z936,(R Z5073 u22 22),Z936,Z936⟩,⟨(R u101 Z1940 101),Z6577,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2857 u120 120),Z7062,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1197 u85 85),(R Z5492 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2304 101),(R Z6694 u55 55),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,Z7196,Z3089,Z3089⟩⟩,⟨⟨(R Z613 u108 108),Z4428,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1401 27),Z6041,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2449,Z6824,Z2449,Z2449⟩,⟨Z3267,Z7366,Z3267,Z3267⟩⟩,⟨⟨Z732,(R (R Z4786 u8 8) u72 72),Z732,Z732⟩,⟨(R u30 Z1621 30),Z6245,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2656,(R Z6938 u104 104),Z2656,Z2656⟩,⟨Z3408,Z7482,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3719,(R (R Z7824 u44 44) u108 108),(R (R Z165 u2 2) u36 36)⟩,⟨(R u18 Z1003 18),Z5141,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z2019,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2019,Z2019⟩,⟨(R u57 Z2926 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z3982 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1249 u120 120),(R (R Z5783 u36 36) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2351 u38 38),Z6730,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3138 121),Z7261,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z647,(R (R Z4576 u36 36) u120 120),Z647,Z647⟩,⟨(R u30 (R u21 Z1455 21) 30),Z6090,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2488,(R (R Z6864 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3289,Z7383,Z3289,Z3289⟩⟩,⟨⟨Z758,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z758,Z758⟩,⟨(R Z1658 u94 94),Z6278,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2693,(R Z7001 u104 104),Z2693,Z2693⟩,⟨Z3463,(R Z7662 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3762,(R Z7840 u55 55),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1041 u82 82),(R Z5325 u22 22),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2117,(R (R Z6636 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R Z7149 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4014 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u30 (R u18 Z1325 18) 30),Z5962,(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2381,Z6752,Z2381,Z2381⟩,⟨Z3186,(R (R Z7277 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z680,Z4732,Z680,Z680⟩,⟨(R u30 Z1516 30),Z6136,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u34 (R u18 Z2560 18) 34),(R Z6881 u55 55),(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨(R Z3315 u120 120),(R (R Z7427 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z783,(R (R Z4846 u8 8) u72 72),Z783,Z783⟩,⟨Z1801,(R Z6343 u55 55),Z1801,Z1801⟩,⟨(R u101 Z2740 101),(R (R Z7018 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3521,(R Z7680 u55 55),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7789 u55 55),(R u65 Z33 65)⟩,⟨(R Z824 u72 72),(R (R Z4886 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1893 101),Z6482,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2803 u120 120),(R Z7045 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3835,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1160 21),(R Z5432 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2219 u108 108),Z6664,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7176,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z582,Z4292,Z582,Z582⟩,⟨(R u91 Z1387 91),Z6010,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R Z6785 u104 104),Z2430,Z2430⟩,⟨Z3246,Z7334,Z3246,Z3246⟩⟩,⟨⟨Z712,(R (R Z4759 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1590 91),(R (R Z6205 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z6915 u55 55),Z2639,Z2639⟩,⟨Z3373,(R (R Z7470 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7808 u104 104),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R Z5084 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),Z6583,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2873,Z7067,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,(R Z5659 u120 120),Z1206,Z1206⟩,⟨(R u101 Z2313 101),(R Z6701 u55 55),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z7229,Z3100,Z3100⟩⟩,⟨⟨(R Z617 u108 108),Z4468,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1421 91),Z6065,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2456 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3271,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z738,(R (R Z4792 u8 8) u72 72),Z738,Z738⟩,⟨Z1640,Z6258,Z1640,Z1640⟩,⟨Z2665,Z6942,Z2665,Z2665⟩,⟨Z3420,(R Z7486 u55 55),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z181,Z3742,(R (R (R Z7828 u44 44) u55 55) u108 108),Z181⟩,⟨Z1014,(R Z5179 u120 120),Z1014,Z1014⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6609 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),Z7115,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z496,(R (R (R Z3990 u8 8) u22 22) u72 72),Z496,Z496⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5870 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2358,Z6736,Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z668,Z4668,Z668,Z668⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6095 u55 55),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u121 Z2516 121),(R (R Z6868 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,Z7387,Z3294,Z3294⟩⟩,⟨⟨Z764,(R (R (R Z4822 u8 8) u72 72) u120 120),Z764,Z764⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6317 u104 104),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2698 u120 120),Z7005,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3472,(R (R Z7667 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3787,(R Z7844 u55 55),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5352,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u34 Z2137 34),(R (R Z6642 u44 44) u108 108),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u57 Z2949 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4022 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1357 u82 82),Z5968,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2392,Z6759,Z2392,Z2392⟩,⟨Z3196,Z7282,Z3196,Z3196⟩⟩,⟨⟨Z684,(R (R Z4737 u8 8) u72 72),Z684,Z684⟩,⟨(R u30 (R Z1524 u22 22) 30),(R (R Z6142 u44 44) u108 108),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R Z2588 u98 98),Z6889,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3321,Z7431,Z3321,Z3321⟩⟩,⟨⟨Z796,(R (R Z4853 u8 8) u72 72),Z796,Z796⟩,⟨Z1814,Z6460,Z1814,Z1814⟩,⟨Z2758,Z7022,Z2758,Z2758⟩,⟨Z3539,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36247 ok36247)
