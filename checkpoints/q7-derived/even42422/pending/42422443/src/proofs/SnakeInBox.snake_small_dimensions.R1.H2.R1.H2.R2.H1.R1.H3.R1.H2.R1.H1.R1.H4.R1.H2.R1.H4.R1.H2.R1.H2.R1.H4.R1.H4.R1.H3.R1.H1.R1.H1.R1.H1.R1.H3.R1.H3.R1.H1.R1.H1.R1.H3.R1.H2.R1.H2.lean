import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 9445804952201567518828) (lf 57349)) (node (lf 10920940892388331929608) (lf 136352327729216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13960290440) (lf 9395658764) (lf 13960290440) (lf 13960290440)) (node (lf 131407344877742) (lf 7674638245168773726220) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 6641602571436743295004) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254360342678) (lf 1044923081459916832) (lf 135254360342678) (lf 135254360342678)) (node (lf 991351) (lf 8707709957593427836942) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897410068490) (lf 878294296917508126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 9297996777246626889772) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 1112518864292118608) (lf 8657838161) (lf 8657838161)) (node (lf 141304358887647) (lf 103364830920736) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793629) (lf 98966515908636) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 1135032463845720164) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835915945) (lf 846751501434454024) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326221) (lf 140752387571806) (lf 3326221) (lf 3326221)))) (node (node (node (lf 873787397950750854) (lf 3342685) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 101716705222793) (lf 17047388286) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 1112518859728715788) (lf 1925339) (lf 1925339)) (node (lf 62129722695729) (lf 8560226075896518934540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 9297996768450533867548) (lf 105564995961004) (lf 105564995961004)) (node (lf 16846151899) (lf 2023494) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 9445795893325266255886) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 1026927929504596020) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528610971) (lf 1008916279371497518) (lf 138001528610971) (lf 138001528610971)) (node (lf 15504023779) (lf 5682227753418909384712) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 8707709967489032486944) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863954589) (lf 139648580960286) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 1144037459111051360) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 8781695088973470040072) (lf 15906726115) (lf 15906726115)) (node (lf 3326241) (lf 8781587024572645507120) (lf 3326241) (lf 3326241)))) (node (node (node (lf 747680011046158471) (lf 3309929) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12684992653) (lf 17046683760) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 1062927585371848718) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 6936669404126758780942) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 1736843) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 1116978477548830748) (lf 1515701) (lf 1515701)) (node (lf 69825364418591) (lf 999897535378866224) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 140747824168986) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 123159530528864) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 109964048597056) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 7674485120582419595272) (lf 16443613413) (lf 16443613413)) (node (lf 116061638510497148122693696) (lf 8781713116566119088160) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 11611218083) (lf 13423181868) (lf 11611218083) (lf 11611218083)) (node (lf 106115691421873) (lf 630578722608611336) (lf 106115691421873) (lf 106115691421873)) (node (lf 13429788191944845590572) (lf 9445372553860781031436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359031) (lf 8781713131959281877052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 122891) (lf 3391859) (lf 122891) (lf 122891)) (node (lf 131403519221903) (lf 1117009266021957656) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698586323) (lf 1062934181702950938) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 9530032142) (lf 8121131109) (lf 8121131109))) (node (node (lf 31338296188937) (lf 16913031292) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564823) (lf 1117009267095699496) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 135803645329478) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 1071941381092065306) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 138551552344176) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 9372062987713613070400) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454243941) (lf 8560009900915381501960) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157563659344150720) (lf 130854501072956) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 6912598055) (lf 102266661453876) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545760) (lf 936823497270362120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856929895) (lf 7674566187574735667212) (lf 62129856929895) (lf 62129856929895)) (node (lf 3260741) (lf 8560289163674697580624) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 15034024032) (lf 11879653543) (lf 11879653543)) (node (lf 127557309112456) (lf 806241099718197260) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946281) (lf 8781442889593360089100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593105864873598986) (lf 3383707) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 91882494649641645491191848) (lf 774704905331245084) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885273) (lf 1062947929088426016) (lf 8120885273) (lf 8120885273)) (node (lf 2040055) (lf 999877188910628878) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 109962438205480) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 9298023798844391161900) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490641) (lf 1112518865231642718) (lf 141302345490641) (lf 141302345490641)) (node (lf 140203773386943) (lf 127554087092256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342732825) (lf 14228357148) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 136352864600176) (lf 1564735) (lf 1564735)) (node (lf 128108474212521) (lf 1044909887320539144) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260687) (lf 130857722298476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 125359358771296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15906513101) (lf 1153057303689166860) (lf 15906513101) (lf 15906513101)) (node (lf 70926084153425) (lf 8560289126291302236172) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14295441555) (lf 13087604776) (lf 14295441555) (lf 14295441555)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 1126021967331868826) (lf 16577708126) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056315) (lf 720660607472500762) (lf 2056315) (lf 2056315))) (node (node (lf 10478020867438799962124) (lf 1008911878976176192) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126003273486450842) (lf 900822192135553076) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504007331) (lf 6936606350433440595976) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590897) (lf 1062937480237989920) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 106113677893785) (lf 102265856147496) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 9150621013826612281444) (lf 17114325179) (lf 17114325179)) (node (lf 1126030764565946594) (lf 9445804897225986129928) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3457321) (lf 8781695110963702595632) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972293469052934) (lf 3260781) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025420) (lf 954855490180153368) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 16577151002) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 8707556835206096961550) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 15033524320) (lf 10671562903) (lf 10671562903)) (node (lf 466983) (lf 109961766895646) (lf 466983) (lf 466983)) (node (lf 140202833862875) (lf 1112518862144634928) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 8560081968405024210970) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165839) (lf 138552693776508) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221912093) (lf 1135023667215827008) (lf 35738221912093) (lf 35738221912093)) (node (lf 61029808365639) (lf 84671522357256) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002305) (lf 11811733552) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15369412771) (lf 11543642156) (lf 15369412771) (lf 15369412771)) (node (lf 141300197744801) (lf 693629112828510216) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127639725) (lf 6936669403027247153164) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391803) (lf 1062963868517138502) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410598) (lf 9150593950447406153752) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 10737836064) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 129751902421006) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 711654512359882780) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 1026913081534218280) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 135805256138822) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609606910140) (lf 8707800036183045177370) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122606218076303) (lf 95667712540696) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 138552693817468) (lf 106115557138605) (lf 106115557138605)) (node (lf 62129454243881) (lf 103363220307976) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326211) (lf 15570108486) (lf 3326211) (lf 3326211))) (node (node (lf 15503532199) (lf 12080513076) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1112511162878771208) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 8781370831999322030092) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211591) (lf 8707908152260916215888) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 16644636792) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 98415686500364) (lf 876635) (lf 876635)) (node (lf 70926084202601) (lf 8781496932788888633356) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95667109314694) (lf 3506559) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124835161333661736) (lf 8264925057125391384604) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956272664) (lf 1153057305031344160) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2039929) (lf 1152999578522927118) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 1116999921246863400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 1026930677746794540) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668560) (lf 1112518865902731368) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881518900173848766) (lf 792721500045443104) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625612834976808796184) (lf 10469900316) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341807) (lf 1117015867118256224) (lf 4228341807) (lf 4228341807)) (node (lf 1049465172316979368) (lf 8191291192222633558024) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195163) (lf 936845484885590064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 139653010145376) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 9529876494) (lf 5436465223) (lf 5436465223)) (node (lf 111225898279995991999184944) (lf 8707908114877520871436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14295474329) (lf 12080734260) (lf 14295474329) (lf 14295474329)) (node (lf 1532083) (lf 8265105201110486532124) (lf 1532083) (lf 1532083)) (node (lf 191321466421276) (lf 16577822828) (lf 191321466421276) (lf 191321466421276)) (node (lf 8523833451) (lf 96767358402586) (lf 8523833451) (lf 8523833451))) (node (node (lf 10537361549) (lf 1116998270033264704) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026797) (lf 1135017069340753972) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 8559919828922833928200) (lf 7852630117) (lf 7852630117)) (node (lf 70926889525313) (lf 8560226086891635212320) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 864779649745649816) (lf 125355600674856) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 1144050653250650224) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 6493893502061884063756) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178801) (lf 936852081955356732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585039) (lf 9150395792063801491480) (lf 61027123585039) (lf 61027123585039)) (node (lf 184725470445649) (lf 84667093377050) (lf 184725470445649) (lf 184725470445649)) (node (lf 2056403) (lf 6936696425724523053070) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 15436177510) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 864783494948585512) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 103366106071100) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067517) (lf 8191201130125690634266) (lf 8658067517) (lf 8658067517))) (node (node (lf 88521357615255) (lf 1144037459983581280) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 9150593972437638709312) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777063) (lf 7674539163777948139528) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 129754184122416) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15369412781) (lf 105564793733166) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728433) (lf 12013600776) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127393965) (lf 8559982881516640485388) (lf 139104127393965) (lf 139104127393965)) (node (lf 3350935) (lf 1062971565098647622) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1206988891270258698) (lf 3424633) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1071961176664227982) (lf 9372062965723380514840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054867) (lf 792721503333777440) (lf 6376054867) (lf 6376054867)) (node (lf 16712114357) (lf 7674638246268285353998) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393353) (lf 109961632899100) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 1116985074618597416) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 135805658841158) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 8707863086577828479002) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 7010483411371519295630) (lf 14228324376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472877) (lf 1026943873765376096) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500738601) (lf 127552476479496) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211529) (lf 122059750096976) (lf 3211529) (lf 3211529))) (node (node (lf 15503581351) (lf 123157785346106) (lf 15503581351) (lf 15503581351)) (node (lf 21744091140) (lf 1071955126732570632) (lf 21744091140) (lf 21744091140)) (node (lf 69826438291503) (lf 9395814412) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342663) (lf 9445795929609149972560) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3195229) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 15034122336) (lf 15637815465) (lf 15637815465)) (node (lf 1925325) (lf 999897532962947084) (lf 1925325) (lf 1925325)) (node (lf 70926084202545) (lf 1062926485121712140) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1237139) (lf 3309953) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 900818891990007836) (lf 106114751766697) (lf 106114751766697)) (node (lf 1007707) (lf 16577331248) (lf 1007707) (lf 1007707)) (node (lf 141303956283625) (lf 8707863079980758712334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214830107) (lf 107213927350316) (lf 2214830107) (lf 2214830107)) (node (lf 11585104751533025091634) (lf 8412724198492798189612) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589553824) (lf 1153051258992459884) (lf 140752589553824) (lf 140752589553824)) (node (lf 70927023841393) (lf 8707655924293503942688) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625756967207516225560) (lf 95668115193886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341871) (lf 9371954913417183887446) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 8707863076682223829000) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 1071953475719970864) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3408231) (lf 10134560903) (lf 10134560903)) (node (lf 15906250925) (lf 15435956326) (lf 15906250925) (lf 15906250925)) (node (lf 6375989319) (lf 1112492471583473678) (lf 6375989319) (lf 6375989319)) (node (lf 974965) (lf 9445795892225754628108) (lf 974965) (lf 974965))) (node (node (lf 116558702772370) (lf 12886040640) (lf 116558702772370) (lf 116558702772370)) (node (lf 11363716799950966136882) (lf 9298167905236374257692) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 17181892736) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 122056126218266) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684894365) (lf 126457260105830) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504349) (lf 109963645943866) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676963) (lf 78074452492296) (lf 15906676963) (lf 15906676963)) (node (lf 70926620958785) (lf 8707863089876363362336) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1008911880453079192) (lf 138549740404776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 135800021213210) (lf 70922862469153) (lf 70922862469153)) (node (lf 68726792429613) (lf 8190993956846249820172) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 1071960072789737532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294652502150) (lf 3441009) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524477583) (lf 109961364242456) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097868) (lf 936833392875012122) (lf 15034097868) (lf 15034097868)) (node (lf 1728691) (lf 8560009904213916385294) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 1597552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 109962437984296) (lf 1564851) (lf 1564851)) (node (lf 1008928926708973726) (lf 1112516663926652988) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768237) (lf 936833390257684506) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357582479) (lf 1135032463510175844) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 1116998268758130752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1108013067185963174) (lf 8781343808202534502408) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1157564759124410592) (lf 114361826410556) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125356406571170) (lf 123156980039726) (lf 125356406571170) (lf 125356406571170)) (node (lf 141300197695649) (lf 846751504722788360) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135037413930401964) (lf 87970325725196) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3547567) (lf 1071984262045827142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112160656171146) (lf 3187075) (lf 112160656171146) (lf 112160656171146)) (node (lf 62125695688749) (lf 9371657643955939688476) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470535) (lf 135800424022048) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 8781442890692871716878) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 85771236016156) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 8264952087519248678956) (lf 8120705081) (lf 8120705081)) (node (lf 794657) (lf 1112516665268830288) (lf 794657) (lf 794657)) (node (lf 115457138711701987074490430) (lf 8781713113267584204826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843072142) (lf 86871887822876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971869) (lf 1135030264822464608) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835916005) (lf 792708305905909768) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195149) (lf 140751448047696) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663433) (lf 14228652096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468229558850871302) (lf 720652909616037900) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 131407411994799) (lf 129751768203276) (lf 131407411994799) (lf 131407411994799)) (node (lf 3260747) (lf 8781713150650979549278) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 10920940896786378440712) (lf 138551351017536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127557309112456) (lf 12013633548) (lf 127557309112456) (lf 127557309112456)) (node (lf 139654017663150) (lf 8191147079233580695564) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9961448981879698046982) (lf 3473789) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 6862963500321660567580) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254830145686) (lf 1044923082466983968) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040503) (lf 8781496933888400261134) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 107212987826206) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 900825490133614636) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 1071971072536854608) (lf 6510223393) (lf 6510223393)) (node (lf 141304358887615) (lf 10737991712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749209) (lf 102265050841116) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 1144039663100477540) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608430249) (lf 8707709954294892953608) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162383) (lf 129757942218856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 128105521225897) (lf 123159664394326) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794187) (lf 1071955127001006092) (lf 1794187) (lf 1794187)) (node (lf 70926084186193) (lf 8707800028486463782924) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161240211) (lf 10604339230) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961000) (lf 8265006121918684200988) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967070875) (lf 13960110160) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 9445804900524521013262) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830093) (lf 1035935128759353396) (lf 2214830093) (lf 2214830093)) (node (lf 855787295844221082) (lf 9150593962542034059310) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772459235) (lf 5903588682303826657288) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743073) (lf 9445579730438756728864) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 106113677910169) (lf 94569274638376) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 9445777875628221857800) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 8560289146082511536176) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (node (lf 7449731087) (lf 1112477079225761818) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 693632412638461966) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 1736899) (lf 2080579607) (lf 2080579607)) (node (lf 1548469) (lf 1144000075715706908) (lf 1548469) (lf 1548469)) (node (lf 105785658228184424664186958) (lf 1112511165563125808) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846250171) (lf 792718201510559770) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022454287) (lf 14228676720) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 1144024269400817728) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611234) (lf 8190993954647226564616) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 116061638501487749844697152) (lf 9445795903220870905888) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 12148088995) (lf 117659287601196) (lf 12148088995) (lf 12148088995)) (node (lf 106115691421857) (lf 639585917299965960) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314358828) (lf 5903651734897633214476) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424567) (lf 9445795918614033694780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 131403384938639) (lf 1144030863786229784) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1062947928685772826) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 114358739402766) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797321) (lf 17046790270) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 9150593959243499175976) (lf 2023615) (lf 2023615)) (node (lf 794719) (lf 135804584968262) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 1153006175592693786) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 87421577519247) (lf 1135043458626453624) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 117661972889686) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500755045) (lf 8707583853505326350344) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 140750105870396) (lf 3162371) (lf 3162371))) (node (node (lf 11342766243) (lf 105565196386356) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595480224) (lf 999873890375589896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574827) (lf 8191075021639542636556) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293509) (lf 8707863116264642429008) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162451) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11342766217) (lf 15302459492) (lf 11342766217) (lf 11342766217)) (node (lf 745551) (lf 1112485874379390988) (lf 745551) (lf 745551)) (node (lf 70926084202605) (lf 846753700457709580) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 81605370723245044522893318) (lf 3408255) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124826914795126824) (lf 9297933718055750565916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 1062937480976498720) (lf 8120967193) (lf 8120967193)) (node (lf 2089207) (lf 1044913185855422478) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 116561320149032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 9371810775139363586092) (lf 12953526425) (lf 12953526425)) (node (lf 123710025113761) (lf 1062977062656868403) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445881521099734106334) (lf 129753110380576) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777241) (lf 123155772080156) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 138551887888496) (lf 4362592315) (lf 4362592315)) (node (lf 136904835670185) (lf 1062924286098456584) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293455) (lf 140753327095916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 15033303136) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 806229005224329230) (lf 14027432077) (lf 14027432077)) (node (lf 70926084153393) (lf 8707863078881247084556) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12147990675) (lf 11543863340) (lf 12147990675) (lf 12147990675)) (node (lf 417827) (lf 116561655595036) (lf 417827) (lf 417827)) (node (lf 8389353501) (lf 15570722920) (lf 8389353501) (lf 8389353501)) (node (lf 8523849851) (lf 7674566195271317061658) (lf 8523849851) (lf 8523849851))) (node (node (lf 10805813403) (lf 1026927930309902400) (lf 10805813403) (lf 10805813403)) (node (lf 1126004372998078618) (lf 9297996781644673400884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8634112179769926238370) (lf 630578719320277000) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590881) (lf 1071944679626948640) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123705863938201) (lf 105564391079976) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1117018059967430756) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 5682236762817187397644) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 8781713125362212110384) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972293469052932) (lf 3309933) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 184725470322766) (lf 792718200235491354) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023651) (lf 9445426598155821203470) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 15033983072) (lf 10268893319) (lf 10268893319)) (node (lf 516135) (lf 900814494748737576) (lf 516135) (lf 516135)) (node (lf 123710025195679) (lf 1071955129416925232) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615725) (lf 8707655920994969059354) (lf 8389615725) (lf 8389615725))) (node (node (lf 52228882915343) (lf 139652205404286) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 1144030866470584384) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118798886) (lf 6493947543058389352456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 114361021104176) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12148121769) (lf 136350985551916) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171377) (lf 806229004821676040) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127590605) (lf 693631313126834188) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522875) (lf 1071971067906097222) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 9298167903037351002136) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 12013797408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 130851414065166) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929289) (lf 756690508633669660) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 9150611973642008690728) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338129) (lf 129754385449030) (lf 6510338129) (lf 6510338129)) (node (lf 1139548161054703804) (lf 8781587012478017601562) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122608365592731) (lf 98966247473176) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 1008923977697722454) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500754985) (lf 9127378952) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 15838576710) (lf 3547567) (lf 3547567))) (node (node (lf 11745419427) (lf 138550545711156) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1044933528968298504) (lf 1859779) (lf 1859779)) (node (lf 69826438324327) (lf 9445453618654073847820) (lf 69826438324327) (lf 69826438324327)) (node (lf 3227975) (lf 8781695128555888640080) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 16913072252) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188972554) (lf 135799081844748) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129856913489) (lf 936825693676290060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95668115988618) (lf 3539327) (lf 95668115988618) (lf 95668115988618)) (node (lf 97318524526761) (lf 783712104586002460) (lf 97318524526761) (lf 97318524526761)) (node (lf 189124053827608) (lf 11811577904) (lf 189124053827608) (lf 189124053827608)) (node (lf 8658034793) (lf 8707800029585975410702) (lf 8658034793) (lf 8658034793))) (node (node (lf 1286173) (lf 878304193461829676) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 109962706419756) (lf 16711622809) (lf 16711622809)) (node (lf 123709957996704) (lf 1112519965414375528) (lf 123709957996704) (lf 123709957996704)) (node (lf 9408965512754617893054) (lf 7674638256163890004000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756950164884652056) (lf 136349911810076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 138552693194864) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129196200) (lf 8560226073697495678984) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277083) (lf 999895880608301104) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764917767) (lf 3457381) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723149) (lf 126459138850916) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 12013649934) (lf 6376005711) (lf 6376005711)) (node (lf 111225344864161882050265136) (lf 8781695091172493295628) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14295670937) (lf 13087703092) (lf 14295670937) (lf 14295670937)) (node (lf 1466531) (lf 9371909845535072895004) (lf 1466531) (lf 1466531)) (node (lf 1567320846489042972) (lf 15973376110) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8523833403) (lf 103364428267546) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861595) (lf 1116999922857476160) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026781) (lf 864793390553235514) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604257418583777378) (lf 8707493781512778776584) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889394241) (lf 8707800039481580060704) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008894837821505688) (lf 126455112319016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 1144052852273938544) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930661) (lf 6936615359831718608908) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211569) (lf 999902477678067772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92369178402950) (lf 3309935) (lf 92369178402950) (lf 92369178402950)) (node (lf 11142328850567662002214) (lf 8265006119719660945432) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 123709085556937) (lf 98416626024474) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 720654010402734094) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 15436636262) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 1008916278968844328) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 135802303070268) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389566573) (lf 8560136011600552755226) (lf 8389566573) (lf 8389566573))) (node (node (lf 88521357615247) (lf 1035953271707844708) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 9298167925027583557696) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143526567) (lf 8191047997842755108872) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751809) (lf 130853695766576) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 98967590600866) (lf 13423198254) (lf 98967590600866) (lf 98967590600866)) (node (lf 141300197728417) (lf 806241099449761800) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930598604) (lf 8707556834106585333772) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3375425) (lf 1071978764487606342) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 9372080980121890029592) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 846775146974248992) (lf 5839151175) (lf 5839151175)) (node (lf 16980549861) (lf 8191147080333092323342) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349897) (lf 116558702665756) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 999913478498795600) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747998) (lf 8707908122574102265882) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191075032088930599054) (lf 123155503644696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 1035951073020133472) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642281) (lf 129751499767816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 15503515783) (lf 12483166266) (lf 15503515783) (lf 15503515783)) (node (lf 21744091140) (lf 806222408020246540) (lf 21744091140) (lf 21744091140)) (node (lf 110621361578709332567834702) (lf 114358605185036) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3162443) (lf 9445804936808404729936) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 1736816) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 1112511163147206668) (lf 1679499) (lf 1679499)) (node (lf 62129856716849) (lf 1071933684510670860) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269907) (lf 10201686040) (lf 1269907) (lf 1269907)) (node (lf 864788446912544936) (lf 9297969746852769595420) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 745499) (lf 12617932860) (lf 745499) (lf 745499)) (node (lf 136905641238713) (lf 8707908115977032499214) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025421) (lf 1135014320024813612) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 8486511174787770613804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 1153057310131617900) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 846764695573987360) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516209176) (lf 14228373534) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341855) (lf 1144031961552912470) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 8781650052977196253192) (lf 7315742819) (lf 7315742819)) (node (lf 3178785) (lf 1153018270220599344) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 136354877866086) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1044933529370951694) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 9445804899425009385484) (lf 1007715) (lf 1007715))) (node (node (lf 116560313385106) (lf 13087801408) (lf 116560313385106) (lf 116560313385106)) (node (lf 1387172460663054386) (lf 9371954881531346681884) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 69825498701911) (lf 846775148047990832) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 127553684439066) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 13422911600) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 1135017069743407162) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081112293) (lf 6493893499862860808200) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926084087873) (lf 9445732852826087604256) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1008911880453062808) (lf 95669054717996) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268288241712) (lf 135805524607027) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788193594314408036) (lf 8559928838321111941132) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 1153024867290366012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109962438312073) (lf 3457393) (lf 109962438312073) (lf 109962438312073)) (node (lf 131403519221927) (lf 1117002668952191000) (lf 131403519221927) (lf 131403519221927)) (node (lf 15034097864) (lf 999897533902471194) (lf 15034097864) (lf 15034097864)) (node (lf 9224480056518695862450) (lf 8707583856803861233678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 16644137080) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 1117002670025932840) (lf 1466535) (lf 1466535)) (node (lf 1144037465621479582) (lf 1112518862949941308) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224768189) (lf 999883785980395546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326807) (lf 126456924340326) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187765) (lf 1135012667536048192) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365787996326) (lf 87970057289736) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 1157564759124410560) (lf 122058407919676) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125356406571176) (lf 11677859886) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197630113) (lf 1112492471180820488) (lf 141300197630113) (lf 141300197630113)) (node (lf 9298226494919463764140) (lf 6493974566855176880140) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178821) (lf 1153049056546455622) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112161729912970) (lf 3219847) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737416622121) (lf 8486258964412544385052) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 936836688792412192) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 846754799969337358) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 107212853608476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825541145) (lf 9297969755648862617644) (lf 3825541145) (lf 3825541145)) (node (lf 8657838161) (lf 1062963868517138483) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 9445795899922336022554) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1318945) (lf 92369446043676) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 1035953272043389028) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659657) (lf 7674638242969750470664) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244301) (lf 127558247841886) (lf 3244301) (lf 3244301))) (node (node (lf 57728186064937) (lf 123158187999296) (lf 57728186064937) (lf 57728186064937)) (node (lf 12027736550504854511622) (lf 806232303625043980) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203773485231) (lf 130851279847436) (lf 140203773485231) (lf 140203773485231)) (node (lf 3293515) (lf 9445804944504986124382) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582280) (lf 139650862661696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15570903176) (lf 9396215820) (lf 15570903176) (lf 15570903176)) (node (lf 139654017630382) (lf 8560081960708442816524) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9961593097067773902854) (lf 3539325) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967255) (lf 1112516662047604768) (lf 8120967255) (lf 8120967255)) (node (lf 974951) (lf 9445579720543152078862) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 1116999920575774750) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 1112519963803762768) (lf 8657838113) (lf 8657838113)) (node (lf 141304358756543) (lf 114359947362336) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528793625) (lf 105563585773596) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298010295745849426076) (lf 126457259884646) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835899593) (lf 936823494653034504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211535) (lf 130857453863016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73733) (lf 3211615) (lf 73733) (lf 73733)) (node (lf 128104984289417) (lf 14362214486) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925259) (lf 1112519959240359948) (lf 1925259) (lf 1925259)) (node (lf 70926084186161) (lf 8781587004781436207116) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10537345171) (lf 13087522846) (lf 10537345171) (lf 10537345171)) (node (lf 105564995944616) (lf 864776897878818844) (lf 105564995944616) (lf 105564995944616)) (node (lf 14698569883) (lf 16577593424) (lf 14698569883) (lf 14698569883)) (node (lf 1121531563521933496) (lf 87971265249306) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093911069) (lf 107214464221236) (lf 4093911069) (lf 4093911069)) (node (lf 1126004373065261234) (lf 9298167915131978907694) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 76974940848136) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743041) (lf 936836688792567840) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123705863954585) (lf 95668786282536) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 9372081019704308629600) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 8781713103371979554824) (lf 16040943843) (lf 16040943843)) (node (lf 3408169) (lf 8707863098672456384560) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1188963496369373188) (lf 3195245) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906218125) (lf 139654620758136) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 10335182874) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7674539167076483022862) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 14362435670) (lf 5838725143) (lf 5838725143)) (node (lf 16443220149) (lf 9298275991627431346204) (lf 16443220149) (lf 16443220149)) (node (lf 105784551419033653416149022) (lf 1044933531652653104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846119099) (lf 7674638252865355120666) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165851) (lf 136353670520952) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 1008922877649223744) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 8559928836122088685576) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 9445804910420125663264) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15369314467) (lf 123156845821996) (lf 15369314467) (lf 15369314467)) (node (lf 106115691323553) (lf 806222407751811080) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127639781) (lf 84671790792716) (lf 139104127639781) (lf 139104127639781)) (node (lf 3473719) (lf 999913472794427462) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 963853890657894424) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 1062934182441615386) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 122055320911886) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410057) (lf 17047249022) (lf 3825410057) (lf 3825410057)) (node (lf 1368215) (lf 9298167911833444024360) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 127550328717363) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606975724) (lf 8191291202118238208026) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122606218076311) (lf 1144050654123114616) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021037) (lf 123159531028576) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 9445453616455050592264) (lf 57731273498665) (lf 57731273498665)) (node (lf 3252619) (lf 13959299142) (lf 3252619) (lf 3252619))) (node (node (lf 11745435815) (lf 13423247412) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933327044768) (lf 999897532694511624) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 8560009903114404757516) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342661) (lf 8781650092559614853200) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 15436677222) (lf 15637749927) (lf 15637749927)) (node (lf 876623) (lf 846775145632071692) (lf 876623) (lf 876623)) (node (lf 62129856946257) (lf 8191201122429109239820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 7084333436405832597532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 189124053827670) (lf 1112518861070893088) (lf 189124053827670) (lf 189124053827670)) (node (lf 2023655) (lf 1062927584633339918) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 1035935127954047016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 116561655726124) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 1062977067421630568) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106302) (lf 130852622024736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 125354795368476) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 1008923978503028822) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425608) (lf 1071931485487415304) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326223) (lf 140753461313646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 136354475212896) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 720654009127665678) (lf 15906480269) (lf 15906480269)) (node (lf 62129454063665) (lf 8781650055176219508748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295670931) (lf 13087637548) (lf 14295670931) (lf 14295670931)) (node (lf 417811) (lf 109961632677916) (lf 417811) (lf 417811)) (node (lf 8389402653) (lf 16577790056) (lf 8389402653) (lf 8389402653)) (node (lf 8389615723) (lf 8560009910810986151962) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521223397517) (lf 1035935129564659776) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 1153009474127577120) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454621) (lf 13423149096) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 1117019159479058534) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930667) (lf 5903597691702104670220) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 9445795912016963928112) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189316623) (lf 8264925054926368129048) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271053890756686) (lf 846775146571595802) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 15301959780) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 8264916056523206393896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 1153019922709741616) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067565) (lf 8781442897289941483546) (lf 8658067565) (lf 8658067565))) (node (node (lf 86441664369572614550798358) (lf 117655261069323) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 963875880890449984) (lf 68723839311901) (lf 68723839311901)) (node (lf 108203214755541699262988326) (lf 6936669400828223897608) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 122057602613296) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15369347241) (lf 138550008840236) (lf 15369347241) (lf 15369347241)) (node (lf 106115557171361) (lf 693629117391912968) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127590573) (lf 7674539165976971395084) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277117) (lf 1153035862406725702) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1206980094170578948) (lf 3375481) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176731410574) (lf 9371954879332323426328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16376307922) (lf 16577200160) (lf 16376307922) (lf 16376307922)) (node (lf 16712114405) (lf 140747018862606) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780617) (lf 878296495806578716) (lf 10805780617) (lf 10805780617)) (node (lf 1515577) (lf 1035920280788975656) (lf 1515577) (lf 1515577)) (node (lf 8657838175) (lf 135805524607046) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609204256956) (lf 9445669799132769419290) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 122606218043535) (lf 105563317338136) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 117661166862422) (lf 139101174472885) (lf 139101174472885)) (node (lf 66528037642341) (lf 114358336749576) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 15972810822) (lf 3383707) (lf 3383707))) (node (node (lf 15503515811) (lf 105565599039546) (lf 15503515811) (lf 15503515811)) (node (lf 2654308) (lf 1112516660436992008) (lf 2654308) (lf 2654308)) (node (lf 61030076833839) (lf 96766418878476) (lf 61030076833839) (lf 61030076833839)) (node (lf 3260743) (lf 9445777915210640457808) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 17047289982) (lf 12416589993) (lf 12416589993)) (node (lf 1679555) (lf 936847138179645452) (lf 1679555) (lf 1679555)) (node (lf 62129856913457) (lf 999876089399001100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 3178881) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 6862999529118679597084) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 12013928496) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 9445669792535699652622) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888236557) (lf 116561320181804) (lf 18143888236557) (lf 18143888236557)) (node (lf 9150449853405299277976) (lf 1117002670294368300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589668512) (lf 1153057309863182440) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 8191147090228696973344) (lf 2105473) (lf 2105473))) (node (node (lf 87046201075363972919820312) (lf 138548935098396) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 139652204839024) (lf 8523341883) (lf 8523341883)) (node (lf 1117020815994978472) (lf 8707800026287440527368) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490077) (lf 1044931877553094704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3539301) (lf 4765048839) (lf 4765048839)) (node (lf 12685025453) (lf 15301738596) (lf 12685025453) (lf 12685025453)) (node (lf 7449747535) (lf 16577052686) (lf 7449747535) (lf 7449747535)) (node (lf 111225898279995991730552880) (lf 9445777877827245113356) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14295670941) (lf 12483387450) (lf 14295670941) (lf 14295670941)) (node (lf 1466515) (lf 1008892085954936860) (lf 1466515) (lf 1466515)) (node (lf 191323345469468) (lf 16577839214) (lf 191323345469468) (lf 191323345469468)) (node (lf 17114833147) (lf 10335338522) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186381) (lf 1135014321366990912) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132963) (lf 8781280757807751200776) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926621089889) (lf 8781587015776552484896) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8265006124671624773784) (lf 11275206696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 9372081032898448162936) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722662957) (lf 639588117598289932) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309873) (lf 1044938474622861372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 109961364447366) (lf 3342703) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122137102) (lf 963880281621315608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159329734856) (lf 135800021368858) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 917515) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1026930677478359080) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 999902483382517820) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389500989) (lf 8707709964190497603610) (lf 8389500989) (lf 8389500989))) (node (node (lf 105014166282395) (lf 125357412712548) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 9371954901322555981888) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365787996386) (lf 8559982879317617229832) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224555201) (lf 140749300564016) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125355869667490) (lf 14228504622) (lf 125355869667490) (lf 125355869667490)) (node (lf 106115288670369) (lf 846751500763291656) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135037413930598572) (lf 8781343810401557757964) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440961) (lf 1153043558988234822) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 7895918118056491204636) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 1112492472791433248) (lf 6376054855) (lf 6376054855)) (node (lf 16980549845) (lf 8560081961807954444302) (lf 16980549845) (lf 16980549845))) (node (node (lf 828750302635278472) (lf 116561320050716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 794705) (lf 1112511167710609488) (lf 794705) (lf 794705)) (node (lf 115457138711704186634747966) (lf 8781695098869074690074) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843104918) (lf 10201464856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103915996946589) (lf 123158725001312) (lf 103915996946589) (lf 103915996946589)) (node (lf 13282196226605860044900) (lf 130851011411976) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 129756331606096) (lf 3326217) (lf 3326217))) (node (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387799623) (lf 806229005090111500) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 110620845065368920025317422) (lf 122055186694156) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195211) (lf 8707908159957497610334) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 16644735096) (lf 15637881001) (lf 15637881001)) (node (lf 1794243) (lf 1112516660705427468) (lf 1794243) (lf 1794243)) (node (lf 70926084186217) (lf 1152998479011299340) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1728659) (lf 13087473688) (lf 1728659) (lf 1728659)) (node (lf 864788446912544936) (lf 7084387479601361141788) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 16577429564) (lf 6376087579) (lf 6376087579)) (node (lf 141303956185273) (lf 8781695092272004923406) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 116561320198190) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559963) (lf 9298167914032467279916) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 1153057310265835630) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808625) (lf 8191201133424225517600) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88521357631641) (lf 117658348077086) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 9298194964217533874272) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 9445732839631948070920) (lf 8255283307) (lf 8255283307)) (node (lf 3211553) (lf 8191291214212866113584) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 16643981424) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 1112516660839645198) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 84671925010446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116560313417874) (lf 1638539) (lf 116560313417874) (lf 116560313417874)) (node (lf 12685090997) (lf 1035913683719208988) (lf 12685090997) (lf 12685090997)) (node (lf 53332690001951) (lf 135801497763888) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 129752707727386) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861581) (lf 136352864755832) (lf 12684861581) (lf 12684861581)) (node (lf 33539064438813) (lf 1008916280579457088) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 6936615357632695353352) (lf 15906709733) (lf 15906709733)) (node (lf 116061638510497148659695712) (lf 8707908125872637149216) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1368227) (lf 102266124582956) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 630578718045208584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429734148749317144620) (lf 8707502790911056789516) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473717) (lf 8707863105269526151228) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 963886878691082264) (lf 105015240155279) (lf 105015240155279)) (node (lf 1522266157846519826) (lf 1112511164086730778) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2007157) (lf 96766553096206) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768329) (lf 16644595832) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466519) (lf 963886879764824104) (lf 1466519) (lf 1466519)) (node (lf 1144037465621446814) (lf 1071960077420576828) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 1044919782925189146) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014166282383) (lf 1117019164512288870) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 1144019866925006912) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720846502) (lf 6936696422425988169736) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1157564759124213952) (lf 127555966140476) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3154452519) (lf 136351119769646) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 135798813409288) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1135037413527748780) (lf 6936696424625011425292) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3195205) (lf 1071986461069115462) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828892453707914) (lf 3375485) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695688745) (lf 756690506821730332) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254830145746) (lf 936836691409895456) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443416757) (lf 8191201123528620867598) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639529) (lf 7084387488397454164012) (lf 8120639529) (lf 8120639529)) (node (lf 6510223393) (lf 1062963873282097232) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985951) (lf 9445804907121590779930) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 18144022470681) (lf 94568469331996) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 125357748256868) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608659625) (lf 8191147077034557440008) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260685) (lf 129757271130206) (lf 3260685) (lf 3260685))) (node (node (lf 57727649128457) (lf 125357211287616) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 720652914179440652) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 140746884644876) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342667) (lf 8781713156148537688168) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3293521) (lf 90119) (lf 90119)) (node (lf 10920940896786848227336) (lf 1736904) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 127557309112456) (lf 16577036300) (lf 127557309112456) (lf 127557309112456)) (node (lf 1144045712696983726) (lf 8707655913298387664908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446953) (lf 954857689471877148) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272537) (lf 1062937480237834272) (lf 6510272537) (lf 6510272537)) (node (lf 974935) (lf 936826793187917838) (lf 974935) (lf 974935))) (node (node (lf 120407194837147) (lf 1134993976845107230) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 864785693971841068) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 1062971569863491678) (lf 70925010214945) (lf 70925010214945)) (node (lf 140204578824415) (lf 122056528871456) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293663) (lf 13423050780) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 1117019164847833190) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899561) (lf 999873890375745544) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244303) (lf 140753058660456) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3244383) (lf 106501) (lf 106501)) (node (lf 128105521160329) (lf 139652339056726) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173263921290) (lf 1153019920293822476) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 62129722499121) (lf 9445669791436188024844) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147957907) (lf 11275427880) (lf 12147957907) (lf 12147957907)) (node (lf 434227) (lf 9150449837458353291292) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 14899634270) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315186360) (lf 6936696432321592819738) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093878285) (lf 1116999922052169780) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 7084387492795500675124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 6493884492663606050824) (lf 15772475619) (lf 15772475619)) (node (lf 70927023611969) (lf 1044923081460072480) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 1035953266137808996) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 9445795890026731372552) (lf 16846282987) (lf 16846282987)) (node (lf 3424553) (lf 8781650074967428808752) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188972292462395396) (lf 3244397) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756686) (lf 12013748250) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007219) (lf 8559982882616152113166) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (node (lf 2007221) (lf 7084324430306089467934) (lf 2007221) (lf 2007221)) (node (lf 105785658228184424664121374) (lf 1112516663121346608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9372081034554964132026) (lf 8191147086930162090010) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022421519) (lf 138552693317756) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311925) (lf 116561118363712) (lf 68723839311925) (lf 68723839311925)) (node (lf 61029942616135) (lf 8707502788712033533960) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 103365904662576) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12148121763) (lf 125355869110316) (lf 12148121763) (lf 12148121763)) (node (lf 141300197744817) (lf 639585921863368712) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307900350637) (lf 6493947545257412608012) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522871) (lf 1044949469739221062) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171595) (lf 3506547) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 1008889886931681304) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 1153057304628690970) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 127552879132686) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 702645114081869848) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 8486529186987256873000) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 127551335628870) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609606975676) (lf 8560226083593100328986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014032031887) (lf 92369177608216) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 14228717680) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 96766150443016) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 14898937926) (lf 3318163) (lf 3318163))) (node (node (lf 11342766215) (lf 123157382692916) (lf 11342766215) (lf 11342766215)) (node (lf 9445602263833815416992) (lf 999873892053663752) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897071) (lf 8707583855704349605900) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162439) (lf 9445732879214366670928) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1638512) (lf 97318121824393) (lf 97318121824393)) (node (lf 647179) (lf 1112492471449255948) (lf 647179) (lf 647179)) (node (lf 62129856946225) (lf 8560136003903971360780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86871016292486) (lf 3473791) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124835161333678120) (lf 954858788983521308) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 189122443132952) (lf 1112519960582537248) (lf 189122443132952) (lf 189122443132952)) (node (lf 2023639) (lf 1071934784022298638) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 107213658914856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 1008916279237279788) (lf 12416524441) (lf 12416524441)) (node (lf 141302345375905) (lf 1062977063395098728) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099733975230) (lf 140748226822176) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 126454307012636) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 1117010369560117334) (lf 8523358271) (lf 8523358271)) (node (lf 1117020816129425576) (lf 1152996279988043784) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162395) (lf 8191201142220318539824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 59927477755949) (lf 138553498501216) (lf 59927477755949) (lf 59927477755949)) (node (lf 129756332400780) (lf 720654013691068430) (lf 129756332400780) (lf 129756332400780)) (node (lf 70926083956785) (lf 9445732841830971326476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12147990681) (lf 13087653934) (lf 12147990681) (lf 12147990681)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 191323345518682) (lf 15839158380) (lf 191323345518682) (lf 191323345518682)) (node (lf 8389615675) (lf 8707583863400931000346) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638235) (lf 107215269527616) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 109963243290676) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 8190984947447971807240) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525345) (lf 8191291205416773091360) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 123708011454617) (lf 123156577386536) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 1135043453861691504) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 78074720927756) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457327) (lf 9445804919216218685488) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026184060943) (lf 8264952076524132401176) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756686) (lf 1112492472388780058) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 15302418532) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 8265006128515753967656) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 103358791122995) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 846761397039104026) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86441664369572064459407374) (lf 1117015862219309152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33538661785629) (lf 1008911877164236864) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777123) (lf 693629114103578632) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 127555160834096) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15369412777) (lf 139649520484396) (lf 15369412777) (lf 15369412777)) (node (lf 106115557105825) (lf 9127223304) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497500845) (lf 8191048000041778364428) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309885) (lf 1044957166320730182) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1206988890263601156) (lf 3408249) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715618958) (lf 1143997876692451352) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 792721498770374688) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 792711604440793102) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416458905) (lf 878304192388087836) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 9150620980841263448104) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 130853897093190) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 8560289133987883630618) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592719) (lf 13423018008) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 1117010368754810966) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129454227497) (lf 122054918258696) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178761) (lf 17180917830) (lf 3178761) (lf 3178761))) (node (node (lf 11745419399) (lf 13423296570) (lf 11745419399) (lf 11745419399)) (node (lf 2654212) (lf 1062947927477813256) (lf 2654212) (lf 2654212)) (node (lf 69826438324271) (lf 103363488743436) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293511) (lf 8781713142954398154832) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 11879653513) (lf 14363033686) (lf 11879653513) (lf 11879653513)) (node (lf 1794253) (lf 1112503466565697548) (lf 1794253) (lf 1794253)) (node (lf 70926084202577) (lf 1044912086343794700) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1812127763) (lf 3211649) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 7084360458003596869660) (lf 106114751783081) (lf 106114751783081)) (node (lf 778331) (lf 11812134960) (lf 778331) (lf 778331)) (node (lf 113643749955258445950943288) (lf 8560289127390813863950) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477275) (lf 1026927928967725100) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 1144024268058640428) (lf 1531963) (lf 1531963)) (node (lf 1153045214564843680) (lf 1071986465699643500) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023841401) (lf 8560081971703559094304) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225564) (lf 139648446742556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 1144052858045317244) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 8560289124092278980616) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 1062946276331012144) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3359079) (lf 9597689991) (lf 9597689991)) (node (lf 11879686285) (lf 136354743648356) (lf 11879686285) (lf 11879686285)) (node (lf 5436465167) (lf 846775145766289422) (lf 5436465167) (lf 5436465167)) (node (lf 111225898279994892218925104) (lf 8781713105571002810380) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 98966516727954) (lf 13087752250) (lf 98966516727954) (lf 98966516727954)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 191323345518620) (lf 17181335680) (lf 191323345518620) (lf 191323345518620)) (node (lf 16980599019) (lf 114359544709146) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813389) (lf 1144019867797536832) (lf 10805813389) (lf 10805813389)) (node (lf 33539064504365) (lf 1008916280176803898) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241507) (lf 9445363544462503018504) (lf 15638241507) (lf 15638241507)) (node (lf 70926621089857) (lf 9445669802431304302624) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1008911880453079196) (lf 136350717116456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 135799081689100) (lf 70922862567457) (lf 70922862567457)) (node (lf 68727060930605) (lf 7674485122781442850828) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326257) (lf 1062952873400778812) (lf 3326257) (lf 3326257)))) (node (node (node (lf 109962438189190) (lf 3375473) (lf 109962438189190) (lf 109962438189190)) (node (lf 11142328850567594819598) (lf 1008916277895102488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027423944) (lf 936833390257528858) (lf 14027423944) (lf 14027423944)) (node (lf 1859763) (lf 8191075022739054264334) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 1138800) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 1035937876733116456) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479638) (lf 1044938479656304700) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792889672658419772) (lf 8781496940485470027802) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326811) (lf 1117018065000661092) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 1026926275673751616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870068535266394278) (lf 8707556831907562078216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 12617039932) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125356406538402) (lf 117659421818926) (lf 125356406538402) (lf 125356406538402)) (node (lf 141300197695665) (lf 846775145363636232) (lf 141300197695665) (lf 141300197695665)) (node (lf 1067481769849749676) (lf 9445426597056309575692) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3522881) (lf 1062977062656868422) (lf 3522881) (lf 3522881)))) (node (node (node (lf 94568470126730) (lf 3539321) (lf 94568470126730) (lf 94568470126730)) (node (lf 35737416622125) (lf 8264852999531353325596) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 87965628260384) (lf 5839052823) (lf 5839052823)) (node (lf 16980549813) (lf 8707655914397899292686) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 963856091493089308) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 900818893063749676) (lf 4362543129) (lf 4362543129)) (node (lf 1056865) (lf 1044949474772582480) (lf 1056865) (lf 1056865)) (node (lf 115457138711704186634616894) (lf 9445777885523826507802) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104910) (lf 136349643374616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971885) (lf 1117015866312949856) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282160193960349040680) (lf 140746616209416) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178765) (lf 130855843250256) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 13423345728) (lf 1384489) (lf 1384489)) (node (lf 1468220762757849094) (lf 1112473779751305228) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 110621361578709332567638062) (lf 127552744914956) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3244363) (lf 8781695136252470034526) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597603) (lf 3293533) (lf 1597603) (lf 1597603)) (node (lf 15637749897) (lf 16913170556) (lf 15637749897) (lf 15637749897)) (node (lf 1925315) (lf 1062947927746248716) (lf 1925315) (lf 1925315)) (node (lf 62129722695761) (lf 8191291194421656813580) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 10470121500) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409704) (lf 900822190524940316) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967070931) (lf 1466438) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8781713106670514438158) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4093878299) (lf 878307492533633076) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 9298276000423524368428) (lf 138001394393243) (lf 138001394393243)) (node (lf 7181492323) (lf 5239505895649074839560) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808609) (lf 8560136014899087638560) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910173) (lf 123155906297886) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 1135030259722092640) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235)) (node (lf 3277089) (lf 8707800048277673082928) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208351879) (lf 3506535) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 16912449648) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1062927584633184270) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 6493947546356924235790) (lf 2023669) (lf 2023669))) (node (node (lf 116560313417880) (lf 1638595) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685090997) (lf 9150620974244193681436) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701855) (lf 1112503468981616688) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816731) (lf 130852219371546) (lf 17114816731) (lf 17114816731))) (node (node (lf 846764701413228684) (lf 117661972848726) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860077) (lf 1026930679088971840) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 639585918575034376) (lf 16443580645) (lf 16443580645)) (node (lf 116061638510497148659564608) (lf 9445777888822361391136) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1859747) (lf 105564659515436) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268019740704) (lf 806221308240166920) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314407980) (lf 8781289767206029213708) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522869) (lf 8781650081564498575420) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106507) (lf 3539313) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 1008922874964869144) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 1112516661644951578) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 103363622961166) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910025) (lf 16912572540) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 1008922876038610984) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 114361222430790) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719085) (lf 1062934181703106586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326799) (lf 136352529055856) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 9298276011418640646208) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 8191075019440519381000) (lf 1908841) (lf 1908841)) (node (lf 1157564758855778496) (lf 129754989428796) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6912548903) (lf 138550143057966) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 936823494652878856) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 720652910891106316) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1153051255569743942) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 9150341751067296202780) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 1112511164489383968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8560136005003482988558) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957988797898440714) (lf 1144000076588236828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639513) (lf 900822191598682156) (lf 8120639513) (lf 8120639513)) (node (lf 8657838113) (lf 1062963869255565392) (lf 8657838113) (lf 8657838113)) (node (lf 141304358985919) (lf 96767761055776) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 35736342749213) (lf 95667980976156) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697964) (lf 1117018065336205412) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835915977) (lf 8781442887394336833544) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 130856782774366) (lf 3293453) (lf 3293453))) (node (node (lf 10920940896786848227366) (lf 12885819456) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15570960585) (lf 1112477078286237708) (lf 15570960585) (lf 15570960585)) (node (lf 139654017663206) (lf 792710504929165324) (lf 139654017663206) (lf 139654017663206)) (node (lf 3178833) (lf 9445795942803289505896) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p36752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13560348067074203540b8431b8c8a12020c3c4d51171017602e88c9030e231418d889a918b440c0c447c982f601a4033817322010c6e033817b00d2061445183a102e2035424388c483130d7444f418780ba05ec46488b90e6613540c3818f031a226c885889e80bb01740c488b880bb1f2418d8f5502f60f8c87e83e505c60e8c02e88f911c6227c38b90a511b619bc35148f982fa226a02ec35d21fa1f2418d817b07ca0e8c06d83e3031213840cd879d10f61de447c814300ca01a46e3805d004e01b247ccf550d92019c3668e77221e23fc38c88f8a21f109420d836f0bb143f618d8f55061a0c2c3e490ff11b6226c38b88e3099a21f624488c48f93443c451431b83120c6c45c435d80d2019408c81231b8d0c6e3ab874f0e2a443c0bd806900ca228c47188d711b643f4341839b0d56197c37b888711162224440887d0f920d7409f90b3113e22d41a082a901f20c6a1aec32d0dae16dc455836f06ba227c45a811905520c6a887c18902f601a40338173099e443c46288b907421d5c0b888db0192122444d510f82f6062487888b8a21b01a4033910785aa0b440b850f180d2019c878418982f606247aa871b220e43144715107a20e228a0c4c715220e05ec034806500ce228c86281730972238c34186ab221a0e3c37b889b110e062417b8889113e1f4c09f832d0775443647186ab0d0601a40bd806702e612e4064817107120e9c45a910b0dee0aa419a889f111622043e481190635442e0348067019205c41c481730972238c80386830d561bdc3e991099112221a883c3b1028244160c190cf220702c44605101914643fe034806721fa3b1c0a18e72a1fb01a40338145029238fa87dc68906221a8287cc49d029603ea803c06900ce0324057817111620e9c1d088b5200e22e287bc7850fbb21ec3ee50f5a0fa0fc2879c3ad04cd43c61d083e505aa05c2877d01d0eed43b601390e700d9253e2c5894ea1d7117c24050e980de439e1f790e58f021f443f250e38756099c1728170a1c31fac4358786a1bf208c43c87fe94c3431445147d78fae1f6444244d582f601a400c8017001a019c0c3817309aa0ebc0b88a611192063c44d41879146061c46441839146060c44d50dd8756099a867c89f219e228a86dc8b911b61c8447150d983d2156286bc39f21ad14d629a865aa15b1a2418890aca1af079414b8266a1ab1a242c386a0a1871a24856502d8ca21b9a498c3ad0c0124a64948930926f07fc166902d0f4524a649489368f7f0ea4861476b8ed61efa15cc2a70571434e45c873711ad434634586b50e15433e0bf88b8a15706b40348065215543362b9893aa19701a40328015017202ec1bc813ea193222443650c791be1cb445c47a990ba1ea2862c06900ce13440b950c380d20ac4360832a92a3376408c8dc4926f24dc39c8950a1831f54438c87310e142fe33986e692531c7c3908928a16701a415890b28f731ea442e887482ef1ee4437417382e60b840bb50bd8ef242ee43d879ca17319dc37350b78cee1ad437350b58ed61f5a859c39d064520f642e883ca1631a2433883070d4142be29085588f7322043dc47c18d821c3a3b6c76d0f820b323d3c8730f4d42b633586a090b7217442d50ab86e604fa854c65305d5429e35a865aa14b00541b580baa1470ac434586c10cb542861198f4686330aa418c4837906e22243d1426d8d6a1c32135c26b05be09b284fc1bd03e91bb615883250c920baa374c6ed0c821ba284ec2b10d760ca284dc6890cda41a284cc2b1064542563449094a12f19d437550658d1241921f3c68d03da14a42ab43e387ce0b441f15095862219bc352509396b22ebc38d8bb0a12319e42a1508f8e9e0e8c387508d826e422e0328078a11303d40b082eaa10f0c2c0d180f4a10b0f5c1e382ea90831f8c2bb87678ece2102841c065048a10b403d5081a0a641fe82b907d908e1f7e43587dea0f70c24114907985be0f7a83bc30d0d4d20463ee887b102141d612a82cd20e71eb443987c292cb1a244a7c3110d4d24c64b2894f0e4e24c2838c309061e06e2837c6410ca211b2836c23700f51ebe42e87aea0d707a42ad506986221a92530c0c9018e1364211802094bf297c530506786261a9a832c3130d492b865708adf090a2b7252fca5f14bb121452e506380ce0242830c50b09b9417e0f885210aad4176336869ea0b701bc82cc28b0ef221ec3d9501980ca406282bc52f004a0fc282ac06f0ecb1dec3b287df07e1414e29785bca0a30c041f0504f9396271c2b689c8a09b01c4259904b8efa4126428881ca08f10a400f8017208b167c213504381da02da820c49f0cb540fe2cf85d6a07b00c481dc24f010d40e6251842680df017c0375037805a011a81ac66b0d45021e0308086a0670044818c22500ad1f9e43c87e6a05f183c2de502d91121f02815c39f04e140a610b8056a04f00c40435025843e015a811c42908ad405e1d786b5202d40863bb878390f21e0a80fc0eb05d5407643c878ea037212c415877ea03310ac03d50178d1613443a3870e814b029401050158d1a07a41755013838a0082808c68b0bfa2bc60f8855c95df2bc45d6856f15dd2bc62b0856515e1403e2b08b88a01b07a42ab500b8ac2146c299500984460844175500785de0cbc1dd50058a36152a801c1c10041294617782f714a1) (ReplayFast.packedGroup 6 0x42a6c5c7bb2242362c7b2915788564232893c50f08b144868938fb71c1608c40139120a2ab03b402a514983fa34aa8a0c24b07620a32893d1351f6309cc12489c89d5303bc17586590901362e03387bb081a362c7548fb71f6210ac8a085bf1092214440e9127022601e2893c40b22a93aa66c587bb1d52044c09280671e4a445621580789d531eec6c58ea908163c0c1d991150282449c215914910f620648aad13709654526215879d2287065c89bc4e108b1449e1d99137081a3f147e485bf108a21ec3ce84ef032d445678183b30f76362c89b91268c730a343d9887b108a18e26c5cf571b16441609291149d531eec7549143022644148a98fb0a20b450c0898ea90f7644140b4914922a710ac84551499e4a045c76c51439eae3aa43dd9137081a18e44248851103a102c25a51058f763aa489b91050766449a89bc22b045e44a680c8fc8a24f103431c8067224b450c42251059d52019c3dd8f251e52449c215822f108a024c43d824b0f660a341da8f2d2037142422c4ea9a0363aa478d81231c153aa6033910502d244a4754811b1bbd441608981271bbe44bc894501b881e10346c58fb71c1608c48824d8b80ce103489a901b076644940a08d8b1c3216fc422887b0f3a1ecc0c8828d0496038c89b8d2a9b1744d480d83b300ce103c20680710efe1de4415887b10961ed43ce85bf051a064412580e31b1644de01b8090a24b449489ac22f045a3862892c067081e1034892887b0f66406c1d9828d0496025401b91351a5644146c551359be244ec89b501b881e449c80d8ddea2631f443c047bb8f7610dc7304cd3881e44c23ddccd308661eec0af8f668f77334c8a08433081a1eec7d98fb71e3605a42df8ecf1092214440e8119081613f4259512d806e418a3cfc8510f3d44a609081171b951eee7819141081a1eec31c4cef90f620623ddc84910a2207467746398b7e3daa15dc2bb10e61eb412b42bb8f861eec166863905753eee00882b699a710dc21a914108661034205913519a63a3c7468e891d2239ec38085bf1092214440e8cef1ca6143426d84a31c86047c27a84b299df102c8a44cd3886a450489a8433081a019c6778fb31f763edc66991290b7e2124428881d225a3c6c2869152a25b10cc7d9840b09fa12cc0898119225e3b3a677c067086a450489a8433225a44e46778d871b1a2f746c7850d0e02454e26d84dd093e023c8a8c03d090133be219914719de3d9a8a3c6e9147d33be21a9141225a019c2869147011e00fc01e8cef0e02453e26d914d89ba127c8a5c68f090133be6788cef220204dc0db51479ed644ec6f8512d9e064504206840b228e13f4896514989fa44f28a3c5bf09fa04948a2c849209212ca8a1c87b0f660a341258092a22b103c2069114a2833d5c89fc22f1ed544ce0329132a27b0494259513980ce44ca89ac40d227216fc422887b100244d289dc023224144e627d912ca26f019c7db82731c32449443d87b3051a0a4412581f7012a004401b8d8b004601bc3bf882b0f9e049c15bc359056e09240e951358a021142892c067224a44ce01b808ea2630484038512d886e3a340338fb708663f448968113023e3b7c897c09b0946042a896c40b09662074428880508a144ae3c087d110121142894cfbb0e023ee2893c40d1e523c6c11785bea24b1de4422840d0b7e362c70c9123804601ba890c40d221d447e347868b09bd447620b911b8d1e1a2c26b484190820fc288cc69b0cb5445e0118046a22b3ca48858dde8f2721443c951138e02136a888c2670c0d443e878806ea21b08d414d510b8daa08cc09391058b7e406e80d8070a207431440f510187920f6417550ff882a106c87ec2b505660082878d01b0b7d416e01181fd20b5438e41587b4a1b713d427b84e31fcd434e0ac815d05d543260ef9004a18f13f422850c59056212a855c30f01e9429621084d8a06b034423f47c18d160ea43e0470f8d161c3a803c3110451253e35586830e3217a437a432385620c8a494c11d1bb5241e86388da91ff00ac44fc06f0ef221ec3b880448ffb1ff4209489b804e221e224887d87de1f263ee88008ee7009c03784490def1e043e8880886470e9c19146a787460f7a351c6890d4513561b480b6899f1a244a7435d90d61dca0c4c6890d4d060e13381f10bfd0036006830b0612014a02ec05d11be06240c1817b06e60f8c1ae818302f61d240c787c886bb017446f835d030605ec3aa90f111450d760c490ff030601741ae817b031e237c1b9874907c50d760c1805d2156237a0c7c42309b6135426b418380ba060c46f418da192221a0c3c87b1089060e0c1817b030e44341ae84cf02f601a4033842302e6135c06a8171074e0e2425c88c91172238c45a818d031e1a0c359889f11361bdc44990b5200d133e38a87d312510d7602e88df06ba061c034817b00ce05cc267910d030623fc7aa875111b621f444d48ff8e2a436c3e9c68920690d760c188e3030e05ec0348067019205c41d388b50d661a0c02e88df07120b8c0b984b911fe1bdc443835d1112227c3e9900691ff1c5446290da91f301a403390e2830f441445c4183830601740c388ff11be1d1c47c48ff82f6061c862805d11fe1d1c28490ff120d23fe02e88df1eaa1a2c46290d311b5060e0c3817b218a060c45c48f982f61462462c3132069)) (q (ReplayFast.packedGroup 6 0x2084146824b234a457c75051a588161b448d0c4ff0965457e284845908324482544cb0719a601e48af83b3234601e41398a8904e6469c8d0515f84e6379c1168a891bce08b413991a707c61ba47a183b50da2457a193c2b1064d468e1168df8960f09cc11791a3076646a403c8cd3234646948d583b3045e09cc2848b070842128c890813f07562a940b882d507b92c1e3808b0709ae0e841ee868f01aa120418686450ca21bac3ac51ab845e09cc54451a987c61ba436a915ea34b0ecc1178273234a14248d451a5a34a46828d4c3e3076608bc1398b06a34708bc6698079009610f413991a923462a260b48a88a353103c206910b1b59468e11782732272468c8d3c5092349468e207840d2346442c69151a58e02136c2518a89827e2a228d1c22f04e60f8c37486d5227637ac1da915f84922c22669c04b08763e2421d840d081608bc78686d50b7e334c4245145881a102c7dd84e1224b1b5415d4fbb88561162680c3b30519334e428881d22bd01e6025843100f23d62585c4f7096521160af8cfe80f3012c21e843100f2398a04bc0ed036501e604b804b087210c4585804b087210c489c8f711ada012c218843b1eee01e4025843110c2019c049824b081a0a343d9887b108a3dd415bc6d50b7d01e603382b7012e023c007807901260994025843110c200f401f83b519a6340267fc067011e00f42868701229a45ba669d099049610346698cff0b7d3406033808f007a34047f8850d0e0245bc26e849f090133fe1da83b1108a21ec3d9828b03fa32947bc8ca31ee60bac28687010d3a1d7a669c33513e520ee439883a856f025c025843908620adc585c15f1ee10ade0258067087210c415b87cd024e387a3e6c113024e047c8978dcc8f6f1f443db478f8582074a15bd139009610c4207840d19fe012c218886108720adc70f8fe30daa44ea15bc04b012e2c2c218878f10c2019c139840f0f9a33f46808e2300e21dfc41587b50f9e0a34148824b03ee0254008803f007a0adc3688ff12202334a3e6c04b161610c4430806704e6103436a85bf108a212443d88510f661f341468291049607dc7dd8094961744e40258431081e10345858cff9a5a442c6ca4b0b809610c421c840f081a2c2c02580970f1e10c443083b50762334c7ba8097009610c489d8e270a1a1c048b784a119f71d74375866b0ebd334e21886c90daa3fc4563c50d0e021d72430c22f1ee91e3e21d8431081e10348d18fee8723086c078805286b31a7417542bba28a16fa153c69d0eb5025e0258431012e3d620c8c8610c79025e025843908623dc40258cfb158e012c669809719fd0376098809b0179025e092912502d20504117840d0daa16fc4218845109221e443d88510f1e1e743d987cd07660d641ab843b087a10c414682910322092c89680dd17c2025c6a840dd85e20e440ee82a701ba0aea892c43d08624494731519d80220752892c3b3045e019420686d5224a16fa839c01103a5334e839804a958f012c21c8431081e10345638b0b9c3e442c7f14ac7809610f4218840f081a2b1c6db910b1d252b1e0258431087a46741d9843b19a6012c218919d11230494206840b045e1b542df86f39092053e428881d0969030609f80f70946026c88f84df02220ac419286510d52120406082d507ba2b1c585839b0d061bcc0a788910f3320bc3cc51a3a21638928cec40f081a3ccc8858de0a0e710c47824cff886210f47314cfb88623dd2669ccfb19fe388c1168cd30efe20ac3da828d049645ac0a08169233a3ba204bc1dd087610f4207840b06ae0d6415482f1072203ec04b9072a3430f8c583519f881e01c28cec1170766103c205822d19a61dfc3bb8779105621e443d87b50f1e1e74146829101f603f40c881dd0722025c17d9073859a41cc12b519b88723dc28ccc52d0b7946163809184a32f1c0420b8419222644842ff815b03e244028cac0270a5e41528c9c4f9096146461dc89fea31f038c024518d881611448c5c4b1231333bc4005187908a21ec40051858eba1d6418683dd02de099426d84210c0545063c087d11012431a895c75d2282180a025c04b1ead0206013912b00dd012e0408f6a8093012c000804881031b54040518385c20f7287ad0530a5e43d2843c0c9210d46063be879f033545fe3ae8759061a0f728bec0d5090145ee0f28268a2a3019c88f84d9011e117c8a851798fba1e728bbc2b1064945d63c788790f3545ce01b80568f431f443d050eb8d1e43aa8b8c5a70b4a196a8b7c15f222545b636a8fc8a2d7019c04951698766065a8b3d10105d61a743b0516583ae0b04175516384922a12894cfd31f9610fc7e24fd3886a10cc7e94b0784922c1a040c0811ead1eee034842681031eec8948080a26b13dc2575129845608bc8949134810302047d891570f763d92889c50d2225458638484daa28703cc10d805aa27f190c32786eaa2431c043014a8984922a2288ac701220b1d7426d875f0d7219ac37540818102044c88280650f7644548904d8b8d760c9231cc3eb0cb5020689f91051e060ecc6c587bb081a18e47b58f650b7e10ac422887b0f3a39840409142a2bf13e425946398766103431c5105a20a44d4207840d1ed616fc425882b0efe01c46f85121824a3c9203cc12d224201e28aec30b07b9456e27384b2a2b303c41755121882e) (q (ReplayFast.packedGroup 6 0xca2389c68b0e251c36345870c821701a4085446b87d211aa03ec06500f901de03280768d4b1a2435246a18d121a8234fc6890d3d1c4634587108ab31a342ac4af18d1a2bc22aec68d0ab915563468554a01b1a3480645578d1a155a2adc68d0ab514ae1f5852a811f019c047407b80ca01ea23ec68f08f911fe347847e89071a3c241509b8b0e426a414c851105142ee17580ef20e30b0405b50558fba1dc2826c6f117613fbe3498a3c9fcb11d420983f70fea21ec3f44fb784b20baa429c82b10a53c7613086009d57044c07681ba99ff03b467f4e8587aa340a741c0db028206ca681c0391a0538361e2825f0545340e01d82ea99ff33fc05c4937a22e011417d89368aeb151c2ba4cff801e014a41bc83703fd33561f8907d0b792c2e02287758fa21dd23c0c7810fa22024225497d844a016a430c6d5096521260169116908b038c27c819a812700b4051404b81263d6402584310c4e3eda40ec21d05d50246033803f04c602423e6c6730dd50aee23084a88183058c1754097804e4152049c04b0126025c8cd804b0126025c7b2409fa25210e421d8fe4812f10c421986271fa1024e025809f00ce03040af808f007a00fc04982bb19fe143402580970876340c7f78d05220218847f591050a1a44040dc87050dfa0bac8b3907106261bac321867315e2163a15dc0c1009610c442280968183012c04f82bb0182044c8af8a8681830aec20580c102821f342708f050766335478e47cd857603041398f05076605bc3e684f913f60f74185830922491f3615d881d04e646143648f0507663a12060c0c1057644cc3e683b3109238347554849a2da21246c247cda2663c945858e8281830aec4308273049203040b4840f827e25f2060c81d0e020aec43085df0e2a09cc20783b30181103e40e870104e6092415d88611616273420784e10f993f2e11382ea818312e403f8067049225f409f81690126099406047c7859a1f643e342bb809610c415d4f1d832e20642594e839d0610c47558f048f2321ec3c84eab88623a164248d6c9d0710c41d98f049c1b10c466ac6d51ee9103e207840b209a3782585c6d51e652a1e08f81251d551f3603384db0f9a128c2508249027e425c5434849881613e44244a898336206685d8818909716542c985210ab92126259881901c621ec3ce819a8f6b10042c8409f813e10c43da481d8096025c218843b1eed1ed67bc86251ee90c9610f81da8577189c7b5409f813e3f243178fde813f18943138fcc812f025c7e484351fb9025e30786271f95012e025843d00f2027c15d80971b6610ac846804b087a027c15d8e8100f2025c6d984391cfa10ac80d8e850d9a1ba41398e5107c60ee45014097809610f404f82bb186e3a0421c8e7d08763a0c03c840d081608c41928e510a16445474286cd227616fc69e884910a220745858113023a39040ab8096864b08c4207840d024601c43bf882b10961ed42df86c90d9a3a1428487012036106489542bb813e01e4025843b0872019c15d8113151233547df91531c1a3c7408e8ed102a6026c049810b021209941924f1d8872048c78e4a898576044c04f80791512454c08991a522bf019c251816922bd46968d28ddd023237228d2c123023a3a9a8cfc2311bdd0aee04f804b08720aec7ad4f238ee21de643d8778857701e4791842b05763f0e2858458857701e4791809f04e610ac80d83e30dd20aec79091911f850aee15d822b20310aee215845909c209cc1f182bb233e2d6c8d1c3b91ec5467e3668f628577103420582ba9f6308c47af4f23813e37bc04f8fb11ebd0aee79182ba9f6308c47d84f238d9a3c8a897c069225d4456285901b223a465c88a517d903a21443f04325894e0c928afc10b001e023a8a2c127023e373a544c0670a16057c049808f036606dc1cf803f007a11642858417223a3aa426c44818d7e1c3a04fc079013e455c240489185a209a2240c273049212048d189c8890308bc4e4409f809610f421c809f09023a644488e568903027c03c804b087212040928113024e454c6f14481813e012c21c8f7d00f2120411791448903012c21c809f00f22a24240822f1f61449601b80529b5b1c0c132860295133ce4117912509c23eec206840f2216378a240c3b300ce10e47158481045a467c01b877f012220ac12587b50519120621c8e2b1b3208b48cf802d00461de443d87710147038c022409f80f2012c21d843d1512044c8af91530226370c6d68069094605a488f810b021a003c15a80a3013e0254240826509be1c1c1924dad824a049c6d64dc3824a049c08f8dc2a2bf044c8a98125024e37a288ac701222a1a243af51158e0244543ae875f0cd61bac32884a122fa135a544c079151210ac139901b07c6457c8d4842b20361ba413983e3234a3d0c1da91a6a34b10ac80d86e904e60f8c11791a4a3530ecc4ff51a5a34a3d0c1da86d116b546962709125881a102c892515f80f22a24215901b04e60f8c8af91a5076610ac80d86e91f16469e3688a02a34b09cc03c8a8922be10ac80d86e907c60ecc8d2515f80f22a24215901b0dd209cc1f1915f076a1b4427b8b52a34b1b54501515f8856406c7874cd38c9e169c2ac860686371a3c18d4b07940a27ec38f8a009513334c03c804b087a2c1c5448dbd1cb608b48cf83b30efe1e0441587d10f6a) (ReplayFast.packedGroup 6 0x148e252c38fd61fd2960c81723254afe01283eea57b41248c952bba326205c40d901d0fbe03ec00283eea5731f741f8482d89de0524220803108ea131441692b78f1a492a95ac7010bfd4ace89983ab22594ac60b79132a55f093c04452ada5560fba81dc44320754aae8be91f2a5531b3427f84b6a54f0bcc34052a585ca09a2951c80d102d4a8600587e507e14a7e36083a90e194a761d3810ea53705a48995299847e01ea94bd04908254a568f9924b25271e344105289806e3edc1109288a52312543e1528f828245b2946d13100e54a2e175928981e24492943c0d5090540be2cc902e90230fbc408848e9f97084c7e551c5893649a4274901d23894a1621f87c2a4f300dc93c927c9f6f023c7db9062a5071d9403952818246219293fc26304ca0baa93ec037230949ee0b6816f05d549e6047906301e203a47dbc3ab1f6d40a601b902888cf119c8a551f389d247ca93bc09b021d49d69388092a393024c016843908ea4722939c427021e1b0c8bb52718ee21de48b3526f88f611aa936c1c9004149ae1688174a4d3051424e80faa4cf00f401f82eaa33710ec8cd40c182ce0302932cea90221498e75484dea2eb126c0a180fb22ea064a930c519145d497e24d81430f2603ea92ec0f11a05496e00881d6a4b31db43d18204a4af1c0428c525582820212929c14909de492c0c992518f3e1e22927c76f0f06492a926c0e905d5492e22081490109492656585731629491e018843d02860454810c085204201b2922c59f207301a481c5243860a03d2920c0e3231948fe013852f247b1d94036523b89ce12ba91cc42d211948de216824500f948d6216823f00f948663389218a45748ac813522d88ea48b2919c0b70cfa02e2918c15f227148be04890d3227148b621d854707e948ae3c2877900dd48a6349904ca44f03b48c2522587f2092c2a28600a4471fac40d522188ea0fda90fc015017148768578600a43707dc0235219860e1a8a90bc09d08d5485600d81d4a4270fe487090269e47448c7919116a42308ac037520f894a196a906d00f04c202440ae815921a640241ea82a2907320e44158532a417054c8da5209847208640ea801b0171481e1d287d8a40b167c11c85d6a19308e486452038d92174a900c02d0c0215141fc51ff8ec21d7c8fec6b50e2514ee1d486c10e2514d629d85348ff314cc41987f8907b1d1437342cd907a0b328fdc08f007a0baa8e0c443238147e60fe91f7808e47d682a83ee81ff126c07f50c9842e0a7c70682a504b6407c86451f3892e12c280fc0f3203d473624b91cca3e344c403651ef87de47b63f387daa3d706f413851e98a7a175a8f3c4c523cb20a43f651e38cea1b9a8f0c7e70edd477e01291d8a3bb08dc03b51db843e014a8ecc7df07dd46fe8898701237d475e38084d6a3ab033c0698020a3a71e0c04247938f261e2404251d18d9a18942e151cf801e01528e6c4e30961472e82a83f0a3931dbc8e3c7e707ed471640b84b0a387340c02951c1805640ea8dfc4210bfd14ae0df852aa37b1c2417551bb832220e28dcc56f008d46de0ee8252a36b04ac8b651b38ca2452a1fdc60709ba151423783faa36309748bb40fd893603f2449c3db05451f2e3e58892a35f16fc20884b29fa704ac7e951ad8946444a8d5c0eb044146a642985f4a34f126c3e1519b8a8e0fe23f7c8530fdd46360158044a30b085c029516d8136042a742c3c51d09459e011806ca27703b4029512b84c2418a894c02707dd445680482a2a1f311d444c50ed80560212864ce8500a542261189122a0db039c07782ea8a5714dc2a7852aa01f09848b550058056021a7e9c09b01713aa636083a922ed362e127902690c7052c4318cd38012021252ec01b016d24de2cc824f0bed0886107822105d5226601883f6911300ac3bb8783010d220623783f690ff008c49b487b8192422243cc64919a521ce27a918c90d7033475448698862112a433c22f233d219602f90ec90c7018c87c485d8d0a4322428c06520d920be2458a5c8d2f1a14802454d8d0a15322a5c6850a951a0634086968df31a0c37c46f58d061bd2080c063020103fe03180fe81fb018c07e47fb8ac6403a07dc06301f50226030808881070184041408b80c2022a042c061010901b602f806c80e3017c038407380be01ca3ecc2b11b15027e04f84311fa51f2e3ec87ca8fa321cc3fd476990e61da2005c7d100151e363e8878c88bb21ec22e47f390f61fca3cac82f0f2920ce42e8832832322040c84831910221fa415c88110611eae44487aa904720ac44c47cf90561f3a40ac8511029204e43588128fd721ac3f547f790f21fda3e1c8790f851d8e43c8762901b21e4411463d90d218f2405c8670c791fee431863c8ff3219431e445d901a11723fbc80b08b9104e3fc84128feb1fdc20947f38fea104a3e2c7fb08251f0e3f98412859b1f1416647698f860b32005c76900151d8e3b1800aa20b04b484584170215409e21e8061204d231634488c4929f0e644a750d98d1a436281ac467206909b6345826ca1ab0c4486a50af8d1a42ba847c68b211d419e3449066a0bb1a2482e50778d1241da834c68920d1417e346905ea0d71a34835410d80d20432084c0690211043e034810e822301a4088409580ce0252385c68b0e15294617c8a5086570ac419543298562)))) (q (q (ReplayFast.packedGroup 6 0x40dc8f0919aa86704e40dd5431827608ec03b542f827601daa16c12522d150ae16181d2a85304cc8af542782720f4c1c35425841606f40e95423813203a405d5421823a03eaa0fc217054950762a085390cb54cce20b9332a1e31b542cc90f087270aa41c987c68a9b077c28d854ca8370dc437452eb804a20043ff88030fba1f9c1ae92eb07e1506621a860d0899226621e8898a7bf140c07193dea82f10d422553b7a76e4392a0ac53d085a091481f522580621e0c3f39225010d504e162865aa82310b4123807ca56f43e401892b70fe1503e2158850a81b126c08c80fa90c30494274849710c146ee28d852f0b3a46ec34b48998fce1e0c0188899010a4e7e237939ea81700b41fc5409846201ba93ac023024649d2a03c3ef22fa12baa02c08f037200f401f9100a80714f42ea51f1896647c44105401823a21929ffc81b27fb1f7c1f653fb8dc217529fcc3cb042a0a9282dc62d20b54fde4318776a7eb05a408853f3803602ea920c02524814fc628284ed1e714fbe1d193e6a7db45dc08753eb900a11229f4c77924214f9e18583e0a7cb03348a553e385c20b4407a53e1905621ba9efc02b086e4c7698e8044a7bb140c0c953db886a4f6630d844a913f00ac011889ea7af0fe497c844aa7ab050404a53d388624bfa9e8c0bb279f006c0eb53cd89e611229e5d25b00a54b2e9658052a79310f444c53c7886e11229e2c1f700912d8e23a8b62a78719d437253ad89a22e1e1d7871095eb11fc4174a81837a1074211803b00410d3e4f489ff065e27ca19ec349069e0cf45934345868a0ccc540832f15090cce1a2833306722bd256dcb8715b6159c56b4b6984724d225b3c02b23a6011a588cb13162215b458a4afd9f062bce1198f5c950710cc2758448868b2a0c579834515f92c2611690a11ea12c069d68dfe95f72d9c5848afb065e2c025b3cb6715fa0cec57a4b67866a0d1c5794b0d96ce2da42db8b0c818f032c0638020a783009402253bf804e01ba91ec9b10ae628d2431d01d0f06110443150e58a5e0fc25b7d0e500e52dae01580311a55296e013923c94af00c49a540838056020a52aca5516d6295c2428a5a96d712242438b7694ab2dac52a848b16dd4ef6018843d01152cee1a9833916754eee275844f8866113a9dcc43708954ede3e4844aa76b08c487452f58842105c2e952a78cc64a9a442c76b110947e64388858957b15ac55e4b878ae615a45c350e9804e43a287bc68d0d1617fa5c8c02b008d2e3e04c80b68f671f743d94b8d804a47e2564c41d08460b7402090fc955b0fb487b902694bf0a3403c90e325e903e659c8aad01f22b22417ca5f105e2e3c2438b90905f20bc2448b8ca76715ec85752d9817e02e415792d8a763340c02c53afa75e4ec45be857117114ec62b7857316fd4ebe56c8adb0ada2b529d6c4751c054eae2cc84350f854ea6313844ca74f16b43e153a590024bfa9d1c16922714e86118860f0b7d4e7e0a084d8a57b4af43be539d99a603ea9cdc77926cd4e6624b84330fe54e5e24d811923254e560008886a72700c41fc5391875609a29c7c4f508914dae3bc878326d601b29c6c42b08ad4e2e06980c900a94e2608980b6a70f009c9915385a09212da9c1c6f1098d4e0640687daa1e343c4039537f879e0a829bec4a302ae13629bdd17d09694de61f79377a2fa12c29bac153011d4dce0a99138a6e31bdc226487f804600ac8028085222e01141cb80c304ea077443f536f81e20afc05b536d8efe1e2c037936b800202122d8c5b10f854da601683f6910f13d44435367823a4d96013806ca6c746242265299885a4a622eec7110e160b4432086a28bab175420c85dca6c307c42ab535f894604329aec02121fa07ac17546b78d6e1ae4213535b862603d29acc3990de94d5e00881d8a6ab09949a9c15d22d54d4635586f4a69f4d3c56d8ad70ac62b529a7d34f0ae215ac5bd534f970e15945bf50df8866111c86f84c2a69b189c434534b886e112c9828086a693167c2ec53478d6a1c3a8adc49722b54d1621a861308954d0e3808604a68300b499fd19b0c264cf697c8868a67708dc03e5339875e1c4a99bc4fb0c2e111a99ac59f0ba51ea63d487bca53b4a748b653338842175a998c24b204d1e96805882b0f494cbe01e9084a65b1a0486083baa6574c14224532989464c9e098916ca64b008c991c12300d94c861ae8092a63f024c98ed2fb0891474e8e9876ea637047424d84b0a633104c82484aea62f04ac0ab916ca41314f490453158d12163a989c219262308e4152530f82be023a986d1cd092e4a5a985c3db05494c268e987fea60f10dc9818448a60b1e3440453038ffe1e0c87653018286021297fc4fd08914b0e8cd859925854bf63ff8446a5f71dd440452eba5d60fe297cc7eb10054bde2cf8261012248742eb5171a42e45c297ac80708954bce37b806ea5e3126c3f952ef82be403a976d00f04c2434c1ea821505354bae2b29036a5d305fc14647b18f061ec2973c78325894b962518178a5c71f741f752e18b3e180a96fc7db257d4b7687b83f0a5b7086c105900325b3026417552d7a2ee1b0c21350818c424202960c7c325814b5623a84c4a5a700948c9917d07dd4b460fb829ea59f1dd402352cd82da023a965c00f01754b26290865aa58f126c8c952c5806210f404252ada55a) (ReplayFast.packedGroup 6 0x180ca8a82a10ca60f6c387554b804e4bce979844a9e5710d42188f2a9e77139427d8f3aaa9300dcaa3c3ff00ad47ce09191f2aa8b10d43098446aa8710c4aa0c02d25d554fe2cf9120a9db53b49e6553d893a1f0a9e2c0db278954ee016919aaa73085415e55378936125c7725031806e40c2a5fd4bf096554d615a82b1021d54ce06780c9016d54c60ed81d903ee006c05b80db009254a682a92bea543023c0b18fb6986314b42e940ff81fe1d8e11590e8855b05a404740ff8ec603fc61842ab8436014a07fc0ff2a6214b4a9482ad0556009c02f8153254154c607f952902a654be99991b4aa53009c8739528a51f04cc947552b813604cca95552d813654ae16180bca41f129c90740ff81fe3112a94d38718d1113e279844eaa4f0fbca92c7c908a1548e219888690e74e1c0918779100221cca215521a6e201b2a8fc06f086a1e02a8ec15f22d5546e00f81d2857b0af40ed551986fe545e097832aa3f7434c8fd551584c2167c069cf1d2256180c14f82a122d6034c1d7830920294a8604780292541544e34780d505d554461bf8105070d543e3709346a62b1a3498a550d87960a92a85c3fd204554260749124aa0f1bc45205505804e53b4434550387fe40a2a80c12314b553fea5887fea9fb0fc43e48a82a92f1bdca2152c388764b0aa1ec12b287943c611990f0a4bf046492f5175823245d28d3c063234d50863329496a65b0a1c99652b7823a50821dec72d07790cf621e92b686670cf41995337886a4cda8e2c119238953ee01280a2926f183c49b486b8d1e21aa885c05f221553e61fe903082ef0bcc0bb544d8c5a51324a0c1131281516e286945aa9131ca4a4450f9887a43e2584c32d1611428611890a095930b6c56451e9847247a2819c3fd2065537621694dc872b0e841ca54998ac252629c9c43d272515362b2854ca9ef03349ad51ad82ae46b242ec56510b953d63a888c48a57169429550358d1e40d286ac66d21a953ce16181da948f2914502872d148d53c6a76844aa9df0f3c15254ed8f920fc2a75c0c902f153a628594c88bb708ac29685daa8fb0e7c137538387e21f249a252df82a206c295ec21f00b543be24b84c4999f048c95e938698a3139c9c14bcf8fb644a23b1c865179e009c03082ad055600c43b187db07dd2f3e0918127022603fc6288bce98ef10a481f4bcf804e2f3c03082ad055600ac3b192de98a3314463b8ccf013603b416180b681ff04749b390ef01fd3f4e0768fd281ff0ab415480fe926324c42ff500d87fa25f4112947d08b51486290857d2019539e01394e5886e221a9dbc61f276d538e83680b6801710dc03082ad055600ac012844b001620229e0c02d27815386218940aa9bf04bc18e8155021146aea6f80552356015aa6fc03b0072407c110805aa9bb091c03d54db8b3e1802a6cc5470be9438627784750872131281ec031087a438481e5391a2724e4489654d786261a8aa6ac15d1f95534e2a38840a9a310dc9c754cf804e221a9d2c437274953369d592fca99711041259004a99310a422c54c7814e00828efd1df0ef54f3621993cca98b48642ca54c3892e12ca31cc3e90c71493e015924f014553060128886a97f102c22454bd8262457aa5dc975091228924b9c9730912288aa5cc66f0d3d52de296902ea96b10d4306844aa5a3092c96854b38a8e2832a58c49708721f0a8d8c4a722d646c4a5054af8c0218141d785a7295b1344387531789464c5aa55c6ef0bfd52a60169220a94f1f9c91053eb896210cc82493eaa60710dc98192fea94b026c0885487886e4bfa967d2cf0fc94b0e030803125854a1624b9284a8bf00dc89547cba8be44b21cac1a327cd0c661ca86b306321f2c37a4177a90e05dc95354a3885a01f2a50c09b0211527e09580e702a250f2910c439244152762fd84268d5f199435785b30dad526e0348065234b370c8d2549983c2179c34b5497869616e436b418f8846063c0d184daa92b19842b882fd0d01524e2128067030609aaa48c2c303b1523e3e985d2a91b1cdc7aa532d85ea15cc33187372659522e1d28266a913197c2b98680877b0be432f83350d5e0ef43eb86d6a90f198c15c54858ea60c343e954838d2638c2a40c21703a951fe335869ea8fb06bc152547b875a1c42a3cc38128ef0e941954e4b823a392aa3ac3a50c0517de22185f6a8e71f242265471875a4d1aa10c49b284243bc0385271804600ac9388046a8df14b452d52258ce24892a36c3a107c151ae316844aa44b0c1c3524947887a48924a0c947128151a637085d8928f23cc2568946a8cf1f7c3fa546587d24f92464c8cb1192008206bc0d721d5518e186874d0d4d51860a99105001e023aa2fc3ab00aa015c9c580f103ca0baaa2ec66f20c9516e382816109b54386870919aa8b30c3c175545786de0f8aa2ac3b50da21d0296ac49725a9514e0918070a8a30af410d81d285170a2c17a828ca89f08b40938070a89b10dc01581fd23c1512e098908a8f631ec41455449848201ea422c3b3024a2112a23c24100f950d6016943510d117de2fb8086a88b00c48cd54438a06111aa20d1890965474e8e98044a87f03b402d543d813646d4252878ba46611b405c45f78f16214c2fb543b8a421552a1cc0db009150de21b802b089650d697d8046a3c3112c97d9116a0eb0e3483a5037805a)) (q (ReplayFast.packedGroup 6 0x2244033929b256209a40f595871eb20f741c883b3117602923d9c7b3019e46648964841887621023d9d12d2562033c13481e52a910e467ac83dd07662a1c4c240cfa94e033c01b917301d2476a144c49721c1033e78294a7225a092c65192b3012244cc01b8067072245ccacf80cf03ee56e4a998113027a3d6411783b3255a14bc31083ed0f660a22956cfe1255a3b9aa53d2b3012244cc6519596a0e303c483853ab851a37ca8d4c001294d21062a3852f0c1e16641f88cd510821f8c13a91a894bf001480e940c8caf3dd4146ca5f0cae0a3295ac49b27554a9603184f5093653328ccc8911196345e01b92b31a2e09a409882db2b1e422a465c2e125491f2e01b806725364ac4966917b2baa09a4a1282db045657442968f0d1d4a166481791a71085195e3e595d72332183432b80db01d213d48b98fa71f3211d44655173a26602441c88d168caf466430686232bae1f2c32b8f53043e45cc89992b1006e019c048959f2b9643f4666857b2569195e1ff8656a333575c8cc92b3006e019c8969133019205d4098809b01e2574a9c5d53d1d6122461698890a3331f2caeb91992715544e1a38176a33344b496692b1006e019c10f95cf2baa09a416d95d10a5a544c8cc93fd108d57468969133259a4ac401b80672ba2565aae5d12d22664b34958803700ce565caea95caa7170ffc32b917304164acc899938b072205d232bc65722e5575e01b959d80aa476c1ff52b5883e4ad2a5dd4bb14791f2e3e586272b395746aea81eb03ad1f2e31395bf0f965726ad8804a8f97189c3e58067006e4ac496695c900a2112c40087dd2b5e44b4ae8803700ce57540eb81bd04d1575607880af014e574e845841526b9574631395cf80ce00dc95891330122236487e9596ab9b0abcae5c2b303ad57260298fcb11b243f2ae1c43108663e4aad8c2412b79544e2cc8f5292e70ad415780ba8caf00dc03395c312e6191c329865721fa331465d85430dd614bc36a8958a38f0014a064d17a56605d48994973806e570c87f9448851b0a3478548cb9022123c00094a7101d0a3652f95b1051a232c7cb8fa5086213cc10f803700a6036c23a848f1022203c00091c69197297c68b95b10426089c146803700ce44cc95987cb00a2162c27a8513145a232c87e951312e5345e52f8d17006e014c06d828d2b92186c7fc8fdd09e64f3423a88031026123aae4ca5f051a5676289959c9a2f0a349599133006e014c064817501220e4601b8391026243fc845428d9ea256c496692b1006e019cae4828d1f9643f468b861b11b10a369ee913302824a6c01b805301b60a3430d8ef90a06112440487a10232064a9eec43508623f72146c03700a6036c896824b22660504958929b04d207acac3804b0896201c40490e30f424f74089807704560a341d981191da9572696692b1006e019cae495c71f9557260489133256200dc033959f2b8f196432390fd2b8b11b446155c3a562570696694b6ab7f0ffc50755bd827a01daadcc1c30396008420a807aab630ffc3e5c03700ce1f2c45f90fcab4f0abc15986470cae150c0eb557d822612c2a5bc21b04160baa52fca5f1bf146660de942503ae08ac8cc4a5f94be37b2926c133021d297e6ec95a7043e37c42188627089620040c3912d14be4934abe94b6ab3f565c1c8959ea49b569c3138df1086244b410f8a5f037a56c46fd82692b720e94a52958b1b89297e12584310c4e112c40087dd19de098c1328a5f0586493400d81d72b5f14b41f64a5f8c4e219c6f783b314bd493660182c32b5e02dc9b7924cab7711d4ac155b98862112c3ff87e71bea56de9ca9220a96f37ec6f78249045e52daabecdfb058650acabe81d6ab630504218844b10121e844018813100233bc00d82b3037a140cad88def076656548b481991b8a044c06d9071018156d600083f8ab67032417555b1858656bca99936f016e0bac06d816f091e11d46fa55af822604cc9638dc49a0308bc68055a7ab4e37b2ad6c0012b571f9c8cd55a981d2026406c55a79bee14bc3138df110d2569640095a38fba0fb2a5bd4b703a956862cc8cd4a577126c08c92ba9ffb186c3168ffcab3f54240ba559d89ea28aaacdc3a504d1565e01b816d2b2d0e4601b839101811e3e10d878eab33006c0e9559787220baaacac11722d10ade11782b6ab23126cac8559385860dfaac8c1190961563e04d8067082a105c0109327037a0302ac6c26502de0252ac5c0630936510cac4d3ab0ffd561e120942a903b083440e55858aa2427aac1c145093a1312ac0c09b026202e2abfc09b026602daa9ec0632a79529625194a4aafb14b4115902eaaf70e841ee47cb806e1f2c899557982625282abbc12509d2218440c9168aaeb019c01b90fcaae700dc202557184ba45ac1d082a0aadf0abc15981d8aadb085416081da946728cc51a8567146d55aea52813eaad3412c03952cd807a4b32ab3c68b0d1e057c26f5565858604e4ab05563880622faab0c3cf070d557e20b84210bb1557601f8fb6aab709748b55559824e047476b554f847214f410c931503b60abcaa7445f88be11b2873d0e700e5555e24d84971aa5363621a84311b19555627284fb1b39554e1e783db1ec5553eaa7825904ba47ecaa8c3d504460a92aa7d06322d60a7c01e815d201155360769124aa2b0984a8e93550b3e) (q (ReplayFast.packedGroup 6 0x226aae1cf8b1dfd548eae18772aa3f1834a8f476580e614b43b254c39e963e2e7c593b500953e2e7c58f74a873106430153e989d2530a9eec77b0fbe44a287ac02726413f0601b90249f17581c02580271f16580c116823121ea18bc30d82831f824f74a918ff8a7bb40041e9923102be14346b992bf10ca1f940898775287206d287acf8b27ba43d4b028800a7bb48c46b993dd2bb13e2e9da802727d218bc7c595231ef93e2e7c591ad28023af29f4d5eb006e41549f455eb9ae657ac7b55609806e4154917560780964ed4785804b004e581440093cd22521f94898806d022604547be915f1d7958163ee9128ac0743a40255601886613ac3b955ff8b32182482954d38a5e534aafec02721c9534e013860929a554f604c953c86c30e741b087d8abf70fac0df8020abf307c42ad53a7a74e12caafbc18d0de9416682c9408abdb009c9db55eba56a21a2aedc30105d54fa66578cb1245d43d69ed844b08663fe27d7c61f21e933062968096819f009ca8288690a5a20049f481d480973ebc02580cf1982518475b4faf819e3ebc660804b285e3d641468d6d09364e2e08f86d522334dec95f4faf80963dd27cdd2bf22fa4732448d2bf093622427c7c09d08d9363632d853f223133060258df29123573c3ed483782be0252258c5fd0b1d012e067889100963634af584b128c257b46c695eb0962057c98792cd007e4afc27a87df1006423409b84172ace330441b84469983188c3068faf1996143488081b6896351847cd84b1086613ac24b959d257e1f6c3f09049095e16b49c544b1a8c2330c6608ec7257e13d424d87e1209212bc25886c90daa044caed8f8e9f374afc27a87e10fbe4124401908d082e45bc7cd84470c463d527cdc40b086212bc3668f9aabd7363431380432bd310045074d8d9b1a3d42aedd355012247ec83682bf079a02fc1c0906f065536366c6843329814a9621a88869b1b00946c6888708623f426c6c02500861004a60843109ea4c84504862f0a1a3f7a6bfc08f001e02dc18081b09a970b0405f404b819e224402595db2bd23634af58d7f0c1a51849528d4aabd7576c02595e92bd557d6ace8d6eabd751846c695eaabe71944af8d14b09bd57a691894612bd257b6af6959d0c1a3d4aaf6cec71f4e578e27a92770c1a578aaf4d4610c4e48c4ace84f51d723dfc93b95e3886a4bf2aedc28d1ae5012e0258f511ace02449aa803722660564aed959d0c3e326464a95e31e9d576e9188f4c8097576caf4804b2bd957be97c9220abdb5184af5c6271a9213d4031849b088e200468bcd170fe557a6313959d26aa024401b923122660564af28ca9194e578e80f8fcb00a5576e6b9809126aa00dc899814102b2576caf1862f0c5a57a4af5805319623f2aaf5d01f034a068c344868b0ebe346aaf4c0372bb602449aa8d11203e579e1ff8054abc7578c272843326aa111c3ff880d21de11d4af28ced1f965532af2c03707fe4552af1d2311ef9012e025942f848250baaf0c68f0d161372aefc09126aa0abc18091faabbb200454155dba1fe4232448cded11220094aed84311c32189c99055db912237e431395d9a56a112a88cc2eb103a44642c755d78daa047c25955d58d7e1c32448c8911a49567627a93bb10021f7468b83ef00064e6249fc475127d415607982aa95130e7c1ef4891819e0a3601b80ed2b39033e067828d11222a247a545c187e241f42e04a8995123c1257cc7e729512a26aea8d6d1eea3dc457c8f590766038c5444af98a26038c09e82c304824154004802507de1f6c80e87e10f3e1f943ba802d288e3f14aeb8815082e0cb402481fd09de124caec819907720a040bb8af8abb305049938eb6abaf051424e8101062e038c277837d07620662544c4e910c2049454452698f2249a2aead5d51e09415601283ef20aa011c02281f701b65742aead5d5297a3adaaead5c91ad9574e3078f76aba304f41618a5d2b0d573e2cc843b0f85572e2cc843b0fe5572608c959789364b4aa93c3a30e214f5631284ff27a922461468df290bb03d41898a10851b033c448828c906f10d47a940e190ba077c07088369123549c44895971dfd56e62188f48ab2f4c7c7a4558fa326102c44355279122359a9c2d3850fc14d363618328a63f140c0128431263d4c8627a9526a35f4ad49a64891a642224431392b5235d54f604d8174aa670094a66c431110d4c869908f0aa94f4f042439368a7ab0ee43668742a757001c9425321a642189c44892b5218d4c8644892b5279a4bfc20584311fa2012c969813d0232457c76f52b590024ab63ee92be83f307e42a5529b80524f52448c8911ab549de03192b4a35f13d42285199845e1b542dfc5990b7d22466b98627218e35cc44884311ad52246400818719de189c443800309fa22446b49173845e1b5409291ae912313f409e88911a2f10443ee8cef150f0fb42d784ae91231fcc9cc849b1ade457c6a4483983ae006c05e47cb8d36163a3d9c5650a95195e09892768a97146c41c854a851b37b46ec80cf1bf234943138df1004a21a49908802819f033c65280cf051a32646588c6d225a092cae486270896201c8718d012b6232721c8c6eb0eb50a3660380cf851a3d2c146865727561ecc067803723b644b4465889107223cd4792843b0f96345a1c8c8cb1122345c01b91db043e) (ReplayFast.packedGroup 6 0x41f47c2852f07e21f8c3ed90c50fce4184831916b007e32d46598f61251a434a830c71504ba3db46ba86cd0b7610349b4846f20c252a47bf506182be142c83095d509b141f68e5852f20f9472e11980830b82472c831916b007e05746558cad1eba47ec946c2152c91472e119822b0106170412c825d195632b47ae91fb2a7214b483ec6cd20f93ebe305861d1f0933de2e080832a063ebc2e08083251a098404893552396187467c8cf723f60f5410a82a2a39717047d794c5251a020c7b98d6d0a5e024482b87e3218a329465185c323964bb2946cfaf1eee17047d794c5004e4a34a69c52f1ee553167d78083045653140488ca519464bb2a62cfaf04663d641e7822b0b820a940fb8f731eee534c7b25473aa8621a27dfc6cf2bb13ebe2e086232b7d226e7d783f08b831b3438a80830b82591c10c8eab28e6531444d8fbf09ce125c01394069f7f570c7df54c581060864755865328e708ac11995712aa20a7c64e8c9b04b247ea57ccaf9257d226e0af850b2a3a4b3422c825d082e136c26c91b30e19170604196430b81194e36680271135170636687150106009c10c9645080251cc130900f26aa194c15181590b2e0f542e0852d2c7d51cea629472ac8b0864041822b298a5914a39cf6d28e63ddaa62c40101061b3438a907d0a5a5314288964ca0fb009c1f8907d2c6d593627b8a08ac9715143da5649879e4432a62c219261e004420094c503ad591e130900f0ca6106422b8459034e52bc2c182a28ca70984a8e935521ee180c90686530e1d5916130829eac870894aa656418d9a5762b1fc5910b2a4c542a886a30c8e0baab1ac6090c163fb2b19c01100a9587637887111481104e0a78412a76f19443724beda4ee210a5f5cbed17d60baa041c08321d1476610b919d244d226eaec8847a3b2211a041d3b7113616ac11980831ec62bcc30e86e92c3954b67429184810758cc115889b0b560f3c09c82c32ac20df435d963501060a8412f86e5065619d4a96563d8c3e4ee2041c52f04560b0c09c95610d92009c1f887e3218a58c43f287750fb61e0c1e780831aea58ee076821720e64612b1ac139079e58cc11593b71136009cb1a83f10fb61f943c18775283e020c6b856398c464ee2b1bc5990c1616eab1ac3cf045604e4161837d2ac21aec2d5852d03b2006c9e180bcac6708cc72f8027276e399c29783f10fc64314115889b0b560f3c09c82c32ac20df436486bb056258c47358c351d564fe4150820904be1b94175906d013248cab18c5990c1216eab17c113247d020e015918d222e036c0fb80830361474e01591d2ac5b1a2c3025589ab1252d2b15c2c32c3158963b8878510fd4ede9db90e92c4a08ac806823304323aac14f824b1ad24afc3ed8783204e3d5ab14d4e51eb1589e15782b106f9589610c90e90466226cb128eab1ec55896874823304564edc10c8eab053e3d647ab824b0c46295ab11c411095d588620b8456ac3f1b3c51f561d8d9a28fab0dc3fd287d586652e942aac2f188c59956158822412489a497d87fa03b44be5613a68e180aa39c62328e5576630585be9cfb39eca548e7cab734c5c73e54e3874a538aad0cb6f1ad14ede9db90e8aa3f2dbc72f53b7843208cc7558e5ea51b182cad051cb8d9e08d47ac50f18c46020628080809d570f3cadc489ba39657641ed889b21e23aaa8d5c6890d161d7a755c50f07b6009ca0f82351d56570c7ae4eab8a5e3aaa878c22b283d3aae1f887e522623aac0394faf8fca044c9464c3b81da085c1ff805a96df08d4a794b33886e4bca44dd1cb2bb20f6c0138217283e0a8c115823511362ccc7ac8f730a5e2dbc1f84b338496085c013806f086e1ddc9db951f0f0632b46558f85010e383412d8029203e461244dce6307b6472c10b941f046a08acaec80271876226c1f887e30fca1f7c8629131100601cc733861f1f5e170c20684471cbe39ac2708341069a3834af58b3298770f6c8e5941f046a5764013852f1cfe30ec74e860d21e130ee61e8c3b042e38341ff91aaa3975764b0395d92396584cb0a852f004e0fc43f287750fb61e0c1ed91950456585c2868d6d004e00ac02381f7053a092c04384411ee1585e6b6852f004e0fc43f287750fb61e0c0158045247e011c06d811303ee06d4041c08305395856b038f72ac2757648e58e632c0f1014b035611846a55928e5d5d92c22009c21b93b707b643a48e58d70ac23576401396110fc61f943ef90c52262200c0368e670a5e187c9db8451081a12b42dd5611804e439495f8d44ac1f0ff4b03560d8dde1d72a39c43109ea51cc89445bd8b3218342de560ba41e0442b03c50f08b521f643e844aac071e1c3f590f8abd71f64754875cabb308641ed90e904560a92ae1c0272b852dbe0938b6eab87049c87355b9846a0a92878c12721e155fe01391df00dd530e01392e3a5c61e1296ec53f0cee076a8e5c02b0456009c96e824b053a07dca1b80470b6a472a96ec02b004e10dc9a590050b6a4b72a53c25f0e061812041c1410496020a8d0c14103692be657c87da9f17105422c45378a7e14dc32d46838d9a46822f9c6830d0a17ca146c2c32afd012e7c58f512986012c1468f8b2c06009cadc92b50892112c2da83f10fb61f943f38775294e3d2244dc60d2b410a367c5889b051a359a44dc04b29863e2cae185032b72))))) (q (q (q (ReplayFast.packedGroup 6 0x8aca778f0a99033cc46408e5eaa0714f45b74f3190fe3cc473354e3aa4a0fc2798c22b044a3cc47288c39186e4bb607680531d0a0a92798c22b044a3516a778e4c9a1f10042ca487fa50221fa0c5c7e50eea028a0c0c1810316474a640c52502464bb452d487f90fe3d641158027190239446ae84371a17320c1f74c819eb2009cb148c80990f1ddc3bd878306ba540a641c7db0fca1e0c3ba95029903009c1f788650fbe04744018e41150656e243fc22b004e0b0c43f8c871cb23cc46b08c83190210dcb1287790fba01b41f881130a5a54c2643c2c30456149401381392aca0f3c1be9627190e342c35d8d45187a54c4a0e82a50542027410494e29a17539c6c98c8ba3ea009cad081f71721321e11580271b3e342c6878fe91d3654c421b852d2572589243fc2c304561494013821903b614b429e83f10fb61f943c187752aa658f46458d631e66321c21b887eac7b08647555553843214947558e5aa343463421b93c7010a036c27091a0aa3f14947c1550397224b4480254d38c9a11b2a5fc5251cd14bb6013806d0ef220043be90490a5a08ac73485d50d921b847318e6d09f652fa8fbd2711ae5439601591f6a0fb04746a445258a4a43a2579c14925891496292808304663c04579802725d92bce292951f15e51f2683e87c92a3e540a3e4c7c92a3e149401390e52aa63d6409080730ef61f7ca6983f0aaa743943e4802700de1de4400951f232a521c733525d80ae497402d50e58f92547caa947c9aa3e149483e82331eb2540c119951f0a4a009cb1e87c921c958f611985ab15fa58f472f50e5a1ca3d72b22d539053e0a941cf908527cd226e44d80bcac874864351963f8cda075ab1cc12121cd58d61758cc1054658161d18602ab0b58143f4551fa1d241f41128525045608cca9c951f1eb20ff481994f9053e0a94650878f073e340aa8fc23320fa1494ac28801296a547ca2f8f60aa3f58d4ac288010f0a08cc83e82250a4a547c52d8e5f1eae4f1c0c092c4ab0b5614b1a551f846614b42da93b92a3d58d6119852501063c02aedc12110c9330612d95da8a4b16ac83e8cc10a4a085cb174cc1a0fa0894660562f846a009caa18b6f0ecb044c3b253a58ef24e92660c52519814906099916ca31f142422d4ca18d1a1a242c94525a0fa16ac115918f205232841fe82172a722dbca1592790a4a4902650c22b20fa32848c75539855e0acc0e94ca1842e517c5b7942b0a5a0accb178ca5196a54e4650465387a2194ab17d27d042e0b0ca8480f1284a0bac12e829eab0b1de49c3518f845641f42d5918f0abe085cac2561d82824b12ac2d62f2a85463e8c7822b20fa020c2d580272b0a085ca158b6f0a4a40cc8488f691cce54ac9238ebaab0b085ca1590331e11463eac2907d042e009c5b7852d231d576e12f82eaab0b009c83e821716de14b41f887df100608aca1580170022006c161951b010639347828c6d2b0a4ee4b1c81130c1a3c3c05b936f1e1a4a34074825f26b95616013806d14b61de42da880127715366a4393f98dee4e1a920c63f0a8541f6920802720fa4bb6297918f87e21f948989386a0fb43a48c792411ae20864091907d14b549068c794d8a47f402414f518fab0a415c3f29131264a561482b918f247e009c3f2913100e6020c9209063007e45ac6358c6d023a049c7528f0119820854060524199aa4bb291fc083045608cc91f92ed20c600fc01e8c6b18da3c049fc957105d548fe82b87db0fce020ca9d8f02a31f415c3f287750abe16ac91f9195022608ac11995db2482463c72f55dba32a08cc0418e4d1e02415c3f287750056445c0fb9195045648fc089855f0b56550a8c7d54303ee463a8b2d5cd002200f48b255d987960a8aaead08505455616ac290e8ab7f0abcaed5585a5025612ad0c02716de0b0ca15852d00360fc405b87e501b61dd48c65585846608ac04195851e120864ab8829f054a098412c8c6d18d63c0478693f907a20bac78792cd0c165874783558581063c241198083043208ac0138e4d1e022dbc161942b0a5a006c1f88a5b0fca044c3ba80b701b64632aa9d19501063c220c2c06f0ef220043bb8783086e23fc8768185278d550e1618b6f2856006c0df909101795416a828f02998333045b755398c1a5412a6cc0831ab5531611a81db053a0f4490c5369807e5612976c2611e194a361e8829c82fb10dc40087ff10061de43c1835d22ce43b40be918ca397140c3b9507d8a5a08ccad04faf8dde2c1c39087271459327610b9546872318fc324868b0721170609781b08107020c2e08c9d21d117062e090e899ab1664297860919a93e36306963499ef129c8bb81088b8317041158cf71f5e41847c64faf846608ac041825904ba32d46598faf1ec141861ed82a099ef33dc2e0822b0466554c1504cf78b3208cc1158083004e092c12c825d19ee4184297860907e21f8c429907d0876536283ecca11eae327c7d7506184563d746558cad1f5f4fe48fd4cf7846608ac2e095530ca7086415245c18106170401b92268b83020c67b85c10e2a194c130809126aa54747c284190c02180c2ac864f0e1d3e162028456993b4d540488261045608cc15083cf07aa327464d91fa8ca7009c7d786531f0a14bc30e83f10fc6431436685c29f0b17047c246538ca63ebe2e08faf0466020c67b85c1004e) (ReplayFast.packedGroup 6 0x194a8c3d337230e5902945c43b08ea52a437887ed1052130a93ecdf325023c1293cc1171ad9469e2518169021544ce0b494a48d07126c08c8682a0af1b547b15029a0ae47b4a9d4fb78d9a58da6c1c6d5096d336e08b8d24996b000491045e187ea17849dd4c23a77630569cc88008b7b469c40b40cd819a120a0cac23d2a19045e01b945f032a085c2de8c15196a045a60acc2321fe21422ded27d01d240a40ca85bd07fe503c66d45bda4fa03c40748037244e085c8148d8307fa16f48ee8851046e04c405790ff03b644cc9598fb70a5a05d488e84e11962329421a860d2b4a111a2ded02907fa00dc91382171b0606542de8c0724f116f660f8c1517f654e4ae68503086a1834115852d088e461c2de5289847656f208bd12501e2542401b8fb681f711d40a29583093a045c41288270f221facaa980fa97ef2fdc5fa82eaa063301c60182ea97371bc45cd4d83842e360a5d6c5470d2618445d64d83a5320654a848cdba25a09746038c03251132b621a84331c59310e70781171bc90656292912d227209740ca8159188655346578cb10441310e6569139032a53240d2927c8ecb125c08e9378832b14940ca82170eca08aca9c8cb124f11d966568217032a40c429280272c5e360c039877b0fbe0fc429695cd24f2570c66d4195995a44e40a0912d04ba0964013945f00ce10a4a6484e10eca08ac93e82172a72036c078959f054a18fc32683b108da4a2c28a946d2746132c1618b6f2856546c296801b084e0fc405e85970fb61f84089879f032a310c6478c790876469a945ccad0eca08ac10b82a5076244b4a9c825d04b244e4acf927d01b653242708141004e1d5463685d50246065429692b90f39226e1f7849b26ed1d9665694c9225a097412c9139004e49f410b82392a720324078959f054a18fc326846d0eca4394a3682c316de50ac296801b11351d96013953d0a2a05d41e887552abe17543b2940c9903048c640503187fa40c22e0c1530b8140b6322902c995b5524896825d04b232b429283ff196232bc1128c8daa124a2a644cc89191a0baaaa4d12d042e08e4a9c927d04ba0964aa4950901e214f498a82eaa7f34fe49e954bf819205d2a06c1630dda043a9b8c111021604bc8bb4cada06200dca2f8067225a09749b8906b195a283450785610ace282c84d8a10995b22fc02a90fd01d232b41105371a0625522976c11102160d7c1b182a4a153192485452558c8616a28ecd37100dd439628494c8a0c304e4161837c9f7b2b6c5c48b850ad62b621f3c3e703a93c862b09392842308448744ed5824e047476a4c8ba5ca043a4c7c21504120baa108c2110456083c2af85251916085c7908a5b0a5a52048ce81db037e06f40298559015e25ec2b2898e9e4308ac08995b91b05322e10894bf19163c82669c14319a65032790c5251ae6009c036877b06ba149401580a31e15322e11594bf0422322c2928d83824e048c7904c8b90ca149401381131916048c6b142118456083c2af8211042e4764b1d9539058e150c32592ec8423083c11594bf20c214946c182111ae5360e2928fbd024e360a7dec525024e00ac01392bf023a1f6c3f28ed50f061dd498b918d1f7a036c2209255287941862af8525004e04e41e79565058656e4aa1962706fa07dc10486bb29ce4394b1e801b013a076433985430dca11b4325850f20c258a405f563d816e02f433a846d0dca193428790612c5341b41d581b6a1cb43946ca5625824e2192adcc2172a85568624d84b4aad310c4224555380124882a98d35d03de0baaa96c29d2a070b4ca8151a180561f6c3f287df0f061dd440191a0aa3f17542eb903f054a0a7c2d0948515e2163aa81c2d104e1527e04d946f8256043a96fc40508b549c62788772862f0c5ca5251f7804e049cab4900ca2b70dcc152500d8da2456a5ccc47509da1bc45cc4fb3847a4fea740c0ed2a59083e10790e89cfb2dd43988b3c841f083c4324d458da212da107c127041d342e87b963498e72dbc43fc11328dd083e940820e8423009c8ef806c841f21fc115820f0422342c78f8c7518e608941fe829f054a0e7c92e4d0b845640347ae4c83813604ac05b4211841e3c0443f822b004e320ca7482111a8a342c6b44211a3de0842641c525004e3a046c192bf10ca04746418ed508824c5c7de4d45887a11047d942119cfa34f2107c87f04223514938820f23ee04e411580ed079e06c40dd951f08520a841d582710b3e40fc9a490af202e17fa938c22b29de47de6a28f089ac307aca154d458456089480683fd29f20a9465083c1079631ac6814211842247dc08981391ac2351472c51f7a3ee084411592711e120f3c150962703ca0b0cab2821506fa1b741d282710656167c87b949f198149c611594ef1e1147de108951e9e630864a8142118432540c1084c81823a3a92108cc810a4a084408981391ac635169388a5b03ee14b45b74211990214941088d4503ee47da108c22b0a4a3cc4a98809b1e160f3ca6f962719620844804906d25bd54c6292811d1d79549608e8eae9a8b08ac29294ef2b42358a640c2190456351243fd281190221fca928f5d1ee63c2409c80ed079e06c40dd814109c24f1c3ff8783258a3da2a92c22b044a54947ac84371e02009c076829f00a6092c01492e3010d5496112822b29ce53bc7824f318a4a)) (q (ReplayFast.packedGroup 6 0x14b45e5802707e2296c3ef8803024e03dc66b8f63268a18a466e93b917a52f5e07b8caf019e2f442968bcb004e0ac415795ab13c60fc452d87df0666200c66b8bd7268a468466e8bd3aa2a30da5e8c2b1055e0f3c11e837c9797300c07b8bbf826e48d24f1c239043214f40ed40cf995e278c0678bcb0c5a2f445df80252106221c2188c10977f0b6c16c82cf05ba2fc45f59415177d2f460678bcb0c5a18bc6578bd121d201ac1158ca70baa1b8465b4bcb995e278c0678bd305660abc5978ccb179614f4a0a8c0921d22fd611581d897972f4c01282b101ee111432382db059e0abc11484090d4a33145fa8629275e3024666852d07e21f94898806f04562f2c65d86e107a60dfa597c0252549033e4f18caf165e033c5e8c53d19552cbeae681f717a20094a1a8c9e819f0b6c167855f045203dc22282b305620abc91c81d303ae090c2e68403165e2ce45c5833b181a033c6684bf585660abc12281d2827704eca084bf385b2099a5e5c22d192927b623a88c693c703dc4d9c6470cb203b423689729303045c025484993e2279c19d8a2e8f9327bc4f2832f13ed0ce619c8a390ad626d21c2ca3b136e15a451e43398ace15cc4d9417d941a179450a40f782fa09cc07b8c868303090c1bf40f7830231ac07b877d2092048c013958e81ef060407b8bf302fa09cc038811304860e120c0c2db05b20604aa941f9820e04fa07bcc9f02fa31ac64d83b304e632cc16c82cf07ba0acc15780f70f9217340eb89ff043e18b465540f782fa31ac64d83b3030209cc65982d9059e0f7415882af11761f244f189ed0b9a17242e889fd13fe19a419c898103f203dc09f41f98d9210c4635818103f22fd481c8c1927d2462497f41f997e601c43bb877b0ef21f9c1ae880102fa18b430d8c6b0b564f345e5884903f253825e5cbcb20722f92659c17d17e631ac13982d9059e0f7464d83b3137d2fce0c0817d17e6329eab2822d19352fce0c082db05b20b3c16e8bf3206130ce205937897e705f4139822b070a044c15982af004e4d943bd87df2b250c96121853d064906065f9806502fa09cc16c82cf1b0e31ac64f8181186600dc87e94dd07ba313464d4181886209cc16d82d900fe00c413381810f0e1e0c3f587ff2726112c9e693db0a8a18bc6538cb30c0a1c0465b418185620ad40c04d8782fa09cc643c445009630cc635817d193e10dc15882b5006232bc313844b0ffe1e0c0c0d24b010a4cac0c04c4d876622ea623c2cf05ba0abc15a8d86870b0b6416782b1055e0df41c286e107c92fce8418bd1004a05f41398445009631ac9ef8c328f930ac4157818593c627b419d8a02830302140a18c4682fb3254a6d8c6b29b230cc21b8bf302fa050c08a948710024dac3ff417d97e61f24018817d189a06145e5818117dd31360be8bf3274a3134038811325c9060621b806105620ad4972811300e21ddc3be87790f064124400808502824e9c088417d97e608ac0be822b2a722f420bec437004605f464384490302459a9d3c49509fa4e9ca21418580460612995c1412b3d3136a9c82350456313409080708f932fcc22287c919d52fce5f9932b2b7b08dca9c559f8222128c653532baa6a2fccacf81312a6a4caaacfd2e52657567c5e54bf3aa6a2fcc21b84fd265610dc042800129c954d621b95352b4916b63c287830ffe33bc21b806109fa046424d94430fe616b425955b98f0656963ff9486aa6b1e0c80e8cd2a9b3569463594db29b12fce0a082b1056a2fcc5fa81490222128c60c52e585b20b7415882b502124b94a9a55ab847254e2973d2e70eed536616d82d9059e0b7481894d91865569694c8c94ab3f30ac95a9486990f008c21b8c86ab270fc429681d8aa73085ca9c54dba9b631aaac1c6c90965536e64a94db263e327aab2c2db05b2554e16782dd2061547e36a8a2ea9b7045c5e8527784c2536a554caa906762a727f3c2cf05ba03d24c0c2b1055e260c4c0832f1309361e07a80b697e32f4c30d8bf09a9f02e418280bc982b111ca8f8c151be2183421a8599022e3f9c88594431b021ffca1492771a9d3056a8f8447182a385408b8d2b0c1a4ad42274c158c1a166408b805f1fce361c60a844e9fcf183421a8fe6aa931a94417551f888e3d92a4bc79b0325493604d831f2499360e0928d82a4fb1d843ae869d0e0a0baa93cc2352b253f9ea4b93249d4f144c3ae4bed89d23f9a3dac77d209213e425b4447822e111c6ad951f2532111c3da8f0b20523c223dad51f2532111c78592792a3e4a2422385df23ba08dc09887b50a5a2fb4753802524fa0fc25f6c60d0b321b542dd8bed1d491ed610c811700ce48548ce95fb20c62bc43da504ba09612daa8fc117088e356c93c84471bb2008c21d8886a4fb49dc3ed52799e0a111e93c927d2a3e4a6408b8d730876111a430c13123b9111e3069289022e13f422388010ffe33bc93b8d6910c235bca5e8d48a7f31b441db8740a4f349f493c93f919b5335666a95ff000256ac421551fa4fa49e2835d06b28760f9aa8dc09b027d543601182c3005a212402281f701b6586293ed31f24fa4a64012843b022e3dd48148f7323ba08640988eb700c6126cae795cb0fb61fa41f8940b2a1314b4b25527da63e49f2a2fd2ad0fd1503610c853d2a3d4dde27e92fc96172c2c3f25337894605a426c4653846a) (q (ReplayFast.packedGroup 6 0x13ac9b552fb888201843e151cf80b6473c0e580b6a55f02449aa91faa55b14247ad523f8282052c26d8f5aa32f42847af51558eee1dec3f387df272615841f850ff826201da879d0831301334e4008cd30ffd415e127934a9f5b112c97d918c9da304dc8ee4e83a25600f41309571247d316e8958091265d314e218931c985709142eb4bb589ee28ba5cbc3fd08ad2e564988266972717fc4988480969747049568784969341bc8f14b478b324e823dac1230f6a4e1a5a1c6cd0c3a28fa586c443255d1d9629795a289ab1b3482b4293852613545a58731172d135638c872516910a4e5c98b470e362e52027c293009e114c287842901da455402d800f006e00ec6298765022606b409c86e9042213548798b0c89ab084401393dd00e613547b14765801e03b405b80b9060630aa26ac233045a3eb2149c04f08a610a4215876501da135402d813905260922586ccab176a2d0a3b2c04f08a6142c28784290856106407691552c66016c0078037007600e4629876518b60c0c61580b902721ba410b821f161a38c471c862b1c0d30ae15780ed196e02d46154c5b81da02ec10b821f03b209ac85789312821314e90c8311181202ea615cd03073e0eac0d84b6d855e0c0c86944d5809e114c07691551796135402d800f01720eac05b8cb70606340a26ac04f08a6143c076915503624e9c00784d494b303b409c81b08ecb03b43b28b89091229623b2d1550072120c5b6404f809e10a461587651ed6092c89487db0f06409c7344811845a570a3b2cc2b009e009c214923126e644e44088fd11dbe138c3b24811a462056401b8c87004e44a43ed87e1101a41244088d091a0e03b4a5b91249857013c6159373227200dc6438c532462020c01391290fb61f843f2880d209244c44088c5b00e608c47a64c5ba462044c093811d1da2316c62e90fe98a700dc6438083004e44a43f291311d06044c093811d18aa3b3c62990ffa6ee03b40f291249857013c6158083004e44a43f2913128123d22741c0731c9708c47a44c2b809e020c135845b07fa013c89487e52262009c20d8415082e1f8c741911b04961f6c3f38783155a43fc1188073023a044c862938102ae30ac723852f01da47440dd91971c954e0688d916109b206cc07580f3009a119c9ae50ff81063972741d1290fb61e0c1259027004e44a43ed880d0fc2412440880831d0639ca408d1cd02262042741d1290fca44c43ed880d004e08c403981131cca20462718497087211d44088e830989345e8a586550ab11fbea2287ef1a2d2ab620b93bd273e4f22027c42b0852116c1fe8aad009e0b4c168938120a9013e214845b07fa013c2158aad082e03b4a9c9512809f43fc02795a6aa274fb48e181e523f6099a556cdf1022e2ab46d74d178c12151c2cc843b0be92ab620b8aad0936345c0769512aa93126c271814b1995544e20b95392a260b7432c82cf0c8e2e8c8a59548aa730ba43268689196e446c57a55138496544c0dc8e85052e014aa89c141277a1e143ee83ed29b714bc6fb4d178496308460f8e311a2e4f24a22846f1c6e096c12f901f29b643e471554db983e308426c91d70282056c71c93bd05d613dc3c283d519de55f40dd4d17983e30843f8878d277a050407692271d0a06e2556caad1ba6345c98b8e2a9a2f138c24b8ccb028246d2556c43d00c2536c55684e321f2345c3f454db892e2ab65568e29262e3742556c24b0a5e2ab2a6cc2f10405534e0078056a90f004402b5443990e09a2a08ccb7174652da9f6c39f075606e25dacbb321262ecc5da4caba7da424c5d98caaa7db1c74392871916bd2ed63988bb497671cdc390872d17654f7e16e865908fd4e9e02d81b1274b0a5c1848a88a507009c9415381806e099a3d8c7b1010d4dde83690d3079a06ea94ac47509c644a49c090eea3e747cc0919295104200048989322a49b129c926536babde1122870d22123ca43829afc4eb08924be487c534584c2224a99ed56b26bd4cae30d878326ed334e3c8878319a54bae3c1903aa59304d48af51e7855a05a4899803f2b3645aa8d0c5990c1e0ada87ec16909b51fe624f84a108421c049a485d70bfe1b7c964418ba57e0094015818a8d5b13f43139443100233bc0c391728b5f1b849a4451d8a3a16bc35687f89b0f04748b34cdd826a511a66bc037012914a60f685290ab133460a192c4999b045c1074ccb888211d48f393c8998b06bc9f383e3073e0a7a3d4c72d2a25080e15c87a9040532ee04d907100d232dc5d1906f1a0632ec05980e905d652dc0de81d7004219e431c4cbb813641bc919828d08da11849f64cb78c7e534a5d1c6590c8e11b254ec11d189d0d165618ac10e3e2ad2199c34506662a7454a8331152d2a761a1833715392d8665b8b6116a21c945d14b618e461cec5b04cb78e6e1cd438e8b549967138c60c40cb8192032c0474cab8e2e280a653cfaf1461327e3a285fe993700b421892eb28d5114630d903b260a1142643d0630756023a61bd25b00b130462648426981b04740364c098cde1a8a5f8c4052c412fae4da89ab04fe26925ebd33d29c12f4e09b8bca97a30ac415a8153025604225e5c6470cb20abc15a887f88da02f2067ccaf019e2f2c43f90e905670acc1578bf490ff32bc0678bd110fe2f2a5e8ccaf019e08e407b8caf019e2f445eb83db0a7a) (ReplayFast.packedGroup 6 0x3e414a8297155656fc62f8c1d023a2a2a555c1bd03de0754afd854281f30f1c1ed92191446063405781a3294206bc22d83c5067202cc5558ab90d1a56fc48e80f9083e180a555d1dd070a09641078dd11c1e047c5554ab99446181407cd1dd01f22bf455c95bf04b2083a55ccd151a2633e48c38d1081f337447188e331f1a03e2511c2190b2a164c0e88120930f28c451184c1133d048656c829e8237046c6218dd08237046c76981211d59046e08d81151e3d0f1e1e38986956314f42ca4987831a02bc9f391dd1466261a1a2c34515621cbc38c8aba95632b1439a8ab894ff29fc78f81191da529fe092811f1d590f1e18283c7042e03d21e3c3c7060a029c0578339031a036c53f8ca1190a03d408b91dd156230f460e8ce909f2317c923800522e929fe15783c724ba490a53ed1dd14f90ce62af9225067129f68d2955d156123c6a4d88f094f729fc55e8a7b0ace29f255ec573157929fe53f8ac10ad22afa53cc3a114f11026076840891d707cc2ac47fb809a252a235c46b0d8e196a1c2c68b074656fa19cc33911d60a7c3fd81d1247a0e1219cc38511d62b6419c48cd8ad628e21c2c8eb119a2b641c2894495b30e7c34681f12b7d0e1646688eb0abe0c141578ad907092b9e2b48a3a95b31a34660905e94f32ac40b84a3387420f14a5091a4929706bc07a48cd919a23ac14f48cd91d61fec2af8305055e07444668957128a1a3448e85590ab61694b1a48eb842e490c0e787fb060a0abc1e2901514651fee2af8305055e23ac10b894b078a405420287fa929723ac10b924291d72b9c475852d15b2071c14a89450d1a252ca63891d009a56fc02083a122d5252e2968a7912952b6629681d5037a2b6457493e705c65912574c52d055e4214346894495b323ac29683c515b210544a2868d123a56fa573ca110ae226b256cc52d275e157c56c48eb8a5a02bc47593af0836157ca4d8ad9835e03b422c840891d723f42b888ea95af1c5c7b14ad58ff62dfc5bd856716f91fee3fd8a0c9563322c084491d83da247253cc5710ada243a4a5c91112be15bc4ab494595ce2bbc5d58ae9175124760f994c6831b0e7418282af015e29e48bb8649031a340c8434915895a28622f8c5f10a95242e56c88f58aca2e12376c6ed11ea15a45bd48f595aa1bb62b0856f15ad063647a90b3060a0e748bb90a915620f740578a7921320abc324898f0d86193c75487d90dda531c0fa86032ca20c141ee82af0166180c2aa8915055e263c18292a102f212e44a489450cbe242c4a1894b123a0bf40c6491587ba263c2bf925d01e923d6182839d22ee42a455883dd0d861f6405786ed216602cc14a81ef298e10542ec88f5129224544a183550b6e3d7a545cc1d1a22336411986d515152ace5598bff024a303a559c123024e31d2558c1a3035229e61ce8a7922da426253cc41d19b929de1ce917694eb29d453b8ab109822aea53bc4bf097a2aca53aca7714ea12ec53c5655807e023a12cc03f04b20252b29c0b31186531ab28c55f0aa91bb60de86ecac9f47349119220910322049be543f843e50fab26c86925f24f22b25c0ed2879525e0a18863292d2ec63088693176142962e486e88bf7108426f90a50bf60eb4284870cac8f169c2135641a9ca00048cb563d89fa048c6194cdd882e33729dcc0312336184c9dc563b887a4f249b5846f0842475ab1bc931268d51662cf809104c249dc9d9916b0c06405c2e95213806210f490951818d3e417433585d2a06b4c9409191808b5b10dc0a185ad01091be60a48b0c8cc300dc048805500ae321c06594588bd319842b6868087334a1c81a847d08ca04420c6c5e90e3a0e64340818d0df158ce35e870a986730cc443562f89ee4de2b14c47509da1232822c0672089589e38283ab09b557fe047803d09050dce1b986e8ab7712740a290e081f710e407d526989de12740a284392b764384412800924d14ffe32a864f09512e9e9ff84b695db1954321846c95d70324268817495d315a45754ae795ce2e9c574856315d92e9e2b8856b174d1f5e3eb868095cf15cc2b3856d15cd57be2c090d8abbb179437a863510b6223aae6c04301e94b5e2848fba99bb42648bb809b094e49ca32bd1571e1d05ae25193270cae05ac66e92d6ab534b14982956882c3056c0b094b6ab47180c2ff81f10ab1567e3bc95dcab274f8ca5f51c9804647229dcd2f92771314e0168c52ab1f22642108946aafb099404a556588c611840875553826248da8fec2630181424e41d88588faf47e431a46af8e620cd41dd87d70d5d2ece157830305d52e961d691fc96571c945d24b2786a20cfc593434386620d2c1a18b2a96bb2d84655909317662d72a9cc2d305ca03d2a89c031232f4f34982924a889f492c982844e96132c248cb4cab8dde32aa9b4c20d26d13ff63138ffc9e7713f479d43bd87160ef249bc443126d4a7604d929c9f830ff47e05489807256a29dec66f08bd4eb611c940288cf0bf4a4440d181a2119a67ec0cf19f946ee29891baa4e701a493951b9a3720fc29d3c6bd084d39f69d6947b22d52de673e8b78a743050c52fc4f90936464c9bc8a5f102d4e7e04d929d19754a5621c9294a65710c49958d8aa703009c9235377813604c4251814102154dae01887012427180c2ff824b0a8a484a9afc43726bd4cbe21c802d263b)))) (q (q (ReplayFast.packedGroup 6 0x55c44c7497b92f626441438984957b1d149a34abb861a1a8255cc30d0eae3022555c3a309012a761f0946d073a043241cc2c3107129f61d595b29183199c1a382b886f30de485c487f8e920db41ef4105820a0c8a3dec0c70031196641987bc8bd758cc86885d88bc702e405d82c3027d178620884e3095d13b623a8411081a13ac27688290986178c2f593bb25f20fd2276c475081a1fb440285e0856b13b494542b3886e10d46df41a391823254a078c03004e29f44d08c9505b60b6416782dd056a2fbc10882b3191233ac8e480931a0e1dc453a877903464d92159c211004e191c1678bd118c64afc08e849b0fca4464b17937922621b2468c84e100e60f6c1158761054a0acc2c386a4856b191c32c82af056a21fc46089a1059e0b745d1897301ea06aca6448c194fa2302545c56d142129f664a8a7d281e2a2a532c71d14c92a2e64a8525180529fe2cc84430ff929f66518c9501ee020c6018bd301ed268653f80cf194629fc64a811714fa408c22b842b134129f61fe8a7c94ff32542d58a7f022e08446014a7fab7a325253ecc952b56085cad34a7982a6403a53ac2b1056a128c9fa4a338e0233ea513c567127128862038a54943f125c87049eb85b60b3c11495a69113222489149a18422307a4cec2692a39254621594488f63093c22187b091c700c497548cd855e0ad482148c1819e328a3b6c9eb065e27d2061c39701861db2451c5930ae60a0c4e54593919a28f2256c4ad1e2913763638638897f32044a8429587461c3a0f7c3a30e9a0f920f3c6bf2081078e20b83a10746137a00cc2c30031068e0919524831f0e841cf8cd6831b10dc7d640f98caa452a066c20b072902ce8ce8056809b0b9caae4019809a033405981e303ce029c00c88c10041006600c9652819b0c1407c804d05be0f740d481a3035e0f7c0c680b3052a13743a480a72942063c7a381ef019a047c76341efa942261c84584ba831f0b7c1ee81a3035252840de83df0ea61d240d781ef132e063c0f98605019a453c07694a1144e455c91b84010b263ef47f08ffd1435033625c80cd0689063e464802100ca063c47188a3097e289a4cbc8d9115e09f445441ef85be0b9c0f7949311864d7226ec295060a03e402682df07ba06bc26e429581f2013418282df07ba06a414a4993893e136a026c0af009a0a524c6cf47233e3d7a4bcc995132e1c5c4c949158b0a48923fdc98d132615c44bd44ad89d21394789446b8abe15649a74339931625e425f8996809b0ce41d0818d02265284026411b885a174a026c04d035e469408d830503a202cc0c680f9070a01340d783e30eaa4694032875706720b8c0e381cb122a1fec235404d82260ce41d0818d095a528402691a493373d7c092811f1d5d11ae16380a7055e531cafd841d083e519423544dd81661372026c0b309ba044c07c84ad07c61d4c0c6833907425284089830500ca422c03b841503a2072c0e3804d122b4ebc2ca8a7e89bb245450f44bb9e8e049c08f8dc6895b06341c2833907420f2405984bb09ba266c2568a1f236642e24cdd21913e228b451884db094242e4517834115ad261e20b84da8977044ca5084bb1eb6289c91b91570dd2436c4f88341145d12ee50c899b097e28821a2c987068a268425d899c944f45147ad44bd9ec63d6c2788f58868b12f425f8a2686730c1407c83dd2b7e06340d181a9294206bcaf090a9070a0ce453a8f5b189e03b45ed864d068a12a451991571872138c7ac923f260d29d608f8c4886735784347833894670d1491b91570095288e047826692830e840ba48ff873e07bcadf43c7822e101219cca75195103e607c80af052b02cc4c44121824233346f28e211c52544c70b4121822e33346dd40f981f2044c0c680a72942043c0d184170529046e089807681f30f1c0898077024203e419c811b084b03b420244098812374408f8e0e8813049c7ae4395837a07521a2c425024e2a72090c219022603e40c68305024219ec2c2853d068a0b8c324868b08121bac3ac839527ce52848ee842501063b52212c2e705c62fdc08f8c0e8813044c0d791dd15650d1610c81210392029c1e38345022603e40c68305055e0a7c1cf95bf14fa07bc0d780ed11fe531a090c3c7055e4c54090858f03aa48640de9084824304841e3c113078e102407c908b085603b4200440983a2063419c80f9078e06bc1e281a307b6102414c834501da48642128a23023e0c146e8894117ed288e07c8339181e383cadf89418b1e247447fcf8b080110961e3818d078a068c20480ed0456036c093811d189e3534adf802304b223fc7204409822652821e3c113031a0f1c20b8409014e043a204c11323ba4692026d4c7009a03d21e3c113052a422c8d242958226063418282af014e422c5198ab3052a56fa1a2c345035e526a1a2c34500d201948d283db078e08e4a0d43c7816625021a2c06900ca02cc1a291a5035e25021a2c30501f2109420d806900ca0d144a5875500a233121a2d1a507b61ba4a6491e9081103e645e80f8852b52840d1955d14f103e61638305078e0f6c90c80af035e116c07681a3078a029c19c818d01f208e451194a123ba0a540de95630412075493681ef053d0a561c295bf2152345462f8c1d0dce04741a240f9878e0f6c90c8a23031a02bc0d194a123ba0f1405383390dd2) (q (ReplayFast.packedGroup 6 0x24d61d88073126a4f94abd8948a7cb4f94abd80730e62250aabdc3e92af556961b18ea8a7cb4f940394aeb875e069457554ad875e52b2945c3e9251555ee337846caae319ac35a86e4aabb007c1869642a0a30db48285529883e54961cf9604922f16cc48b496192aa16e44b042c587d6007c2a182c503a5081eaa395628403081c1648200aa0b52e483380baa9ab0ebc13653e58e5a237283cc2d320f14a2e266847c92a725742b68952921f107c1f592a08ad315a4487895e91830bbc4604a5f8e2e2372487c56b121d258e2c288be926b24d44b0895f0e5a24ba49ac963126a1ca449949638e6e1cc44b148c791ba1ca447047a388de498a3b1c0272999195e86c88d2890b0fa446e848b090a22749f288c680e70fa4461846d00e6007c16381d90cf2230a039c7630cae01cc6f58e1d11861e8c69b80252a52024a3d1c7630cae01cc6f587a3083a297c450939f2515297e08981331bae297c9d0814122723702a63c6270f013cfe24d95ce922314d42e947a38f4608ac0138f632c723cfa2b4c5670ad22442888c1e90ab9400646985e511c91e8e6fe86578f46195c7bc4f458cf202f232bd40f0cae01cc20a807b2116515c45d4657882a195ca248f628caf503c7aa83b30cad1e8e3d18f55082a214279fc0731e1d3a8634682e305ce1a2c8884c4d882a01ec1b7908a8f471e8c46c444d89fa11323d1cf6f0c4e186c3d18ea120011e8e30d87a30c5a09cc03980f70c723d8c1f18c4d1e7e50547a2549b928e1ffa750c62704e601cc222841f1e86012c7509495928e5692585c8bb11c20d1c45947a3883e2c2a061c0c30f4607fa68ec55f07fe22fa585d0f71a3901ce585807317eb100445f4b0b9616004c07691da8a671a0443a88330a652c2e45f807307fd1e2e3ba950c80e7230c8ab878b07d2007423686790cea19f4585923300e63e2c0d78763070d01ce7b1812700e52c2e0898073803e009c1f787e522622fd4039478b8f160fa400e8e1d1a6e00b4012949508da48cc95f80db16155256089878b1a6e387401684152c9e3f0c71754938ce6150a3c5c78b1f1606ac285801300a6015426783e908fa227446e8489118d1e2e1f4801d01da1e2a928c0670942591a554c1c700412a86554832f068e2a82277d25122d103ee27780fa9f1f02fc7c780b6a90f10a4893546d8a7a37daa32c2c3048604e4b0c5459804a53f2a13cd8b260a4f6a817c497205d50363148f54a7fb2dcc85785fea7eb1a343448fbca7d71d4c55d53dd893e50729ddc4a128394bce4d692f3141d4c2650689ad0ad2283a979c57314214bae7b1822d1ea9268e4e489a304fa26ea950c2df0ab224c2945cdd7023237aa84ac5590ab6149c82cc7090c052df691290950175242e4858b7c9f1b0b7c38185568f63183c11887b1049e000482c4831861e3e32179c2f30bd118ee2dc86650ae2525443a886f106620c4299863b2841430617c85e921824762933c3b1050e2faa3c7c78f003641c292cc21b00b6521c18281d2a1fb128c87e5247a7fa1fd2921c57b287548fe33c923d88c211b232cc3a1073e45aa15cc2b90cb2402a91dc731050e0eea3e6c5cd0f9904161b1810485330c2414c83de835306a48ae521186120a641ee51d9871a0eea8e4c30106d20f72849c5e72932424c31a47818f0201c28d8d2670129467e00a80b6840719a4101518786020da41ef517581ce00628a8c68d03e20baa883d1072af52dce2ff81f10c052b4e5ba8ad30ad22dca59ccb4117160cd459c51458a5215641f58020889b10dc669844ca1670e340ee82f524b1417e2cf85fe9a8b13fc6a2489180c622424c6c98d161208bc6f65043882e1152817c4e7280d3ff60af91509f831b841618243284d3eb69ee94089f1b079453e4f5d8586090c1c34f1f886e4762757ca2f145a1cb44fd46f789d61bda756c62704624bca37bd4090dee4ea268cc15929a934562cc87c29a271a4cb144d118a862512683c0831ebd33e63648b4699d710a42eb4cdd8b8a172c2134cd9894a5072666c3010612075a662d2110bb118e620f8415048e18e42ec4c9584865242645c67508d918e636e86e30c71321620885ba98eb125c366923a98d70b7c168822898c70e840bc4c5f892e10fc98c4c4f8b3e10a48c04085886e56e40424c43886e53949c7800126112b5e251810a9147139424b93ea9087263c15147bb846240bc421884d0f0644c481d800128111d9e9058153025646c22bac2310aea3c2a2bbc49f084d15d656b822b0f7614b401383f10fc61d9c29e8f091e1a18542968f032876151c2ba85770d22228a3ddcad70a5a14f47848c431e0a10a42a08c6d045a3c04635822b0b3e176436e941d0c72296c161809d0226047405e8ea508c21eea621c62d2a092b5e116822b1e022b5c57e8f0495af31dc21485d50dc23c3c62184590a2a2b5c4324c439e1a18641398e4d04d6093c4ed451d8cca147261ecc8702e930e624b91cd069a12ba607c6d5270a4afa604cfc100952fbe218847509d613125edc3fd27192eae8ce81db015e46125d4c6030a4e15625c2c4292992516422b4ad78226047456b4afd95fa44a43ef880315063c1a5bfd4e51c9d2dee013811d11352bf689487e52262009c27a8c3329ca30340898ad71c992bbe36e865a95d3101c5044ad7a2be3a92562c23928192afe831803d053e) (ReplayFast.packedGroup 6 0x157c2b3865685730ae447080730776107c20a83eb0ba633f41798355090a2524808875a8a371a24345875a890b01cc38a83eb07d2236444e88bb119e234c17b8665201620d441588330ed621bc44188c10bd222cc46e867103961a2432d88ad0d5250821aac41f082a174c15c83bb03ca0b2c1aa804b28f90d561dd82b911c207941f5848506aa1562179c2b9083e10542e98cfd07760b2c179839f0a351216039841f003e004c00e85ff0e9a1d3c2424521a002236228dc1e5083e004c511917b21ee20c2179c2b905e60d5610f8bf485e7004c15c841f082a174c67e83bb05e61a24418808f03ca0b2c133890f04d50bce15c841f082a174c67e88e100e60eec0f282cb00261d6c34583ad05e50ae6470807307760794165841500263e2c22b850f0b0e0d54202858b0eb61a2c1d682b91fce0bce4188a228573236447083bb03ca105422b85210b0e0d54202855f0b12162c2d9851b039614cc33280730e2a0ae44968933123e402c9f082f28573199452885b512ba249c1a382b88b6b199403987150d021ea443a89231066402a2d9c5b5039616e42d985328ac3233c2d988d886ab105422b805107fa161c1dd81e50a4223840398f8b0a12143c165841f07d6004c00e863121ee24c42ff86fb14461d2c0a08355289215842ec8637039e4244a8885e28c6f0fac00f83e903b255bca0945618396073412185b90ac214cc2d98fd71c624a547fa4631a72209aa1aac21b082a115c1fe85870776079429088e100e63e2c28782cb083e004c3ad868b075a45ec1338a2302820d540e581cd0ba616e42b085330b66343479e91fd25763bca1aac3bb03ca004c16583ad1446099c8bd8ea90d16105422b805111c201cc7c5850f083e107400e807b0bb218c40878355234a23ea318c21b027e058c8fe941112e50d5620e801d06aa043c7af91a50b6e23b22dcc95b125e257c4aa87a5124915864a985610ace255a2c3cf8b11c201cc1dd81e5082a115c29082cb083e0e7c3a785ff04d114861f589168777107c1dd86030a42238447288af11b2234c38c894f111a20ec4389499119e0efc46e8567254e073c45943bf8b0e18da1ddc3bf074624d438285b90e9623841dd88ba8b731a2c1df82d907d60fa41d189350dfe196c33788e0877f238403983bf0e9e1d342dc45e79e96093c731452187d644421dfc8e100e60b2c20f801f0026007445d88af11b209fc1df886d077625243a5860111a63e2c46485e71f4213cc7d343bb915e236413f838d00e61c5420f83eb11ba197c17c83bb0c0207a42ac855f0b0615f434091f90c610eee17c865f00e61c5429d88b7066a1abc1dd88cf0faa148443888d30ace1a02436c8bb11b209fc0d180730d160fac1f480130dfa21dc32d866f09a222944368bf502fe015445080b111850efe45788bb11b209fc0d188e100e60efc43688be8cdf01cc3b0866f11850efe45788bb11b209fc1c680730026418c165841f003e007448c82f5077e1d8446489490c02234c2f38fa109ca3e9a1dfc0730e2a1d2c46e865f05f20efc3ea88711a3a1a0248cc2cb1c9a3c4478a89191f164a2c4f6491985963c54789935f1e2121b643b868b002600741ff840110da3f2c02884d1099a036248bc5830ab121de2848f8a90db3e2c3b0858b07fd216e16a82e504511ee602184048f4b158c3d445b9803e004c00e8485890a2322299c9591256255c3d489208a3724d438a88e111a6237446788bb115a197c17c85b90a3614ca31bc41f082a0fac33681cd0bb2150a2dac5b51236245c48c45b592c216dc2da895885eb143c7c542cb8596238417a82250c6e2fd2318c55f11b201cc38a83eb119e16342d9855d0bbe18c231bc55f00e6236438a8273082a111422b85890b16160c46788dd11a616cc8498637115e216414b887111760be42f442f5882a0bd41c5cf852ac50bd610b82cb84e622a447087a5040b237446c841508ce15cc4369109059608140218bf508ae0bd420242cb80e61c541f582cb03ba077c1c588af11a6239457885df26a10bd62338877216a21d442d85730cbe0bf40398715082a11147c584570fae18dc28485df0b66233c2bd90010e9e14ec45d82f5116d1e96039871504e610543dc855f11b208045fa84451f16115c3ab874b0afe22ec472946911a508062af88a90026010c02b85850afe233c46986650b661e9410047b98026081c9128415003e004c22b840500a658fc832438b87d607740ef88af2022234a102c2fd040a1ee423342f585ea0e2c19a923aa8d31aac1c795dc91df23bc2b4857312b53a064668e8089bb0e8c26e457787d215da604c117181121fe1d1887e964f08f4a3441e78d16079a4a5c30b129523d62b788f486970d2c59353eb804e0fc20f7c30d03dd0dce3aa8372a6d3098c9b453e58cd64faa039c6c900e549f68d5927ca6d710f49b54d7f81de35fa9d0c60d2b1546ee2cc91ba8ff3105c3fc5165807e4592425cca11095432608c93a0982b05ec60a43918d120e4252fd5ab219125261f595ee928701cc47048c792862392039c0731292231a477c3eb0abe15a42ac895c918f23bc03988c712bd244e1c9887691df24d445f84cf2ab90d561aa88ed0682244a1aac355067e23ba49ac9351175252639488d89287250c4708a5f00e5137620f841d05c60e7426e494380e655ec4a487191285))) (q (ReplayFast.packedGroup 6 0x93431c82770b72155417981351d490bce785862708f109367818eff04ee16e478082f31d4a3c2c313824c84ef3c0c77f86390aaa53742dc955304ed04d62b0813510d21ffc3c19447258a105c9474479893600c421b806101ee31b4333886926963c1c40087ff04961fcc3c187e70482165c9629393279205042a2846f027a0b0ca4486070f1e50948de424d80e610dc22588010ffe061c3c187e7258a409c9c993c9028209343428f0b18d21b5415b85c30262026c8dd8ad708f23c1a354c59f0d4f10dca4d938e8d031e0c33ec7ff29a116e62dc8e4c8cf713d48c594d08ce3218c3ff466f8b3e4daa1b4c6d109f651049e342f389363c04785811f0c4e1b54434880119de12d213bcea504ee004c018859f085a019407b8c6d1e02199c7838427093e12843378f090c5a59341b48a5708de15141258245283a181c3fc84d30e1230447879489296e13ec179466f8026167c032842d084e128424f8c6d01ee14d49b589472426046c78788950dde1b2431784fb076a1d02333c14b05e109de75280130456528c08980310862167c216806501ee31b4a0a8f090c5a51acb26836914ae1ffc2378545049609d413b878310c64b1478381412912109c30387f90e1230441f18f0f296e13ec56746398b7218e232bc79301f918e67958e4d1e1a3c0c77f8d8b260a4f6231bc013006e4b6c64646318d8a0ca22f1c49709ca12ca2aac5551ab516e62aa844521e6356a2dbc2232bb116d6b1b905e8b671a34b1645879d0601ec20c90f685f711d46f1418d89360532061cbd703c250d40c682fb018515f638093fc8af349ec8d84485890a4eb22b4c23704c22afa2b2c0250086111440087ff0fba1f9c1f8950929c115863138f0a8aab0094a668f028a6719142544521992a107ca15451b888e3c0a26ec0e9003112162cf89e304c208e410c8603053a1ad47988749217111f609594a0883f07a42be90ae883b15d49df441589c63f121f5c4f9086211244008cef272d0fa63c187ff27a50efea5091b5094e29da1ddc58121f507ce39b90c083db004c0f681f300410e2e2bc90ae86d7004c24093a70e1d0da621893d686c728d42b88a3c86b74ebc8578fbc86ab125c7f242f5824624a475241f5807607d2179cb1b163215945664205868e0812178c4e52b510b2e218956925f20fe2162cfd71e7a3a6c7fa95131fd10ae61d1830d0e9a0f82157c1e50c0109fe16a9182840f355c6b195351a8d081633388c1110a1b5a101cfcf1fee3fd47d18e971c5208c4100c24f004e48aa0bcc2f10405045613f91d8820b0b4c181884a812f1ad4335883c80e708bc785401f85ae0b8c1ee401d8e924fba009c01307d2322c4614013803a01cc9128013012e0ae447088d904022fd200ec0970409004e039801d002607441dd4013859601cc04b8013126a3e2c28483e908fa107c20a801f0cf619f42e98f97127e3e9200fc3e92b8900760098935082a115c03982b9003e00743ad891503a9007600989351f16025c15c874b02f1004e20a841f00e6004c1b485d906b6007420e836b021e313404b82cb020a238417988a11e32381c08a8eca820b0f4c4a1401380e60c041658105040e0bd400942078d4e231a082c07306020abc15c82cb07d60f7417082df09ba54a400c867b0ce215742c7858680270ae40398bf50026014c0758018812f0ae445488e100e60ae41aa82cb083e105446c899705060e7c45691c906d207442e98561012e3d7c45b8341114202d44614097882a4264124812d211501ce47080730e2a121404b855f11ba22cc0bb8207057222a446c8283115a0d544cb839f11662384165841f00260cb42d9833b116e3aa4082808f14462dcc1354207890a081615c817991520814470409785720efc24282b90596107c1f583e90026007404b835511c201cc0bc820706c6014c2b4868d0ab2155416d82df16e61bec8ae865b058a3d121b1c09706c60ae41aa8013040e014c185817905960b141ee839f132d0b161b782c486c71c5424288dd116616cc0bb4207882a0e2a0bcc01305ea081a04bc52d090a0ae420a8521058a08ac0bc908b012e0b2c70288d911ba0ae42b988a882f30ae429082c50596068c296848507d6044c1b789350a361d6c3b083630c72161c0d585331bb638142b485590aaa3e3417280910e0205e46d88e03029224044818573120914ce115928286c7121429082b9058a0dbc49a87610eb60d8c089822b0a5a0b2c20e841507d6004c00e8543289219042c381ab0b6a0444268933901920ebc0bc90630122404429992831c0916d624289350b0e036c3b084e10eb60ae416583eb00262bac04785b50ad2155438092831bb6380c6d894971b8d16d67ca8e051e2e3b249c08e74858b107c20a85d9058914861658f470b0e14842d9c8e111660d4c450452185963d1c24282b907d614842b4855905be06a458545698ad224344ad857312b914861658f47161606a416f95291f5242bc0d483a30a41161e15c84150026014c1c5453391de15a4486448585721214299866d0026015c029858520c914ce20a84850a66115c2c284048a67258cab1448585720efe00f81d68777158447043559152236414388ba8573238415c835505720bcc4704355839a1582179c8d90b6e22b215cc8e100e61c541f582b9077e07340e788d911ba22b4459835102ee) (q (ReplayFast.packedGroup 6 0x231c27e807f088a248c16295a92a6a05049948ef29247081c23c88c7246e54d44914207a82a11e44638207282a00c421892ff010a54d43ff81410f061f9c8139393049615144938ebc9253087c49f4927a64e24bcabc84211d52181a103c03100fe465c98f82071b31247e25085a7084d231e4638479123e3a6c91b93d3022620040988cef258e391a48fc4fd282a4f4c4008cef263e351c48f8f5f125239dc11b8926923f24bc48f4929a7a620243d0880119de13f448ec12522d205048c99591092a4c9c72448c7888a2474879847909fa177c21880f725fe20043ff88030fba1f9c1ae8929118e030c6cf4929a106246248ec0f7282a2464357c2370b0d0c9623c83250d5e24746d7892909fa50643ff8783258a050403088012b96125401885ad1b8a490427e9419100233bc6c18dee8017002c6904929806216b427e8dd527a656a48cb8801028238b467784a32482360c708491d88f224747338061006213f42d68929283220043ff95cb0f0612549628141264e3aea494c4fd006224a477a95a9232e05048978ff6923b11e448e892b09fa50643ff8783258a0504813824b00c22004ae5849500624cac2d6800b1266087c993893f1d6124ce9938d48925724749e987ff0f06409c12584fd2b52050401891970b5a24ac10f8933126a24fe11b829e926b3b349948fa6926700c42d6892b08621ab47b0892f1d7d24ae27e80312b52465c0a0931f1ab24ca46cd491d886203dc73593a1123a087c495823721fe38f2495c92b1cb924be098892da89254ac20b939e925710c49d086ad1cbe090409e94492ba2561c3c78c351c7a105c07481bd253a0baa48ec4fd283220043ee8cef09fa360cad892bf1a791abe192891d1bf237dc192891d086211e4a368daf1256087c6fd892d04724eb44f19481019a06fc2ae858f24321d4c97f829d0d5e1ffa496d32b1bd924aea36892b265624b411c821926260a7c1cf839504e124b698f8d2692574c7c69a491d923a11e484188e508624f4c3ff87830fce39a403080312a6a02148cb902727263bc40a085ed25224c9a494ce9d2a6a04c477a491d88f2420c47284fd27a62004677891d046e249ca9a90ff1d79249e87f891fab22392248ec4fd1cd24cacad4953526ee3b2a103c4fd1a8e56a40a09329040d23964728e9e922f48dc0988e3c919f04c475f432588f20c944678df508624f4c3ff87e72b6d243612193fa919f11e446785ab088a245c486891f1235030e22280c30095233e48e8445119d249601294ec924704c475d491da63e11e2467d083119d245640087ff123a200a192c479064a24546fd84312742111460a8ded0d5a24866f794291b8924763ee87e706ba038245fc169094644cca149262864b11e498f8915088a233c6fb8479088a22fc223847927a620041928cef00ce349401b891d1b8a05a4899809b19ae00840de959a923b049496343259bde0b0c1928d24917f4f4c3ff87e7100233bc27e8431110e56440008dd507ee05a42519429117d245648a891d12361114223891f822e35d248ec91508f2245e48b891b8b562466222804a922f4f4c401835d0ffe1f9c40087dd09fa1114139844701c1237636a8c8511b9245623c844521e62454281931f27a620046779591297a355248ac44521e6019c23c8503263e4f4c4678801085a14f4677891702d6245248bd237022610442cb958302352456218890f915e35220b8c2e905c605c488f40c384e60382005d4270b3210c430694b5100e214c2f980250016030a486c4470095233e4c088cf0095241645d8f55076e3d1a481c71b148124060c7921091f70cf46fa46818d02409a44cc445067a53446e787ff0f061f9c4a390272726108412585451132495c30248ef81a20442402c79f100a4bfa476c2670c09239601884fd2b52465ca9a81411ff24ca477c48e184c216ca46ec6d522792366342868707e9234e09887f981364a743fc48cf888e3692070c02d004a314ca70804701c20fc2061c031296a18343ff934b0f06030c96248c98d6e22da463c42d047e161c97b48c3824a3512460c47909fa167c21884450802282428985190e0217fc2a29395059522fe3d191328acb200c1ae802d004a486c2b248bb8766468a45bd0f72082109a459c12502323532457c06325e122b6316954a914b188c45248a988321a9a452c4fb2a410fee0a0824b07f5228635b84a88027004c554489d80264942442c01319b9220e00991d490ef004ca9847bd80261ef20b5c01302d5031e00980c690eb004c48e486f80264112436c013248921a60098c10907b004c9364835802655d2419c01329391ade00986b69057004c9ae47f9802649ca3eac01325b51ea600990388f4b004c80944278026109a052c01301491e4e00990028043004c010476b8e02144a382c2311dfd1bfe12194028daf0b0c19246af8f064cc233dc7dd27d518e610b82390a7a278cab684dd89ba470a2e1c217022e08e429e9313053e033481545b98b3e251a2b0c94709f61ffcab44479826a11e22aacafd1bb5103e8d2840e88f32bf46ec43698a321362179d37b07d909de10b8baa849b186c82b41359e0604d4944813510c216e409a824d1d4a199c24d8f011e0e047c1b48f0f10a210649b5424d826a16e4944886125323a9412695e31e190936752849b133619ea09acf031dfe) (ReplayFast.packedGroup 6 0x944061847907d610c497f88010fba113c03580c308f210c497f95411ae50946768825107d6111402582b7093251cc64d861f1ced126622282b888e7352c96c42b784a20fac2188031267e11cca3995411936187c3148a831f563e9415b8f5488e7359c218946b10021f746b9844f8a5e0fb2128c19b04a10fae0359239018611e421892ff2a8248dc09883eb1a910bc6337891f0dcd0946a998d70833701ac2af80c305e24234216841904a2066c218844513021a9c1f48e99262e392424d84f5089220043ff8cef0fba22bc3f384451302310461f855f0862221c1f684af00020fdc239851c87d32a0c3ff87e7086256da178c431298201ac2af80c304a2033c1f4819b211a106487b920d026e48d46a3894705e21ffc6cc956926d613ec6d342f1826e48dc33382f11aae050404d910487d30fa40cd86a904a254cc6b943e984a201ac2af80c3026e10c4222923700964e3c2b28d46858b1514a55425180d6157c0618ed100d6157c06183e9211a10640768137119a066c2188251128e1ffc22584490c4e188c27090f724263d540dd83a307b2087c8e1425180d6157c06185ab088a012c2188e5d0c4e112c400942f19de061c16284f504a10fe691782272a990fa60cd806b0abe030c1f4908d08320fe4454908c87f309cc0d190f7241a54cc69c43e987d201ac2af80c303360fe4a998d6687f3189c8d7843108961ffc3f393930a8a1e0c962814110020fe49af8d6e87f333bc98b91bf1a9235dc24d84fb0d9a12ba1f4c5ab088a0fa4a99804b1a750fa62d58445235e0ae2192c4f5150d0ae60258d38856f4dac20c908c852353fc54142518daa588c15b41e38942109a0cdc06b0abe030c0cd81e3211a10b47c441e380d6157c0618ed100d6157c061908d085a066c0f18251284e3d42128d08d085a39a20f1c42d1231066e0f1806b0abe030c09b819b0b5654cc2228d7501da089467f8cb71d0206ec0d884e1028256a44c08e6a83c716ac222804b033639ac7a9806b0abe030c09b8bcb033654cc21884450c4e112c40387ff21c61e0c3f392c5279205042378d75211a03b403b9489036206cc11583b1052207dc89d8cff001e00ec65b80b7220256fc0f18510833701ac2af80c31da254cc2d5806b0abe030c22282510096066a128c60d0b3210c4a5a880710a617cc3ff87e70f0620043ee95e302f60184018934b1b164b149c993c9250a1fcc2398251028203140a68549092a12643cb91b518961f4429883ec83373974a5a8801030e578c3069199125634e20bcc60d2bd103861f1890513ed030e0618479064a066c0708df681ef090ca7940e181c253440bc80e10ffe1e0c9628141204e092c21887e719a614ac07b93930a8a181444c82b90a7e0e16345809b2c163aa4851952b08c2490215cc21f057105e607087ff0f064b140a09027049610c457987e719a613f49e4939308de15140f0817928da087c021844505360e1428c83e9141226bc19682c30b0a279c516866329b10e1622286050e02144c1c2417981c21ffc2188cd309fa1e0c81387e7272607842a293c908de1114962814104962bcc10f80430b720a6c1fc851907d226bc514832d058605e44f343f98c0a163c380874b070b0e1470143e98a320f8c48289fa8537374c14d8e2a81c310c497f880119de1f7407083e92b5e045c10f84fd16de360c6d943e9923636ba070c3e928da03821f4cc091b7903866d787ff0fce038400094cc81c3087c9b493150b3e10c407b83f90a8a24c464640c388f20c940cd80e101850ae62c782a3298a0ae21c2c6271455038601884fd086203842d6931f1a424f4cad491970ffe050469794a50fce128c1fb92410f450a6e25184df040f081ca5240e180624c7c6999535232e167c6908d2f122a1ea2061c325033637dc23c843125fe11e4192819b0536200c1ae87ff0fce20043ee84fd0bbe10c40618d1f01c24f0435683eb01b636cc1468daa8187200c1ae87ff0fce200469285ab0fba13f42ef80c285370c940cd847905364c7c68f429b88f20c940cd829b090a4c7c699429b888a012c4608324840f4904754419b886211e427e86af07d208dc10391dd100a044c428841925fe085c3ff88090f061e84813824b05360ec40cd80db230a004401c803b233a074c85783850c0d081e23c82070d5e00c42d6844f1ae23aec981919702824ca47bd444f87d211e410386af122a4cec0899449089e04c401885ad09fa303c6a4491588325252227c4791ad215949e943e988f2081c3578915006216b422783e912472bcc96281411e9a4ca4758444f806216b427e84310c4e1ab49d487ff0f061f9c81392c504960504018844f01ee4f249c9846f0a8a52244938eb318923ae412082c3027a5124a12878f083246f43034915a7a613f42ef843112461ab498f88c7ab6235a2357c43108f203dc46386af022e399c402c851083247740898217046e13f449482a521ee0ec447f918501b620140cd48ff802200e447f81d28d5f09cc27e85df08621abc97f88010ffe200c3ee87e706ba03846b846af8d5e177c13984fd1a7224549e948c788f2081c4638933888a43cc72e844521e610c435683eb1257397c4978e3c918f11e4103843125fe231c27e85df08621ab4491c80306ba1ffc3f388010fba03846b348c78b561114ad882c58096397a103c20708f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c81393c92726092c23785451bea371440284a3040d030e03e8daf026a002c0bd80c308624bfc3ff87e72816157c2228043080e200c1ae84fd15d2144c96680e3009225bc2b5885c826b04d40a64179880e283a0a6c00b02f6030c218807d1bf64e5499f4135801605ec061807d029a05e466d807d0f4637b4005843125fe187c2ef87ff0fce2364403882300fa37d460081350d264f520bcc07d19b60534218800b02f6030c03e8ded25fe20040c38cef09fa18b46fc91732b2224820a6c00b08624bfc3ff87e7029a49dc2a295b5110d0536005817b018601f40a6817907d2380a0bcc17b088a144c2af83ff09fa18b45ba414d801610c497f88010fba1ffc3f38cef09fa01f4ac883ef00020fdc23788bf1b8903163838878801707eca6881fb031a05e4005814d04e6177c23c807d100e1ffc41187830fce409c96293c92726092c0f08141072e031423786870a8a37d43f988050dde30046fe825309ea188c366828f0f5907ee03e8479001605340c68daf25de37d20c6d32f00fa11e40a6800b02f207ec2088217031a0a446fa85ab04e6534427a88070ffe208c3c187e7204e4b149e4939304960504062846f0d0e1514b2488050dd21bbc754829b0c461b344dc89f50e7a1d04154869321650a6e03e8dfc8523053423c853f11250a3e39e874105f21da20c6c14d04e6068c005847900fa4d7c1484179aa6616b40a68273034611e403e8179184234cc0c68e2b0a9238e427d95a92ad2050440087ff19de1f9c9e4846f244e03b414d8e850362126c14745498b5a002c23c87f30cf905e62d6814d001611e403e859f08ee05e42b08d2e88ef167c87b8a5e82f316b40bc800a831b4d7c2d641798b3e526c541414d8d2a4d7c0bc800b0bbe10c4a6888010ffe33bc3ee87830fce409c96293c927260e5c23b81e1064a0fb4457852f029905e60c6855f2a6605e20c6c69529a21ffc3f393c90f064b140629027072e4e4c0f088010fba33bc27a935f0016177c1f686970a9620fc3328799031a12ba0bcc69529a21ffc3f393c908de4e4c3c18807104620043ee84f500fa37e42a286951182409c12592c50282002c23c807d0a92198c692862d0cde20140768dfd0dde05e4a2a8dee8d2b01f42d6843108f216ac222804b09ea36c49d486272b3a20046dc8cef0fba0c94357460da5ea1b7c46445ad819e54cc03e800b08f20a462d68d24851f044c09c84b304af1b447af41fb80fa11e40058d251b5e20d42d6413589ea10c4225880310261ffc406880721c6125c5f7813508ea001c01a803321be0a441cd86b10dea223444787690f5e07ec34a8257051e0bdc24845ad9b5e301cb044179858604e405b801b2b5e3252059c49b2bad002e03e8dfb0b5a183423c80b302f21e8c10c855f00161a9c0309589092a52d43ff8783258a050423c807d2bc646d46e246a780fa1a9caf186a8801752d495a94b51002166403e8d1f2bc601840059317101105e608b844502f21e8a404d3991a5d1836059891900fa18346f694b50ffe1e0c03e8d8b1b5d183603e8dbd0062381c1268dbc863f04bc18f810c8b5b11e403e85ad00624cfc6fb45ad8b5a01f43068411268237da306c07d246218346fa40b3907620240599533119a170c20848cd80fa16b4018824d1bd9230603e8dec8167202421880b329822332059c07d088a230411c821720d60ffc05994b328d9230646088cf00fa509c6dd48cf80fa40f46d748cd80fa347c9dc8d30918301f46d893b91c092026a99880883c7168c0f148a9843e5532404c47900fa0fa44048410913307b48a2483b80fa37ea404d2311be90b161fa82c50985201626f84210c0d1fce286958e8fa334d408b8dbe8f4701f46fc4797875e55f2357c8af0d534c5c6d545618cde158469b46a780fa36e409a802922751a0611e937e8ce30d1c4f2466784c216cc906466380fa0fa46fa46298a2228aa0a6c14d0d2e20ec3cb460d89da10c427a84490ffe4eac09a45ad80fa36ba2b2c11d1149152603e8df68a0f18bc2838f1e8a7f092c34043fb80621e0c3f3808707f64b12298c231298d104603e8d24825b04b48ee432588220c9224cc04b1ced0fae48f8a32859713f423c42b78ce22a0a128d19d2a8d066e20189ac826b10c498e407d84a210c42228135130201f415b819b25123b4411b91dd08f213f497f8277100214b467781871cd2187c46e8e5e833701f4128819b07d611e4499807d088a094409a8981033610c41f5847925fe20243d0880119de13f416595b11ebd0b2e48e8e7680fb0944218807d1da211e497f87ff0f06409c1258237042e0a7a03ec031056e4cfc09a8251033610c41f5847909fa4bfc0429535059620043ff81410a8a061c3c19027049601f420b8419264e180475f407d88f2248ca24847900624cfc2228981086201f447286ad1ec101f6316944908f210c403e81311d7a1ab4759407da04e092c03e822b0c02165c2109053264e3af21f5c44500ed0ade2228251033601ac0618077826e03b403b83ff239d04d62188251085a423494c813525fe200403580c3056e11148798cef09fa564448b42b788624bfc3ff87e70f06201c41184fd29ba00c40429535232e409ca2293930282092c2a282b7246e04c44678eb91d66167c33786071d821bbc9fc42b78c5a18a449a8f550cde554c763425180d6) (ReplayFast.packedGroup 6 0x24fe1a58f62855f4054157434b824e0d2a49ac675214d198e093866291fb296c1f68e1f255637820dfc1bf1c3d23de380850d0ebd239e33a845e8697047c6eb425f84be4b8438190b6868723f447b848911cd0cde1a18afb06962cb419b8b349267083c71a492b9956291a491c25f124524a69f9942322b10d0e1d8834315f5249e04d939f01790d464e089e506a20cdc50987d913dd248e97083a3053924863629176923b10043e445e39f2604949e691890bc5246e28984f514112466754947522ed245e2cf8dad22fd15ae1d79346820300ac5b3856b0282245a045c1010012022a48bc52d2a5d245601194e492174c5c6a448f181c63762431c11f10c52396a728e6e91bb052c272930691b3047475b48cf886622b2466cc3d011d1e6e3ce879b0f221e0c9ce48c18012408245bc4a3130e3aa499e489589fa04646194893aa6a3b0a447c905137d22367aa91f71f3921e67f691f71fc1176e013843710ba21e42ed94f091173b247d1811d27ee4d9a43cc02716662176316940c907f052c621483b8c5e10dc278886325f920a68578604901310cc21b8e88832306444459358900f085c47f8c9c81cf0b0c09c80e7171d20161e78fb3039e090c2cf890d0dc24ff41c3837f0df6545a3f9c2392a291ebea8c95608f5b4c5c72247a38b3e180497085290e06220c80a478b9a06028401042bd84860af23c4c5d10d6e42e239fc72115850bc60768fd3025650f40aa8cba81871e24178800b0f161cfc6db848501851cfe061800b05e21e2c60b82390b3e14f4a0189e30432484c4a386b50fb64afc6968a5f05861cfc04b90b91c3e12c4890478b85e2002c3d180c30abe12143c547a38186157c178807f041d195e21e80310cad1e2e1078db685e30bc43c4d4150185198e08f8dcc85e30bc4331476f8e6a2a9a39fc00b067a3782178c2f10e7d1d3e55586028e7f1d3c0058d7b001643a443291290456044c093873e8e9f002c6b6800b21d2219489488110456044c39fc7e50f163d62337c53d0b73090c154801b29210fe60a9847c85e3167c00582f1225221943ed811d02463b14789894726e639c2178c2f1001644a43ed85b91cc50bc6061859f00ce00dc87b95c707f21d3c874428f923e22da11fc3b909fe065a0dfc4e71c4d030e06181bf0b3e251c5e740c38186002c11f92991c4108fe061823f177e198a11fc28f0806030c0df859f001619bc032842d29ba08fc91b9553207e4d24089852d0d9219cc1788f0500161cfc3c28cef0fba4fa41f880251b211cfe018800b24963344772466f8062002c6968025128e283c3b787db23710a3e06181bf00164a6414784771bc10a3e0059299087a167c1478f590f461e1c3c487eb10524e4c2a2866f1c3e125c2748149098e1bbc82f466f8b3e251c44a800b0cde484c71386ef09fe0edc9fc86d10ace1cfa3d1c03100164b149258cd10282387c6e694a51d52484a147c00b253200c421e8217051e2dbc099852d1b9a334492f8785000a4ae232bc1430cad030e061879980163d2a3b4c43908ea138c87741bf80163dcc2d581bf00161da4b128f588ed316ac0df80c30ed208f400587a30a4249dc6a0802725021e6472a45218a5214823d1c21718e60a3a3b4c1a3001639c4013800b04861da46bd92811e261e6609c91f52a191e3e3f283ee8ed3002c65f960925023c4a3b1c4e31871030e3b490830cc6002c06188111eb1030e005876310ca04740918eb701863c123b4c00b1ee51d8e0058d6d005a2e323a7c865024615d23a0d0af0a951cf638386fb0a291bd604e809b09511bb6034813f11e11ac635a87470dcd1abe45388d7050e22e2354c0690136008233ec747268d164e1ff89c08a972e5430041bf837e152c73444818ac21202299c5330dcd152e2a581bf0b2618de12290188b27002c731454b837e36ba1b9c6ed121506fe0df83730b26503c2a545938016307c7118c2104c2418c01e916b0122164c20c85a508b2156430294af075e1d3c4214593807a098478e8603215e0ebc4c7916486e7152c6fc842b22ae40648a980912892512c2c98f51085635cc04884591e163d7c1d98f8303fa0dcc4d589ff200e0734500856d13f90dce32c921123920dcc84c867c8b27406403392b3106a32c431b454b80163dd2239c5930ae62b9a0dfd0830a96198a056c1bf00ce4594afd81d72ca602ac05684728d4f02eca8d84728aa736b487b806722ca1a9c0e382c10026594c055809d013202b4239865b24fe154c84f46a783ae1a542948c9e8a97152c2148bf110dd152e2cf90f700ce20d401b854b0122321c31b46978496480234ac1d70a522512343c9b5136215b44db467d9372269c19d89a88ccb1c0428484da8cc7002c6f945ad90de22749ee456b804a4b3c1f8454b8a9644e22b0c2df215e24c22a5c42918ee167ca6493fd202e4d222a4cff9262e3be229fc243207d11be1188d66854306dc0dd8831054110460938d6887f721dc8d843e9846a550a1cbd62b1e8d0aa61618139016d0a6e21083fa8523186c43e428f84721e3c10b8b6f05861504a1283ff0d4a0d6a129c1271ec1081ea21906283f704e464a82c301da29720c6c22d1ec1053610f80f680171d8c00541358a7a03da061c0ed0519021687b960880fb044c9b2400b829a030c018800b00fa10c4a9a92ff010a465c3ff81410f06)) (q (ReplayFast.packedGroup 6 0x2b4c1c3c4f5082907c61959278818f00642cf90f70baa4d2433886fb283a1584216841b2abe030c0f883871d52031c152874d18b60ea620192f31515031e0e2898f039e220c05080c72ad602da1c3d349085a175429680c307a20a940e78387022623f20f8c0190baa4d2433883a91d52030c21687f315160f6c201852d06fe297491281f08753030c2cf8019269210b43f98a8b07b6100c2ea86710ac220141d4910d04b648941ad48ad806e023c643806705aa0ba406588830382470a330cf9109e23e4a25ed0b107fe25948338c36877b18ac3178fc68033420c1de8019148e090c25e808507c6030c00c8a47045619741de84bd010a278428b86611d5d02162cf80848cc31a2433044bd948e090c115801901860efe32e8aab097a22b455b83b50da2280c51783e3035a069c4ca8127023e0efc6e54ab79f22548c6ff48ad915a3d1a557d3cf016d22b67ac8e0b101222b2523ca470ba912f627d84bd1c2647dc7e241fb83f61c6a467c8cf1ead291e1de8a470ce21a2c330c3ff0cc1291e1de80190a72291c554820b2a8d21ce7e68fdb1eaa18b44394a8987fe2a22554d0af13492a269d88059060241ca467c8cf1e91291e01d88eb134b167c2a548fd94b623f44518e14919f08b46f845db9f2237fc7ca85db1cdd21ce7e68e1d10e63cb238dce1d25d62a22338c59f27f919767e68e1d1fb63f544678f54877b101c1de446b89f63f1a1dec65d0b3e19c408d801901860ef438d83a3052a193c2ea822b04860a6483c846b15563f6a2b1c5631ed11c6e1de865d0b3e19c408d80190186291c38d859f134a0c2418081da934b19644d283e510f21a349a78ce8948f1c5c31dcfcd1c3a363c7ed8f55289a3a421dec65d0b560ef432e859f0ce2046c00c80c30c761c6e11582430e2e2a2231dc0c3003219c4523865d0b3e1c6c5548a1314221c5c4fb89c10c76066a555ce171f9e47dc7da4aa986062692550cfb51eb2382c7ad88cf1e8d2a267e68e1d1fb63f547b1885d1541197620390b10b3e19c408d8019018619743e08aa90456090ca318a890122401c92d90630496061454f4a89830a1ece73d8f591c1624546c0465d8ce200642d585df15560c3455d865d0c86279c121907b20f22a242ac8a0b0336274c0ee87b314192aae858871b8b56081650989e5142a27dc355871b04092aa685889b103b61904635870e9543049c2198780953f3ed47ac8e0b1e8e416c6c04a9b84ca02b2523cb81167e2a6c38d8b82877b1f041de817b148d2a6e7e68d8f28b23f5254bcc1319c2295c6714a959f8e3624a2c8fce8ce3030c00c84030ce22a1a1bfc37f066e2972543ca131422283c3948fcd1fb618b47aa46718b3e19c421682450bb119c62a08abb2162100c29680c3150e090c50989f70ce22972543c541157642c429680c30b3e4ff43e08a868033030c2cf823916d2175421690f70a5a14e42a093fd0f822a5c10b8a5f0a2e278454a8a9b100e1804294855911d6074c17283ff00320152403c239100d2a6e7578fcd1533387452b8fd4952b42c455d8a87950e2a5254bc2390b3e17549fe85610e1e100c288906f21b62d921a8c35114b92a561bf8a5c83e30cdc59c81cf15b60a740f8835a9517083c70b4a87a1622aec19b4a5d9eb2382c7ad8a57804e53f2528d52504cd0ef64f789f714260ef45084a4793c2145c5044a4593f628b439b8a2a93c3278479d84e709fe3cba232c46508c220ba521c4f716f528de1428f5484f309e47aa40eb81d60064a12901e946703b4a324a298b3e43dc2ea86e315dd288e147898311ae22e4a4688da93eb0eac38484de92e725cc4fa87310e6e290a4faca010e52280a4f8c139070d127e24f93ba93db0c2415e49e7a16225940ed4279938a09e44ec473b8e761cd4500495f8e5e257a4f0cf3b17da3cda4dacb071f5e329c39c8a448edf26d43b78ac10e722a923b7c73b0edd26d655b8ab50e6e2a8a4d8d0b121f6076a4d7c15302152696635885b045240540f286069347139c27d8f9c84eb268c4d289b504ea276a256c4fd09591ebe5d08b9f0e362d3a360c9fb14561c9451843a9879e0dfc1d486c10f5d1c8e39a872314891ebe1e787ae934b0a0c13c89a4865f2c0c57b832f15fd26ae27a8f5885570f748ae82aa8ed71d843b5875a935302acacc499b9d52099a4cbc9ad0506283a4c1c8b911560a1446b490393fe240c51f4335a34a260c4bd8985132a0cd47a3496198d60c2415742819eb23d1c7b189970c5e43544ff89c9050226d24a4d1a512c10c1610d830500a51c864a487210e6e1c945224721947a1c8452049979eb23d1c7b1862f12e728fc51e872d13fd258e4f889fb066a28ba190c9190d820c845b990a892c325ec4ab8f4692b3283c5458a0a911b2234700434192b22cec59483411661257e39a873b16bd257675494752131256e38c872f16a925665578a9f06762a624abcaa1152a2a6c19a8a9692ab0ebc1b548b7804e439a38bca1314221c5c50a47a9916e1ea24a9d0e91c0920ee7ac8f5b1ec639fc41d8ed2929f283c3928a14929327fc500871d1409251e2e985d50836004a343c2d3037a0abc0eb45738d0e0d8e1b185730ade28da43cc09123f5099e5b982670c051db643c8e20830b06143b68335068e2782445ce05111639d24a1c6631eb10abe42d82af04510eae1d783ab0c05) (q (ReplayFast.packedGroup 6 0x3e438090f72a4a4ff45b985ff25ea24340fa85d50ab2099c8b79211015903e62cf817901f2174a140d25b20a90716705811d1d9d03e60bc8b6901f2016400c81c5006e48c42d6958d05ae0f920e2c179038a0162063c20b083e435c06286070e12031a0e2cb690b3e176412190790e8105e607c8059003205e40fa81c504c700dc918958d04130f8c4f683e4838b016420d817903890726013843710f907160fa859f2a4a17548c382430532016a0bcc41b01f2016400c86710b9e1a2c3848707283a0e2c0bc81c506fe48c41f2830b151107161c581c90f7a2a220bcc41b003219c4384868b01f21c1ca0e838b00b2173c29c859f100e180429488eb03a61ef4af340f98b3e03e42e980f916d2071207cc17903ea101c02c9077018603e49d785d504860a020fac2390ba905e6216840700b241dc061820903ea21cc0bc8a130e5228420fac20903ea19c4345805901f2101c83b80c3255e0b4c1e6835b050108260fa801900b219c438485cf2a2a49dc85782d30a420f820fac05901f210b483b80c30752071602c80c30a82100c55d8a8681f3167c4b08239052e082490e85d480b300642cf80590e021d6c9fe8b730bfe48942ac864315da419483493d0818f0d4c32d40598b3e0164063801921ee174c2ea841b01f200dcac687d500b2031c1ff85d5048608e406181c481f3030c2cf80590ba6175411c8019018e43dc20d824301f21c241ff8879038b12f49d7828081f3175411c859f0ba6105c5b985ff04ce156417080f913e901661ff8019038a031c01b958d00ce48c408b85410a72030c2cf90f727fa0f24147870710e6173ca0e838b00b20f5c0de942504c621d40fa43d7a0ba14641ad846b1d5d0f262cf8065085a0a3a1c2d05d06b62a2a1a9c21b041652dc0b08d03203e11ec05080d8818f101c06341f188f23c92063c59f03e2046c00c80c70186174c2ea8417045608e4121838505020d4c0fb8c6b10b6072c157868706222b542ac86550c9e45dc1e485fd106e00a40c28d811e46382a1e4c15f2be10d4e06185d50472090c140859f02360e149d790b1066f496c98742819fb63ed47ca83bd0da22e2a0f8c5410a72006406380670186167c87b828f27fa158424f842d0b9e1c1c0f8838502be0d4c0e7930f001e4dc41958181066e0a021c2c873141e27dc3988a1286a7031c2cf853900ce00642a0828f085a173c0f890f727fa1c1c24f85610186057c1a982c1255d0d4eacc93710656060419b88cf153e3d1c589827d159507c693b841f0549031e20380c70186167c0e285d50472072c6358a870d0e401a0e2c0190b3e43dc06380c30a7215040e681c521aa073c9fe856126921c1c20d8a87131e220c1a9838503e10d4e754833712e63d8a063c0c3018e175411c83d6818f150429c80190186167c06382450472173c2ed86af051d031e82e9349085a030c5438a8b053a096c1ad401987fe006202dd25b279e075c44c81bd0a95006641480190b3e031c02d85d32a4a43dc20d835310f2090c11c83c92392457461b482987fe0d4c00c805b018e20a42cf8dad006e174c87b841b0faa0d4c4148019010a1dac1a9803700b2167c02d85d30836031c49281c72ca524961a9803700b2517400c859f00b643dc6d681d711fb06f449448298186031c11582450472090c00c8aa106a620a41ff88fd0e063a9a47ec2390b3e43dc121899b030a072c92e48298032167c47e83ff105123f6168870325421d6c32186a49053030c0638239048a08ac12180190b3e016c2e98aa121ee106c1a9899b105221e610d8d030fa920a643c8829030921e63b093af09c23f1c70b877390121dca414c307100b03b49d843d185be0e8c1cf882880b7031c11c824306a607440e680c30456091455083d1100a0ffc02d8a1313ca457419d839d13dd201600c80c706a607341e883ff0793030c1e493f519d10f261ec83c90f17340caa343d18186031c11582450472090c55081d10b56061475483ff04090d4e06382430472091411580190186167c1a98c6b039625841578aa106220f443ad4353818e091411583530f151fcea9290f707b221e23c5c403018626b45078a0b0ade1d321a9c0c7048608e4122822b018614b40e88aa1080626b450989e506a6296c09091491c2d1d368748e16882b100c1ebca0b13ee26b4507856f050e3e521e8cea903090dfea128aa8818f00642ea93490836167c87b85610ce21beca0e80c706fe0e2e10d81c50f1652da1bfc3ff018e167c87b85d50ac2015c92c8d02856f38547098db5056e372a090ca5b1bfd031e06380190baa4d24338842d0a5a167c0618403152a0f44090874d12c2233c9248b1282430f4406180190baa14b42cf8a95080643dc9a486710df65074216841b06fe073c979859f0baa048404e860103da0e2a1bfc0c31d520dfa1e8c0c3018e00642ea852d0b3e2a54201867107a21d344b092f287a3100c06385d50a5a030c1e889f7141e27041428f911f2635e44928f1087a33f0400c41218bfa4c22063c0190b3e43dc2ea93490ce21beca0e85610836031c09083d7100e340c300809d1131048600c85d5269219c40908ea90b3e43dc06386fb283a1584216841b0a5a030c52e8337013a0b04681883c824300642cf90f7018e297c10b85d5269219c421680c3251a17f409083d10ed504863a5812107fe) (ReplayFast.packedGroup 6 0x372a055c0ab279d0486061805b01a61052056cdad16e617fc056855880b7420c2cf80170afa16ac06180590032173406986d90dc2016c0e7812100ce36b487b87d90716100c197412180b6107c2cf80170afa030c069909b03ea082c4d2405b87fe030c2d5805900321b2400b859f0afa14b43708a5d0336048436c81ed00b60d6c37682df080d07b606185ab00b2006400b859f0e8a4ff2090c59f002e15f42d580c300b200642e6852d01a61b8420180c714ba27dc4cb83490241034e84182390b56030c02c8019002e167c069874903da17fc9708529052e07520f6c01701a616ac0618059003207663a4867081a708e42d580c300b2005c2cf80d3240a106c87b81d91b5a098415282150f4646c20ecc0170b3e08e40699205083616ac061805900321b7c0f687010bfe14a4a40840315160764834895883db005c11c80d30b56030c02c80190dc21b240f68217290214a482f8097128a066c7da41ed81a6030c2018a8b12b2167c2d580c300b2006400b86e10db2246411c8751138227bc4fb8a0906623d6c2728f5883b348548ce889906e5034e00b859f0afa08e4a0f80d283373f1c7e78e1702f3125c01384e5024e47c2069c0172622107ca5381cf080616ac0618059003214b411c86e106a1005e8418016818f100c4e0405ba7ea0d6c7de941d013a07b200bc1790b56030c02c8019002e019c02d80c704b6098c2d580c300b2006400b8067018e096c06940c78b56030c02c801902f2005c02d80c7033607262cf952521ee5824104419b8b56030c02c8019002e031c069c17900b64f942cf84031ed225849d740c78b960f8202dc59f04720984069401782f216ac06180590032066c0f981c9018e0764063859f2a4a03348c3805b002e075a063c59f0a7215042e683d127fa096c87b8707002e42fc1b6945103a6031c1f241c9818607cc0cd85ab00b200640bc93e50b3e100c31d8a11117a096c50581c912c226b20e4c5711f8e3e547458e170c5e072212dc59f0a7215042e5828e83e705e42d580c300b200642cf82392a4a43dc0f9821708ee201c82886010a52074a0f9c19b0b56030c02c801902f24f942018a8b12b2167c29c85410b960a3c49e893b219a159c484841f1271066e2d580c300b200640bc81f303360d4c12d81d984160c240ec8243274a0a641d184810c0907662cf81d906da54941ef425b86a6030c2d58059003205e40f9819b1ede4f94066822b048641e455589450d2a15640fdc64f2171066e9f285ab00b2100c50881f5141607ec0cd830910b631ac80a8563141907ee2b88fc71b123a2c48a8e1683eb100c2968a9501f2107c97941f382f216ac06180590032167c11c81f3042e11dc0fa81db2a4a41420fac217047205e42d580c300b2006429683d1268e41440e985290c0a07d440341f3847205e42d580c300b200642cf8403151607cc0fd9525052e584a0f9c1790b56030c02c801907a24d1c0f9841f052e18120f9c5ab0186016400c817927ca0ea20bcd08303e6096c2d580c300b200641bf817900ce0e147b48521006e56342cf90f72b8114864a286950a5207541218788890343640f4c6430c9e1b9a0bcc3ff04b607a42d580c300b20064240817880b7090c2cf878900b512062cf90c3215a0b4415e809704cd0dfe0f4825b0b56030c02c837f003105e60bc89f6870b42c486190ad0cd60af40ed86e70ba222721bfc40313ee105485681799422283c4ac817883d3096c061823903d2045c10b948103b614a48588945151507a60f9859f21ee08e42d580c300b20dfc1309277054a07a484a82150af10dfe201823904b616ac061805900322a2c0fd90ad15aa4364321864f0a421b9a0fdc1db21624eba0f9d083070a030c2d580590032096c0f9851106fe42b40fd89e1090107ee85681fb0b5b436c52241d98b3e0764294854a86ff42b42018c6b268e25641bf41f38b56030c02c8019070a42b412d859f04e608e410b84030b5a5454130851713c22c843018b75161e2ddc5b88b3d0f8207cc1988b368b5b0e1410b840304b616ac0618059003242b4545851121b62dd45bb856d16e10e1612d85ab0186016400c859f070a43dc2838b7325c217fc54d85588a0f4d1c1d7846b875a45aa1c2c59f04b60ef41c293110b56030c02c8019082a0334115865d079215cc7e38f951d163c9c70b80270a0d0f2685890c324b60c4c02943bd885a30aa1c2c25b0b56030c02c859f070a0ef487b960908064ebc7b443bd870a4c4412d80c3082a033411582430cba2a841e4846b077a0ed45ab8b590ae22b421e4cfc71f9e385c4049270819b167c2eb9215233a106c06688990a950e162d580c300b251fc00c425b8b56030c02c80190b3e14e42a085cb06a60a3c1e4806704b642b420f860103ca152c10b8403127a2a2c513893a84b7167c2d580c300b200642e585390a820d4c14780170b9a074c8588a230b56030c02c80190b9a167c2e585390a820d4c147806707920a7412d83ff070912065228872865f233c1978aa087af28541eb8ca686a7030c2d580590032167c2b0859f06a50e2e1c5941c88d7198455b4407a7ea0d6c169880487c3167c437848127f90f5e5b0872716810dfe3908fda86a74d1c9fe41f599c2338c63c8c13004e53b20bcc7371fb503e65078a110ace283202cc0cf19bd00662cf801900b2)))) (q (q (ReplayFast.packedGroup 6 0x100405640d39f9a3874b008fd4819b005ca01822b01865054066892b0299033600b905f0afe500c061941504560534056d0db0a222de2020c0410e4628f438f8a40808328c4516871d1455006600b859f019a0104a9280c3003216ac02c853d14a21c04069946307be0c24180830b1562496c05640d38e02167c87b95250a5614f414a82430dfe27b4514841704be0f940ed9357103a11ec050815b09b206bc06c40cd81a6010400c8017282a14f40ec80c301990b9608c865685b710843a742b78abe0d6a157c06b05e904161838104853341744f342978e62256a14ac53d0a7d09f601b91da84cf313c00b404d85b60132131c8352c11097e180887e84b716ac4c6424b80c23452106c06114fd0136172804c82d701a40b5420989ea30ca0ecc59f121a1b7409ac29514a1034e00c80170186505437f80cc815b476c20040198082005c29e85ab0186016411c93ad13c6086499992dd06da097c98a83952b7e02b482886e7003241b40ad86b509be136c47381ad241102b600b853d04324c549d685ab018601643a985950c72100200cc01700824eb44f1836d04be00648284041802e02b429e8041121a030ca0a80cd919e43a46f840418186005ca0a80ad0a7a010410f93150a5616ac02c80cd0b1e154406988cf026a05340ec902d0e4224d435a8709217224a40eb41d98186005ca0a80ad019a034c4678973029b43a470e4135a1b614445228fcd0ee63872069c0170a7a053402040cd815a005c29e8041043e167c90c925b03ae06f42a5857f204902b60208239283d010600b8041080214f42ca821d01a602b406194150b3e233c0ec820904290106020859f002e04d43808b732a7e43dc06980ad018614ac2d580590d3a1a6413381d921ba033436c87511326196a066c0170e02417c2c0853d282a2b1c97a956b253a033209ac0d30082005c0619415015a04d4106825b0e0e092c4b990b9119e3aa448e821484b7417c2c08720826b034c00b80ad0a7a04d4687824b802e505406181b7012e08ac7549219030a08568748e0a826b034c00b9415015a030c09a8721041b387497590e8826b010400b859f015a14f413382d1026a523a105c6af1ea904d616882e1082e27d418d86a28083034c00b941501861ecc09a8041041308240e5891c8413005c10680c301a6505405688cf0b3e152c2c189c0838f178c7c84135838e04d406986d90b3e2462020c041002e07d629e8d0e826b071c0618017282a034c3d98041026a1c843e086b521720d3c39d85111489071e0618017282a034c3d980410a7a500c4b981350eb63aa40c281cb1a1d033609f83348083005c2cf80ad008208342c0854a8083010433580c3002e505406986890a5616ac02c80970f66071c36c87510cb603340fa8209123a02741058399241e043c05a92168417370c0b9813f067108263ec82e1074e120c1a241f58802246c7e240cd802e030c0209415015a034c04b81c70db21d443d9853d080216442a8859f123224742cf92e104ce43749f680af0199071e86d8135015714443604041802e14f420085910aa2030ca0a80ad01a606dc2d580590b3e1ecc0fa869d03b206140e380410a260e1c4b140418b3e174c20d868904121d2c13382e101560104b2942098eba1c0c83682eb110606e20fad21921b604d428881850f821b020f9c27d13a107b64a789f68157167c17082df075601040d880ab128d07664cd895d05c20c820dbc017282a030ca01809720be15fc46789c081a7005c05680c30a5614f42d580590b3e090c37f890d0dc61b7499990f714521004069819b1562087410682c303da14640db837d03b220741d5916083b311ec0ec80b114a906de87b8367036e3e3c43d916c83db418498b81b683b3028493741b78656522c82c419ba4321f4c10e81da81a7005c29e890d282a030c06981350a2216b209acfcd1c3a3a4448a8d8e81a7005c37f853d121a04842c080d28243167c2da40d3826a005a066c1b129ea06da056d313002d006600b8219047214f449193ad0fb2030c2af9415242a4ccca37801900b7071409381ec8033083c15b40178186005c2d580590032016c9f2875507fe02b44ac8a0909ea3f1a056c0c3002e16ac02c801903b2016e0cd85ab0186016406680170b3e43dc00c86e100b602b46d68067077a034c467812107fe1d3443c8b108337030c2cf801701a616ac02c80190dbe066c38082672542195423683ff140d066e06185ab00b2006400b86e10b3e016c1de80d3119e04843648aa103360ffc4ac4121815a16ac06180590032005c36f9068819b02b42cf80d318d616ac0618059002e0abc18180190dc2016c1de88cf0db2246420180cd2a7e092c3e48a9e819b02b42cf80d30b56030c02c801700321b8402d83bd119e03343648aa10336100c4ac40cd98d6216c3a28311200e40540f28604815b016c05680cd002e167c2d580c300b2006437083bd01a6233c36c86df0e9a2514294855303a903360f985ab0186016400c80d3002e016c09080cd0ba202b42cf83bd0dc221b447b91a5027e1fec4bd8f9483e716ac06180590032034c00b805b02420334115859f077a02b437086c91542066c1ff93ae815b016c2d580c300b2006400b859f0d121d14056805b0b56030c02c8019002e1d1406986df244a1a940eb82d305a214a447641ed823e) (ReplayFast.packedGroup 6 0x3bf20e4c6dd0a5a08e41e7941f126607cc309941710060d746bb8139058641840e493c5053a074c1d291ea83e738ec52b8ffa83e314449f28040839f00640e7801727ca076686880cc83af0a749b08944839f006400b90d10472071c0db41c98586418405b80bf19060cac23182e32839071e856952d218506de86d8511194d05f6560873f154903e63cc8f4880330064a018017275a091411586ff018605b413580f902fa3ddc30c85e713b505f631780d98da228fa063cf551ef2031c06c89db049e39b20b6cf5900163d5a07ccf47111a002c6ff91f71f25036630d80c79c763a8c48a8da880db2fac036926703e501b64ff827b13b500668418017018e549c00c806d01b2144402080f882b741cc82a40d9802e0c348588abb07be15041ce85d504560efc06c800b111a1db40a686150c563fca0a6c9f3147e0cec4f4406d802e031ca938019047217542a08abb00d903ae10b80e181d6470a036c01704721754a1d852d019a3d8c0708fcd1fe63fb474a8e270a8e009c0938a3922aa01b2070c00b153103362888040818f420c00c80cd01c2031a07ccf550e36002c7f98fed207a3a52070c239045603e407041218c5e217430b8fa881c342c400b85ab01c24a7c25e8403040903e685882390456173c2e385410d420b4405080e1830a03667ac800b1541033614c80c792e6030e7b7800b1ef10286490909900d2109a02cc9332aaa009452d93831c75006600c813b048617542968a970016329200cc2432c22006402c83c301d60284a5b80ad81320aa2050c059079a090cb08801907861e2a02cc2430baa01640e789f0812f04e4076962a80b3090cb088a330033175400b943b0a82100c0638a13141e00644fb8abb2a4e2a1c07c817d00163faa00cc731146d005e2d5859f002e030c29e94150a56016400c8067090a02140668097121a233c05080ad0fb21b7c46485d12266103a056c0c3002e14f429585ab00b20064042809701421214486870120be167c89080cd21ee500c48b80ad04fe1d5c56c921124b62ac41558400815b1c049b482a7259a0baa050c70100ce167c286815f22de261c3064097810a005c00c85ab018601642cf848500ce14aca0a8097119e02840f883e3120a146405680e1027e469406c8aa30a063f32070c1690f5103662cf813f234a2a143b785d10cd60a3a056c097002e16ac06180590032121405083e30b3e021406690f726d2505496682eb103a02b401b93a3060a426409f8948815b07c420080e08143028400c80850b3e005c06685ab0186016487b80ad01a6026440e40ad802e006404292310a7a10045589219066d028600c80852462005c0618485282a025c467859f019a14f4a01819b08022ac458a8b13043a0f7c58187370299025e2cf80170032021406685ab0186016487b93690a5614f414a82431452025c0508417015903361329058815b05b423d8368814314f4175881d0579025e00b8295082e14f429585ab01860164121801914521bfc042859f21ee4da4918815f0802066c558858d043a025c38485fd0af1025e97084df04ca11ec8a84085802e00642d580c300b2167c87b84850a5614f40429525012e243405686df0db21d543a9865b01420f748ae83090602076c2e8846510dd02b600b8019090a14f404b890d0b3e0214a92940301420f7490891c9061a496c28980cd122d02862cf80970b56030c02c80190fe6021204bc0170b3e006404295250b56030c02c84850a7a072404b83df06120c340fa40978b56030c02c80170a7a021400c84850b3e549487b89ed255e0f92042c017003214f404280a1121a02b401b821f01b2025c06640d9802e00642d580c300b2167c87b80ad043e028413185131b5a417c970875f0d3a15fc9d880e922a102b62d580c300b2021405086df002e167c00c90f70a561b6432d853d121a36b42429415015a025c09085d110de11a406c41218cfa233c364812103e227144df89ab0766071a090c09726d214ac090821d103a434c01e8095080240442c64121812e4674066c4b120c502b605085ab0186016404286df002e167c00c90f70a561b6432d853d121a24646d68485282a417c97080ad0ba221bc23480cd01b307d4069c067103a00f43c940cd919e019c34e821522a200f4009891c815b005c0618019090a505429e80a1121a233c2cf80850db2246438a85df015a272c4df89cf137a27244e382f90bd20e3c35995f6815b005c00c80a1090a14f448681b68143021400b80190b56030c02c859f21ee12149b48067282a14f4050821f04c627840f885170a0e4b8413286d7119e241458285d10f121adc0eb91e31251028605080850032030c28384010a220f5c7b740a1810a006400b81210186019c24294150cd615fc05088cf012e1b9c35b80d30ba22c4c58b87251605028600b80850a7a090c0cd4085802e00642cf85ab0186016487b9369280602b46d680a1010a1dac34e88ad05d5028600b80ad01421d842008ab1043a0332050c0170032167c0568dad280608ac37f852b0b56030c02c806721ee4da4a0a869d0d32100410a82eb007a03343ae95eb0df6196c05080130f91033600c85ab018601642cf90f7255e144a056c019002e1bfc06685ab0186016424280ad006e02144f081f10a2e24143cb870f20de2d12056c017280608ac061941501a6)) (q (ReplayFast.packedGroup 6 0x1bbc0c38cf90eb905460a88f7682ab1dfc42990c50eee017c5a386c90eba1bbc49b8e871e7e39120a8c7770f061dfc86291a11d26362c7e44085839248e4042409f8936125c76d40858392021404f81db04be38047048cad1c0613ac60580ed04c636c48928b011bfe084c276815102aa018c6e34263892e13ac131883f1b8d098eb258141199637fa12fc09f0392021412f8cad03b6098c27a8e2d0c3621f40008451115236e2131c09f0392097c0ed8085195a03b413e84eb08921ffc3f382631b7e43e470d425f813e37ca0edc09f039202140ed8f551c0238147048e0309d655144008cef05e23f0425d91cc83b7579404f81db03920214656825f1c5a36e40adc61b02b5097e0e4809f03b60214656825f04c7186c275887d000211446d7415b82b621f212fcdbf1886098c0a58dd483b7027c0e48e272bca387c6db82f11f8237340ed8f5882ab125c61193990fd220941fa85e50985027e12f81c9004e021404f888682a303b4b258c8302aa05445d9426381da592c0958fd30136320c0a09233244a117ca5d861b0c5a310c74e425f84c6097c13c8cf319ea03b48928d19227109e6131825f006e019c07691252b8e44e40a08d19252a3382131d5e504bf398c7b8802703b23d92129c4e500b65482128d1ed288909369738070842b3e7c106c00b1f2d07d6012924e839307d40e4820580163d220fdc00b1bfd07d60e48f4a805f438c4298783005d07b60138eac839f4a74a75828c8393012c0e480c3039e10cc0f681fb03ea2a0c40087dd257e310c0a48d6283f707b406181cf0866012c0e481fb1cb6221c0028027114647146de8113024a39244968f5e83f707b406181cf0392590478541ed8186073c0e481ed150620043ee92bf1ae507d6a608d4683db030c0e7804b039207b4005942f1ebe3a340ed81f385e23b7a0f6c0c3039e10cc0e481ec83e30bc46e941ed8016533c70c41db90c6047c40b91cc83b347bc87c41cf9eea07260e781c88203040437c41c99eca030c02581c91cc60cf478241c98186125c0e4942f1eb21b54271819b280e46a440b41d78062018421c90f906aa488c2f041c983ae030c0e481be83af4ed46f941d58202362a0e7c0c30c4e56720e4c433004e1bda0e3c00b1ed506fe0058df083534a1caff418f831e06a20dbc1492aed066e24b84e30daa12ba0bcc4372bd905760a1959482b7000412640c381863dc2090c2312282514a017c2310c1e166412784430f761ec481d89371b162c3414585f503be1534017839b0599043658681018f1a0832075c0ed0551033e14b8b2b16a5031eb19870b0d7e109a00cc0191ee20064061c00b1ecd016620591f08033040406380c31eb20ed402c80cf0c321bc400c8715002e0434a3081bf0a2203aa086c6190de23d642739455112e33bc80692391285030e02c80c7021901660678101018e006402c8f59045a47da02cc6190de21c5400b812102a6139c061853b0e161afc02c412189ce2dec75b410d827637ca080c019018e033c7a58117092e35b415a8f64818f033c00c8715002e185c063952721a204042ee840117122e2c3968b40818f031c06741018e2251ec0ae8cd6819f03dc06784f10c5e1c5431440cf802e3ddc00c80cf002e04047a3810d21063822086c6d102f1040603f810124721f440128e110da240ba080c117086613c46ba844910021de41299166819f005c7a98715002e08f41e7868128f60a9438a8721099e07b200cc0cf0e2a328c00c40f7802e3dda075cba12a4e2d3a067c7150b56033c00c40cd8c5e43d2063c6172a0d030e2888ba0803348e400c80c28157002c7b740418cd6066c4d8401980320104055801703b102ae05580c7043e1f4c90c8280818f42b41e440ab8a7a173486a90c32162056a024c5a10ab90106024801901ee14f40208243002e09ac063801721a203342af86c90cd61b9c35d86b9293e03aca42801704d643442d58101134602aa080c66b0c5e01b451a8a4113b6072c1dd89e9147219a40f085f0808303dc024801704d6006429e801721a2144486d819b1456010413c40f78092006407b822b048642942e885cd002e4344080810d27ca0d8483d80410ae606b40d394a11116102441d899102421db2086d1810e4103de02480170032434408081f101ed040613580c681ef0a643904059825e0432024c019009208e410c853d2666005c2e1855f01ee0a7402c8101240e527c7bc820f1b8238bc69b88dd1bad0406798804881ef08641e281d5037a09c414f40eb9eb2198c6f980272a6e47c42738f7080b3012411c853d002e0064868819b036d012602481cf0472006407b8059020203ac7bc4101842e0942075c0f727ca08e400b90d11266040407581f7274a07d44ed88d5148210d4a0b85ef0ffe1f0c24b8f8081d70f9c4a240598472005c85f864901d601647bc40eb878a0f5407540598a5a0164499861303e503de7b18239002e507c0e38f791266040402c933301ee07240fb81f5282e20043bc8d77293e0d2c8b38dfc8393076c0fd81d681ef42743ec83a7236901667bc8f630a5a42fc35d86b9293e0d2c02c94e3004a35da024c1cf04720f3ca0f8019002e3de449981c9020203dc0fb81f5282e200c6bb835d0092036c2dc41f59c763a8c6d48027286d04063098e3b1ff63a8c6d481f3004e10cc46e856f0202) (q (ReplayFast.packedGroup 6 0x356c35688c6857b058415c82bd0c4e0164afa42bd857205843138291086e112c40087dd19de016498b8325121d0ae602c8304852f0a4421b8059052d0a46148844502c209cc15c8059857a0164148844504e6012c03c43059ae60a4600582911ad50bd600b8f6c852301640058445002e3db40128435052109ee13d847c852f002ca678d2a84130a744598d5c82c3016414b415b9a0e34a20aac20f1a61028e46588cc80b305540b0805902b60a6c222804b0016009410482f5014639ba17ac44500960094a608437112a38fa104c44500962dfa0adc05902c205540ad8445095a10b4a6e8f47289600942228017060a112440087dd07e214b414e8eb119de111400b8305085a126c45784b30b2e480a0adc15502c201640ad95531cba3ac4a9a8efe82b753747a38025297a0a74104415582aa016417a829a82ab016417a802502aa5304222840b086e126427a9321280e188c36486d51eaa056c5634155888a012c012815485eb48e40b0415582aa221a0b0c44500b20584012831b05ea012ca728db085eb01640128445002e0bd218dc0252c7a15520b0c16100b20a6c02c802502c2111400b8887060b10d42198fa682c311140b0801700b2009417a844502c2005c02c8025110e10d498b8865023a3b3217ad2a51c11058602c8025088a012c0b042cd84ba4d4a02cc059004a082408991dc857b0094a7240a3886e0094994814125c643b202cc44503460af400b81bf0422016405142cb822604648af8dca857b002c5978f6c856b127487042b38dfa1d72155c3a501410a76092811f1d490a6e22281c882ab10dc0aa4297801635aa145c7790f22471c99142798d8609e2050d1770d860282142c0b91a9e54e443d4253a0da5012051c47905960984011932502461dec3be835d0f3e038c051929b03250166333900f02a644ac01e802925de4d54130828500b24d142d9898e80b3002c011828b0c3e094c7ea80591db5094e005802300d610cc8f0825303ee5922145c00b1f9e3b747ed84330ac90a16005900f02a64bbc22280171fa23b7cacf8d8680b3047427d86cd00b22292140c1f72c5509f625188d284f70c7483642798d8a109a12fc2c3124d073e0e79240845b04c49cf418f806e24040c78052841b183c8d0824f109a1edc68041b5824a13a40da4205873a0e84a5241db806e019c21692b1225a422c134917b224a07ac05241c589464cf20dac14909de1be20d9c78d2c3905e6a5b805282c3002c4724155886a39e2045c49d0296022a0a7c22d1f61029e05393ce80df08c4017806e81ef0f0c1c083a714b103661278dfa8157219c5848df8810348cc91e80b8805f1dfc0178776803300647a4800b00323d2a03cc00b1cc10066040801700f2006405592310c5e002c13589db1cc2093c7b640ab810201e400c82790102420c6f9808100f2006498b80ed01ee3d9401380310402362c11687850f0e3d643bc87eb0cde30348cd8ee6812f419c90c896520ba4f2a042c4371b6902060428f51015601e404280810e2a50bc37480790c4650bcb0f8f46810b021405580790c5e0204a1787150dd203647af4085810201e4055942f0e2a1ba404240818156020404b820c819b11d45cd4097815602040fd8981015601e4066821f012e43c2066c079019a140401386231cea14bca7140cd80f2033410f814f012f08ac04b90a0819b05e47a74081810202ac6fc80cd00f1020605581bf015601e431782310101053e013961681573d2c7ba814f285e02aa0a7cf751be601e436680790c4a08c401393bf221e58543be40ab80f23d64367862500f21c548a3407980f202ac0a740858c4e135451f4079810a055403c415b87a63d1a03cc14f040a053c0058079002e02149188161056636d40ad8e1a82c3053c0428079002e48c498b94e700163a3c72193db2736200203cc079040a053a03cc14f010a01e40b0800b1fbe4c5c918800b1c3a3b8c748811d086e14c20b0c0ed0a1a04e41e981b502824c5c91881610016386476f8e8d023a10dc27a81b3156a0a14551416181da143409c83d3036a050498b9231001637c4313800b046207140b08e42838b002c21b8eb50367047495b80051181058608e84f5156901e60a7800b010a01e470c8f5f2462513c3bc8801001653447464079829e002c04281611c164c5c313800b1b9601e427a9363016505860a78085262e0584313800b038a01e42984161845e189c093910b081a1e020a7cf79010a053c0aac50d211a03b409b8bd3082e44740dd81b328b60f640b091c2829f3d2c0a78df282a3238c3ed414f82aa053c04281db023a05420edcfc103b505567bc808504be14340aa425f810a053c9188f5901ee08b473180710eee1e0c6c58f64829f053c7a542138daa126c209414f829e37ca0edd317128505561e9826282a34c5c776414f9ef23dd40a78085246205440ed8155023a1eb20edc3d30a1a055408e93171dd6076c76c41558a1a48c40aa95d304250556118807107a605547bb4213825e09ac7bb85e7152505469188f59024e08c40a88070829f02147ba91ad0462097c1e98ac70d9209e41098ed909360474038814f0ef909e69188e6284c703b4a194213846246b446c821284bf3d948d68943046248c473182138e02143421e824d00e205043bb829b2225076e12785990c1e00c46c585f70f0a) (ReplayFast.packedGroup 6 0x13c0568211070a0f7c24b92bf0b324bec3ed40ad88920f22043c07f009e018400c8087070a0f7c24b84e30b324bec62f87db0d9a1b5422783bb02da194c18b408784220062027c04f210602b2027c0ad22ae013c2218351049e2d2c1cc8599262e0d4c24d88af02421e143ed808700020fba1a8c395015a110c0308599072e4afc3ed87c309364c5c09b91dd06a10e5e027832f1da202b20b0d1a10daa1bca056c04f015a0e5c0b094c323810e5e03f80ad009e13ac23c802722521f943ba8d67005621948748045222e044c093822b01b607dc1cb428181b60a02275c04f09d62d2c1504499804e093c13984430932117a275c0ad004e44a43f2913109d6303498b835089d701fc05691290fb61f9c10794450695013e03f804f22ae0dbe7688018831f0dbc0c741cf8266073a0edd29903b5072600b81c88117110404544e988724b52225d067089502ae13980aa89cf10845c94435886a16ba14ac43505290136169804c89cb10d45b444d7886a4d2225ec435240912065c28016886f31dc00b4431886a21ba20ac43510d90f0ea64801686ab411c00b4263a046005a125c43906a9084e2cc8dfa8243110c125404f815a0484139824f0032142c02782730032080498b815129d2500476f415182a244a2100c0270f7608c4297820119ca339c0374121815a084c075855f0241084e05684b308f2009c98b83ef28021f6c76184371d9102b621880ad0901055e5a583c8815b09cc00c80ad01d70ff4a1f40ad936609cc00c850b0bbe02b40ab84a326fa105426d80d128b61bf49b840ad84e6006428580ad29d237e2056c0ed088601842cc84bd183a084c0758263078602b40078178897b093c3f78df0886312f4218447d89363712231c6c92c21055692387c30a5e1f6c95f81548863110c0308b6b0862118c6ff8d27257e1f6c3c187e7262e4e4c6e3849b08fa1f0a231c21909ae142ca748fc31d56118c6f88d251bf222446e24463882e055c9be8463130d135e10c8401066e0f2495f87db0fce4e4c2a29317077e22441ef853d0b2110c626b94e90861135e19b83170792517ca2244bd897a087cb0d8058897b12cca748df11bee51143f487651bf112ce61d80188963428489144ad8d6e1b9224cc889081308c41ca42139c1e37442048212838f143c0e3441582ae128c20a431f894e0c7a242c7e52262107477f44838aea43a2240cb4b1a4911567d194451f25013e1fe8455009e274a23ec5ed010d05860b0886488f709ac4ec4479a9d208420b8c04f02e111a63af8ba50ec111963c287e91559118e0689264882b4df420a84da88bf0cbc19283e700de0e62228cfa31f2a5524764444d80320a82225d0b1297202fa224c083073111160418394886f1f9ca2244358852005a219c21920660ff4a7c92bd08b600ec284884b2c861a6ca6b429b9a5e34c42ef85eb05320a6c69b44319a4a37c46fb90291bf1107e47d8df0883705240a18dce882b4a7c477440da1f237d20fdc1fb09b1102eb018d8a8017002ca9b44078016179a201c00b0fad0ffe0058c5887e3002c62b43e780162f7a1f0c00b1c490f7e0058e2287b3002c79a43d7801631ea1e8c00b18f90f260058d2c877f002c6e643bb8016389a1dac00b1a090ea600586348743002c3194399801636521cac00b1ee90e3e0058fe28717002c7f8438780163cca1c2c00b1c3d0dfe0058d9086fb002c7ce437380163b9a1b4c00b1e6d0d860058ca486bb002c75b435b80163ba21a9c00b1aa10d460058ec4869f002c6c9434b80163d921a4c00b1ee50d160058e628677002c7bb43398016361219bc00b1c250cd60058ce08663002c7e6432f801635ea192c00b17c10c860058e00862f002c71042f58c223fba15cc00b1e090a860058d6c8537184491441fba9aa135a0dfc1fb1be901666f9800b801606fc02c42978a7a24320dfc1bf086a533a02cc44505ea01620dfc059210606fa0f6c141062d071e1ed930b23560a82090c20f0031016602c81c680f304cc1f4405980b2189c14b812100f1016603c8059088a26040f6800b0a4a39ba14bc07908f201642228083003107b603c843703da01e414b8059088a00640058f11086e472c0058e4a852f01e4042c07f042101e603c8085053501e614b8059022e01e214bc1bf010a0ae414b847909e6052402c8237022e1114289899f21fe05ca15cc085037e0a5c23c800b10c254d476d42979da206fa0fdc6f11bf9061e2278e2882e30884151408582e2111402582b903f6021427e800b0c4e431c4008cef030e45cc14b95b11cf50a5e27e8627218e2004677818722e6113462181412b620a5a042c171088a012c02c8019010907ee15c8171088a012c0fd800b1cde310c9bb889283f705c40fd42b982e2111415c8058852f002c9948ece82e305c414b431ba2fa113a182c52f174d05c602c8ed110a2105c8ee823700ca43fc10b82731342045c0b8827713520a9414f839f11fe4614052883d016223f214bc29700b2045c042c4f50016016423c80851b6a4bfca9a88011b9633bc251825f1b06382a15ec44f1c2d097e099825e852f002c02c8117010a36d49c78c431002050467787dd2c960c9414b408588620212070c21704e62684a0f955101c10ae600c8478852f22bc6e54291a3e63dfa0b0c11d121501661488161086e0ae415e829700b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c06b89d680e305248e69293011101be08689d90a122412017c071005e027c1278079008a177c03f84f9040201bc090835b085651247af826b076606d40868ef0824304844978f5e824304c48a9824f0bbe01fc0da8125071e128c135822d151d01c6017809f09f2080475e807100de00bc022807f013604847af82c304be04cca95924d051a4dbc25184a515024b9465b8aed0cb603a433a82eb063a52846318380824313e4017809f049e01e402285df00fe0cb41d981b52bb638ac135810d93b22744080c50907c501c6017928107bd01be01781f11ae500be017809f0b32110c27c80ad041a01bc8a98131027a3aca037c20d2b6205b2017c09f0b32110c27c80ad005e37143078599049e110c013823100e217cc622806e805f027c080802f021a097c24a84a3024207543bb93871c290436101809e8203125c080402f842a166404f81f1088613e4056802f1a422f245e68270805f07c404f802f09f201e403f824f0bbe026c099924d039e2b5c0a0826b021a25fc4ec89d5095614249e189de839f07c4017813300f201fc022824f0bbe073c135849512fe04040918d2e842b01e40f88215008a166404f824f0886177c03f84f9041a02b40b68251077e0fc41ff8271804e01ba128c47b0a2608d6251825e842b0f24013845e813f01e410c809f02a308548a990c902623b2a04fc21902a2027c03c901922a608ac09e8f4709f2360c40f90c51f7e4b5c7aa41bd813604c41169071124e56041758d03037a594a04fc09f022601e411a842b024a511c7a342358b3201e4221806100fe0df40a484970ffa1e342038088813f018422180790b3208d40f882512032454c115813104e211442978cd5013e491a138c07907fa4af481280db0052494c7a64251a61a35f211ad30d06f9086603c92811bd901c6427885510a61de43db936d25d201c2101c24f00f2177c03f826b049202ac4dd402f841a34a45ea8bd9005d08060a1959125262c32017c231005e514a0f9c609147107c6022818b1696071e03c8efe82a301e407c408581c613e481a407980f24a04042807f041e01e2042c07902a2011404282390abe008c02185df080a41ac781953b206e1fa447a867a82a3177c03f8045010a08e413981a31ab6085c0e34085810a01e603c818b02a106fe25284a7283a4cca0a8c151281e061a03cc1bf281e349403f82730346177c10b80790472071e152829f073e540c13882e709ba509203cc1bf042e071ca078273034601142ef807908660ff4a7c92bd29a6116cb108ca1007600e4078851524ba42141518a7d074a0444043cdf1067a43246e74079837e085c0e3940f219207c404380791bdd07c60df940f038e37e409284f90daa536c5d340879ba637440438dca838f06fca078150837f01640c381bf038e554c8648352838f061c0df84f908860e642cc80ad10c20d4a0dfc4f9046e4a648ee8113219204c4944835b04ee05b436a852d174d061e02282b882b7373c2848dd682ab4ab47b14151808a3762056c5bd2b21021e23e92c2809f22bc3c29300808b021c0c380ad004e013c01592bf169621943f281270eea3d1c88b804503ee036ca32404f830e009c02781d91ad6061c013804f03b2138c1788b7b1d69013e027818702aa05447b3415582aa02b60c38087088608e4056802b257e1f6c3f287830eea40149689116815b021c03f81870472013c2ef815b015a03acb038299004e06fc24b84e3280e118c24b802708224de20dfcd9705ea36720adc0870bbe056c1504187810e061c0df9083169637b20dfc087210634940439083009e0bc46fa8df12a9237120c3c087009e177c0c38043038e10a4a07823901d6581c14c85eb1bee37f40df8bb0838f021c5df8058830f021c027807f0bbe061c214940f047203ac05696070535061e04385df25320f240adc5c3096503ae2148ac4815b08e410b941f053e0f14913803b04e1021e0569157010d02b605680eb02b62d2c6b9415b815a3d4404280ad1bf103ae056804f02b603ac013818709c607645bd81f2830f3e940a88fd081d702b402780ea82b702b403f804f042203ae7158e192a9207c2056c04f00c2166405680eb030e009c0ad928503b21ddc3ed9409257e35e20adc0271e9a2d2c0ad4187815a03ac2cc8087009e110c0308187092e138c94287c526321f6c42986c90d9a1b5495f8d371a52349c28783d32c1a24da0c3cd2f1696380a0adcbe717c601ba0aac04f1e9903ae056859900c203ac10c8eab02aa138c9428c5f0fb61b5495f815a82ab020c0278df481d701fc04180ad0b32021c027844300c2055424b8e29030e14bc30487e3218a3edc2dd8e2f0daa071c7ad40ad810e013c05680eb0b32110c0308203092e4a143fa87db0fd6113c87c8e1704023e52101c235040201fc2ef820308aa1fa43ee95fc815b1664043804f088601842ef8083015a08d424b92850fea1f6c3f590f9057908d670a8e2904a2061a0e3c23504e6068c09c81c6862f0ff495e40ad842e583c1fe94f92066450c01d96431095021e18b8087015a0e645a58214815b013c1a880610b324a143ed92bf0541021e0438317009e04b48ee94310016044c0b680ad071e0e64271836f804a4de21a8c37d16960dfa18bc36f010d02b622180610b321b542094087810e09cc00c849902ad021e07c808700fe) (ReplayFast.packedGroup 6 0x50c474842727fe568c37d870309521bd42308d4f017a02bc681883d0ba5052600b84290b3e10dc1bd85d2821b167c038824309ad037694081bc810f007c01d801f002e10a42cf86e10ba614b404340d9802e10a42cf85d30b0a098a00ec1e92b4613442668869219e00741a140d7a1ca005a06ac8a1084d02be2cf93ff2b461d1c1e14087809e54040434071a7fa15849a3404f815e013c0178071067502be940804f011101b62968436809f007c00b8071003e1054940841e807714541e1401f8076007c057806d01ae0364027802f22a6044c27c80d51df206d47ee40d589f206cc06a404f805e3b5c7af814303aa13e42158065005e3ee421e803105ca0cf402783191eb605542cb8a31133e134c21340d981ae01c405740d780da007c01d802f01ae036406e810d1df213e40a1828b0f3a0572086c03b005e007c03680d701b2037436a87b481bb07c476b40d9805e38dc6ea8e1109f206ca06bc06d003e00ec06b802f250238dc70884f90daa08bc09284b7024a0ecc40f88210f9e1e841ab81ed285901b6057895100d903560178ebe80db13e4017803b003e01b4057808501aa21940178e371baa386c0a1833d133e075471685091c75035600f806d005e021401d814101122dec77c8ee104620932042c11902463752036c0af0266454c14681330136007c01d827300fe03549f1953904de021456b8165210e42ac036408580fe007c01d827301aa4f8ca9c826f026600bca75808505220362042c02f133225fc0a4817f1c5a02146cd40d5803e08d406a40d7803e0356940802f01ae38b2057c02f0676007e01d827300fe055c08681b7015e086413983e30a121c0400f84a3040a475c8ae83dd05a60c04186875911ce037435340af8076055c0868201036e03540c3842b04fa019448f86e9085622ec0718043211625b405793e3064e06147af81511ec5035606a901a840306dc0868157007609cc03f820d085609f4100821987c609fc88387010a12453a100c20d040206dc0868157097200ec10c88bb0dd2280c27c89fb13fe089c3128256844f027c6d342198856019428483ea840306dc0868157085600ec139901b11760f8c1008157036e043401d82730856406c1f188bb0dd209f480c842b20362f6c032891f097227fc1948097140225cc0aa8f87030a15b40e889fc841b083420c8417036e04340ab803b04e6061c1f1827f0e0214248eb91212a4a17fc06890eb15b2457405d4187807604340ab81b7030e083210ad5a71a060b04a828314830f061c06ac4170e0214248eb898719f603548d9420d836e04340ab803b04e6083480d83e2841b06dc08681570076406c0c3c8bb030d080e13980ab22c5061e1398186840313e44fd41f5827e46944c241b7836e3dac19e8f7c836f04340ab803b03ea454c09881b721923ae20dbc1b7067a3d5a0fac10d00764a046fa81b71bdd0436086895102ad07c627c8b7a821b4a04086928103e243246e241f1846a107a0eac1190d06206411f41bd9b9e0cf46e541b58286126c0ae843d0f35062e118805882af055c0c590c906b906ce059881902b9062e01d807f031606cc09892e52652059425182730262422c20c929d00d23a840de41b3831600ec03f827300d210bc48f81b3026605b405582490766164c4df820514ee0f74a5282d3044e437413a41b3885e128c12f87f8831700ec13981c8830f092405589be82a318944ff40d7867a386a037c41b00de038c01281f523a610f470a407988ea01e2037cd2f1a56348424e882c80774a0401d8ded00de054486484f901f2454c5ed8113027a04c47a38ec90daa0c12037c03b0316359a01dd281030e00eca07806f10c243241ad406f89f2503c944816d1b06206c3ef844f1026205c3f381250daa43245d3852d00de21841b9406fa81e13e411280d70b1e151403740d78d22124c06d8053046e467201dd281005e37ec94081a300b2061c0d980d7007638c48648dd309f2040471c8e19290608d47af812511860edc368881f102e2e9c41187e71e421d0a0d9c1b3030e00ec0da844f039f1f6c6f887e70819071e70a8c751c3906d603f8e29067a2a2a0d9c1870076040427c81b30dd237dc22787e12092360c5a18f62836737dc0d98113042e0fa20d9c44f0fc241249548dfc830f062c090810c82af062c1504121a81e0a82086c18b1a4902c638085090161040638085092036261c20b841916e6475c2ff80d51a2d035e715833d1c3102c69b5963b08421fc40d984da813f1b543668154811300bc6fd403b842e0ff481292bd172e00ec01c80f10832342a03cc3f70fda2054248406fa7260d2a022c33b005f01e4841808900f201bc017804522a6044c098813d1d4a3c0424d81611e150226017818680f301bc01780451bb200bc022848280df01140e3802f805e420c03740718262454a037c21909f208049408dc5250201bc10c807100f208d46fa4079881637c2038d28103e23492037c21909f208041278079008a110c2ef807f00de469409f80710112373c1df8dc9076609ac54881011519022627c82012bb63aca037c4f90432093c03c80450bbe01fc940808904d6027c03792811be9027e20581b51c15022610c928109f2093c03c80450bbe01fc0ab816d076606d4092838504d627544ec89d112fe02c41028ab912d20f744ee83090912)) (q (ReplayFast.packedGroup 6 0x1c600c8017001a143c214859f00e254940d7807700fa10dc2e9918706e22d2405f40878cea48f2038c019002e10a42cf807f001a01c42e980770a1e021c0d883ab0ad6060c97040878032098c212800c80fb005c21485411f1e0b0c0e884d7217e41bc90f86b680e3098c20280170a1e10a42cf80ed021a4ff42b0807103620bc4a56836b120e24fc83788f280ef005c214845708ee1012037c0170852167c2bf858520be24c455e85d28063241c105401f8b3e17fc498950e8033003400f9157072a006400f9157001900ae9a68631084d00660158019001a4c5c018816d0daa0d74027c49b023e4462018c01f0056013c006402b801a00ac139844c8057003400f80310055013e09b802504820fbc3f28775231a0a045c84019803e00640e4928902da4afc3f090490336030a018ced10019006600f80310542003400c82251c1a423420c90f7046e0382018c031005e0184027837f064a0f9c1a9834f0882125c271814b089e14bc92387db0fc2166c2ce8783203a203482484c5098e178463a80b308e20c6436981910115013e00f8077001900c600f806b001a01bc1bf832507ce0ce4018804e80df04b400c406d8dd2547a01cc645276d00ae00c832e803f00e4043807d003e0034036850b00fe00e4043821100563e5c058806e805701fc108802a80db00e4043806d00fb009403e878e80db01fc108802500da00ae01587e5257d01f6898807d004a44c43ba9123172246341158281029d00ae012802b22621dd489184b126ca4634023822b02260a02043c01f001a021c28580391f864afc3ed87dd0fce37c420c843d0d2e1192043c039039e4afa032c6cd226900e60328d7300ca00e40138fad001a020c6b3406580ca00e2037c027001a3e5c7aa843d00620fbc27b87db16f61f9c4408eca80db3e5c0ec8fa480cb0194006807f042200ec1788b091daa22da032c00d010600ec58490e8809f00340bd8061092e07640eb964f0496552487c8475000a1b5436986cb0252166c3f4845d0f2a202a01ccdf90072349400f800d01da0bc401d82491bda0c5c055800d003e37c46e295491bea142c08080970dd213545258b1f09162c7201dc0ed0272039c16182a9179602fc7c7800f196e19d407b81788073007c0068d2504e6068c4be8217244e03b4706803b001e3a1401c821502e2449a01dc68d0c7e192c3448d111839007e02c801f072a4ed407c401f80b21114006c06d003e00ec2158065001a167c213849500dd003601d804f010e007c215800d1e16356c95f87e12092512478086d503363c1c0b58ea5053a5682043c01f001a2f6c784406f8b3e091491b83bd09ae044c29686c905e5013e01d9083003e00ec80c822b22a6044c2af800d00de013c7858f03089e14bc018964f0fc63c1c862810123a23c3a037c01f281e00ee037800d00761214894406f801a09cc0d1801f00fe021c03780af0b3e10a42728239097a43dc364852d02863a9424d80d7164e469417940d78936003408d811d2232035a0a1c069037e221206bc0271aca13dc8178b7b01ae357a08dcd231bd6009427b902f280e378c24d80d7882a3a92043c01f001a01fc03780870abe542c1078de6810f09cc0d18087015f08446f34087842e167ca6484e5047212f49fe8673054a14e439e908f03ce1ac41b6835503a501be03f800d0b5608446ec406d801a00bc786405d845601b2027c00d1dfd00ee0068dd8803f0ae4006c00d009e00bc8648ebe801b007c1e1806f003e005c284800d0852167c027807f00760194a6e940f084e247c2bb886915920864482805d0236478c4fc405d8b3e43dc29a93fc8077007c00b859f00de01fc027800d00ba10dc21485d3015e021c26485ff16e612842118263080a153c01d4087802e10a42cf8087084d017600f806f0b3e017406b84c90bfe03662bd826281af007c06b85cd002e10a42cf842700ba157c2d5802f04c616242bd8585114e17fc46888d711b62984455828305fa1efc34281df0742051c45a839310bd035e00f80170852167c213801f00ba03642cf82630b1215ec45385ff11a2235c46d8a6111be0bf43df868503be051c2338913116900ee01d806f003e005c284804f01ad00ee371823d0075035e8f1813f234a2622043c0170a12167c87b808720de478c11e837101ba433a057c149027d021e6238015219602f414293e320a2433a037c01f0786007c03794dd009e505400b84290b3e019421393ff2b4609141de85410d62135a037c04f001a4a04037405d801a007c00ec40504c5003600f9083003e0074006403b802e10a42cf8869051e2fcc970401daa16005a006c01f078601fc00f804f0076035c006813f234a005c00e8219120a07d200ec267002e10a42cf801d09c9003600f83c3003e167c00b804f0076035c05781490ac24ff425c842909a21334434948902a200340a18a60801b017404383b9117200341f241518b3e43dc139823d1342135c110915a815f007c1e1801f015e090c21b40af803e00ec06b8bcb015e037400b84290b3e4ff42b08869002a4dbc1f290ce81bb005c214859f0996134421388f925c102be2cf801721ee10a411e83c3086e4ff42b084d1099a21a4a44801504424dbc660829e810f4a040ad403b803e01fc0278173010e469409f803b002e10a45cb859f002e10a45e590f701ba) (q (ReplayFast.packedGroup 6 0x4748ab886502a1062e04b815f83b24b3428581d30316057c7e18417130e13648d9819083a7074c0d1827305b2075a0ecc18b009d075e0c5815f2caa26720eac1d516a20bfc52941d585ee0be453441d382be1434966951d03a6589c1d6914c83a714340af95e12caa094a0c5d2ef0316074c20b8fc283a74c3c01f800f02be559c0e981d50a164d5426c886b0372577c05d41d588624bbc02541d388624bbc7fe850b0095074633586e48317005c02540b1831602c20cfc19f1281073e1ce835f01410736271937883974afc29287e51eaa44c484441c988424dd40a9800f22d604441d29370837f019c21085fb00fa137a0decd4d1eb649a46c041bba6aa4abc0488139879a04e483681bd0a1e06ea0dec3cd027241b415f85c1017e022c8379063278651e20dbc54703e506d6899929f21f905be0b7955a836710a42bb891082af05cc0ab41b1885605a489992c9055645aa0d7c4a302d219920cdc00722510646386816f08d5043621a810d086d040e7078d291ebe38448148e0a81f34a6407c408d919602344668207020607ac010418f875a0daa04ad47706560e9c04a40a38146418a0c6c813104d05fe99c846b0e2505ce31b809682c3049427c8c0e81cf025c8a9811322ae04f4098940f01ce0524752815d0297126c0b040e789f216640b992c7006a207c21d90c502964684073417382e601840bf403580c6126c960403392a2025a004c44f108256b43ed400788ea10e427184970fb61f843f3880d102a412491083f509d2130c246848f095e001c0048033006a0e6c355865f05fe52c43fb87c70a3e18f20a3c231028d062e20480f8816702cc150418784c244ac8b58c5b007a059c42140b3812e02cc027400d801a41d20c1c00d04a905fe0068e4082f3003471e4173801a38fa0b8c00d1cbd05ae0068d3e82cb00345e3415d801a393a0abc00d1a3d05460068dae829f0034735414b801a39ea0a4c00d1ca1051e0068e5c827700347334137801a393209ac00d1cc104b60068e8882530034739411f801a395a08dc00d1cc903de0068e9681df00346a140e7801a39ba070c00d1ca5036e0068d3881b3003472c40d7801a39a206ac00d1789030e0068c2e817b003461640b9801a2f0a059c017130102c6190818b07bd02be16393ce809f003402740ab942e28742448970812f00341a2408b801e02da044c09104c24d0c62d916b2242149c151927b04461562043c00d002e013a041c8470b7d01fe25686b724a901f625086bd084d01c683f807080ef126c94b868280e314bcb18406f892e3142034c363248611ca030cd8322064682027c02f068900c60a982590ece04ac1e7827b036100be01780311da20d2c223833a806300bc01880612502013a02fc05f28ce4afa030c3e1088e0cda027c51b07b100c6018844500b100c619d954f022e0a8495f87db0fce0d24a9d834a805f00bc02580310572537494080588063012c07c816d05720ecc27c8031009e0164216807b03b6422c289818f13f5013e15c816d054200ee4229179257d00c607c881102d900be025802f006204ec02c4031805e04e45e580e700ce50041b0835d02a60a3404d80ef29be0fea017c04b005e420c02c402fac4a05b200fc49f086d00669c3841c802b0fbc8be92a8801b00ec00f802300320054006802f257e219487487e5024e1dd48c68b9101b607dc0189465031a3d1a018c01f0076008c95f87e50eea2e440fb87db0f0643a41158865024e00c400c800d29d253bc7ad94cb053d00ee0188015001a00bc8ab8dfa803f00540178d75006200348ab8015005e00ec178801f2ab22192022c6db0565006600c800d002a00bc8ab833a806300540224019803e0054006802f004e00c47ee81d900322192018c01f276a00340418027002a00bc0308f99087a44a40ec87db0fc23e9c82493171d9a047424d88b70b6212d200fc0150111006608e8548802b0064006801522ae005a00ac015003200341e180170852167c285850f230201bc13140158032005c214800d1f8600641e180770d92006400b800d0a1e00c40388069002a10a45cb8263003e04e40d581ad169202ec1bc86b520be15ec21b822b21d2013a00fc0190062007c29e8436803f00640188071002e0034287807704c601f45e58429172e167c87b807f010e41bc8f18135065a007c1bb85510b06467c83683891162235c46d88a7265a22e2043c22b0d9201a400a800d017a02e433b917506ee036c35888f3009e227c83e407d802e10a42cf91e880ef00c400c80170852167c29e85d280e300641e18019002e10a403886b70b3e109c006850f00ee04ac09c853280ef003400c8071002e143c214859f084e021c35b86f500ee42e405e4077801a006403880170a1e10a42cf8427010e00c427382630af610dc35b86f506ee02f2038c019002e53240188019002e10a42cf85d3084e003428780d909cd00c600c8017085200347e180190786006400b84290b3e00342878071025604e40d581ad006210dc2e9822b205a2d2406a8015017601dc0e585730d5e254a027c7211ec634dc0278dd680ef00c425e80188063003400c8071027206b403b80170a1e10a42a080310b9a42fc35886b713061c847aa40318032005c0068071085206ac0d6807704c6143c2cf84d703a2073403e923f0062109a03ed2cb0809) (ReplayFast.packedGroup 6 0x1e468d8525281e30a203cc033028e013409a805f02521c4408f82eb0d12193431f90a900f2053c9ba81530dca11b4007892b15ea0f3c0d68cf726e1053e3478c8918f231fc647860b019901e603c8147806600f40b1808e80f300cc094811f009a42a417580330d1204a402f8711026a045c00280e30a0a051c03c8d090a4a503c60d40798d1e1bc4678802d087211d45328078828f29bc5318a710e524f0c5394137806604dc04781bd0066017c047813b0a2a105c905413b806655cc22d41378066054c02f81170a2a4b7a09ac03301d703ac096c3c7204504a6019825d02ce45aa08fc273034502f602f80bc802300cc026826122560444151801108b64ecc66641119e3a00ca086c5251e8104162928f2881f7017c04980bc81ef25d44b6828712cd03660d88032817b479c01940938066017c2518169082a02f406c842b01264904070cb0904b637e2049c033017a03642158093035e105402f815f28520f8c124888e81b300cc05e80d904ca128c0b48121037e034408892410141024e01980d904ca128c0b4809301c20344088942922ee1944966914a81c30174019806b01b202f420a805f094605a40af933709be20cc229913322be569406a89c0812700cc45f8033094605a40689241006603640b484a30222469c0498265017a06bc02f815f014245dc75483e3085641bc1498dea81b300cc0b4916a81af50a401940d59e161c146ec40bd8066017c20a804a81270d9c903405f8066017c0178169201d017e02e803300ce00f401f800f022e128c0b4911f14ea057c0b781b122d621dc13080932012017c976884b020a22fca7b93bd0d4d024e019816922d609842518067001e044401e9573231e4a7caf9803300ce00f40b4916b04c2024c8a586552ae6408c3228543001e469c251811102de45dc1af83672bf206c408b80050e1a1a7c56a892b1c6a072c7ff40938066128c0b4933709be14240c84067855a00ca02fc033022e128c0b4911f14ea057c007803d022210040b7900925da035422980fa80bb019c019c0d7017a157c019817302a2083c002805f01b204d4019817302a2008c02e87710fd2024ca54815d02be04a206cc135006605cc0a88023017a01743b887e9012652a414a881101ed0176019817302a21de43ee93bf00ba4faa05ec0bd02be04d4019817302a243a4432822b024e035c002805f15f204347ad40d7806605cc0a880bd05e204b205ec03302e6054494080bc8187165c6184097887211d43f3880d058900ce06b80c302a2025c8a98113085600cc06c80b901c2027c22c40e1812e14bc89b8ba681b3035c06181510276025c8ab8bdb000a00cc09b816102e1030e10880c2817b036405e40c3a1d2051c06b40bd817a030c070819b023d0526495890706d504b60bc88648237320443240e78cd61a9206cc15f026d017e07381512502017c06c40f79eb6057c0a440d9826e057c08d405f829e03640738151000a10fc24b859900bd03660278005029e039c0a880d701b210a421f84970046138c95f805f280e1f942cb86c92262331206cc11b01ae03dc06c80e702a2057c2af812d041e0762096d275000903de07381510316046a06cc0e702a2053c002812d01b205f407b40d982be05f493a80d882fb5614a9d412d83a604b2073c14f02e6039c06b416b990e20ac831412b82d62f440a9812b1afe4aba05cc31b2399007624b81cc800b02e4874801d000a11bc6b940db800e036c1f741658c8249520abc123116d04be28492de81df406c026826108b245aca5784d11751036e000824a8167001c227407784f20caa031c06300ed00760028d730166149469240058166349400e800481ab05a487e8ea90389007615080db003a02cc692815f2aae521c83e80d51b3a290c6a940d5804e073200ec429003a054c09580fb294100760af80b3003a0dfc69780ef17ca2fa4a4382431f020b0c27b8b7b1aa6054c9ba831f241633649ab401d8542090c0e481650b3e007487b84372992055c06a814309c204ba0b2c1c90542521c371815f21a2079c0f680db04e6000c0b28429037a11649ba808f0d3e06840d3817d20fa02e20f6c4291ace0f3c9898f8483cf0a84a438d768393090c2ea853d04860a8421485d90b46036c0de84590392023c04a81a1034e0e0a00ec481003906f6ab9845680df10fc037416b82a645acb2a959b07f105960b28da30c2a36a20b2c6190c563682097c497004e41f49bc401d80060072090c067084d01262cf80488007000c05cc0b31a49000e6b38003000b4a046ad400382be000c0ab80b902ca05ac0cd80ee8007057c2af80b3024234ac5e08bbd1a5e11d4003849707de0fb40008003000a488412587e919de117428e85e0824310a422c84e100ce057c0908be517d220445bd8f5b1aa604bc0a9937522d6003c01e94df1afe21da090c027085211642708497280e44a49bc86c90fb6044c83e87e702a64dd40078029135e04249108421094e12941588bdd122103ee0508167074a45aa059c0b30242359a059d0830542455c05989510856512c6b98d5b04e603ec45d83e30dd213546bb862516b503ee6ad80b31a92082480d81bd1ade03ec6b541db90ca376a0ecd0e90aea05720ebd1df0031074e0b981510317057c94080e082f304740bc415fa62e062c0af81788317057c0c5915702a2)))) (q (q (ReplayFast.packedGroup 6 0x16ac00a806320c6037c1ea82d504e6068c0af804d01ca042437480a1019f13dc06740e58066002c1e3845a81bf00cc00a82d7001616ac13981a3009a04e2050c00b002a018c0724075825238d2031c033225609cc0d193550cce057c02681bd0832044405085590c9e043438740158066002c031801504e6068c22c80df223a01d4966816f009a42142d5808924fa0bac34e875f0d6a00cc02686530dd644fc322855d1b1901d6019800b01be4b3402c827300c6068c0b7801508b2447420b85ab00ea03943668bb503f600e48a540e58066003408b80051bae38744488e3a80eb00cc02682eb04c244542db8065a7ce039200ac03300b2002c06f850909c201d40068117000a009495f87e120920194752815b097e0052032c49b2b2201946f540f5806609cc0d1804d001a045c00282eb17ee304c4488c2481df00cc13981a302de4b34026800d22d6042c0a080e524f62fdc95d8bfe81cb00cc831804d001a0b5c11185b7054604fcadf808a81430284019406d9bca4aec6e840638066037c0058117025e002c06f80c501ca166402c800d00da10ec0778de51ba2018c71a40ef806601b4005804d01be03142ad81b701c901b6019800b01be03140728059022e38740368e1680e301c46e540c58066013408b8261025e44ac062916b01de04eca56943881cb00cc02c800d022e0014042cdd51bd2126c04292d281bf016403a8df481430984301407580b237c402c802d9bb200cc08b8005005a56ec0198059001a05c46e54071a576377a036c6cd00e2001202cd40f001500be2d4812080234ffc090400b801a0d740088059006600bca18816d072a057c0068117000a002c9c5402f809e00cc09b8273034615a200bc2d524d5004613980f900b10036019801102a600cc008800d002e00ba006c00d029e1ba4008816d00ea01b41c586d124c101d6019814f0022138408f89e080db00440a785190022053c006806d02d9003601980df14f200cc008800d029e045ca14851713c22ba2006c03304e600440d1800d0cce013a02fceaf12be017c399872b16b1017e4af8b5b0e722eba006c05f00660044017803300ea0034008814f13c2145c13981a3002e09842d9815105b6039430286030aa2106407a82d107960c04374816d0142212207ac033029e09cc0d180c105d60f041ce956b1539039602e8011002e053c1d1842f06d501d6019805d001a053c13980110346021c06f82610b6644ac2c3809102a2196416d800f0476506cadf816d01ca1f041b58075021d03964f085170c06106484581cf1091037e0198011005d033e06787ae801b00cc008814f13c2145c2af82730346045c02785df002e09842d9815102c6486408a800d26b603d2006c033029e0044027801704c2058c08a81170a2e278413981a30b66054490c80e50bbe001407180df07ae0f441b483870d9a2c945a9800d03ba07845728581173903d65338a4d14a6293c07a8a6a822b074435a815c81eb0e341a387310229039600282ed01ca03d452982ef149d058e01982730022068c02782610b66054400b814f13c2145c2af8117000a059c1b480e302e6058c17680f503a905ce0198273034609842d98151022e299c9f1911482cf3abc4da8039268e1ad423f93e30dca19d44174163806600440278261002e177c0a789e10a2e045c002827306d23e041c583a9092e038c42b87ab02c6100c36984af102e1f9ca54833082c700cc08b827314d22d4459190ab071a46dc571415d8b4e180a08ac3a910ae217c3d590b503060b2408a414f806609cc00881a3009e09842d9815102c6017c28981172256403c048815d250e059c0a7900921560c445104163806600440a9c153201e00ba0aec033007e57520a8c03305aa0b840b191b0829f00cc06091b0826f00cc19a844711c20ed209ac98f05822aba094ce1d205238ea08fc16922d609840da410d8a1e04ea085c033022e252c85582a28023503c019805f022e001400880799be200c657c8df480234a0401980310022017c0a381350252013413981a300f24dd40a9850f07b645ac084813a820b2be470d407980f205cc0828dde80f301e479c410988d246ac1ac40318066004413085b3023e061a008c273034600cc02f803104c245ac0a981090b66051c094804d05d6402428a845908320042084c0332256145409d40318066045c018940f00be04dc0948711026a047c0848f81000a05440b9814e821300cc02f8147022e042420b810b0a2a03d4189830b1369042e9058032821300cc02e805f028e04d4094811708ae11644a5851526ea054c0d5800f021604244908eab2012133c31f84ad029101e62928de2806300cc0ae8079026a017c0948711023e045c0028179021a00c40c5851527e206a40be8f39250238aa0bec6f1173229b40718f28806300cc02f817902ba01e416b813502521c4408f8030821b00cc02f817902ba01e416b813502521c4408f81a7006300c40198117000a145408680e30a0a05f4536871d0e4a29a41868a52821b04346f441a78066017c305818b0a2a28ac4ba81a9090e28920c5c03305ae00c20bec17b01c6141428a8a6682bb00cc02f8f81026a045c002815102ba05e601994610a2a3eea0b9c03302e3045c57c800482bb14946fe415195f23f7a0a7c5251c3901e601981350252047c0a3804d05d6) (q (ReplayFast.packedGroup 6 0x10ac0218f848017002c04280bd15f2022205ec00b02be01dc05e809301d502f6005815f00ee02f4075c1d32b2e045a005c00b02be03ac07a81290066054408e814f02be04ec02581290066054408e81a3112222dc09281bb03b1053e0af804b025200cc0a8849b004a521cb17819481d7002c0128af901d600cc00e811d029d002e0ae927500d6002c0f9415da50203ba005c00b0226057464041f395f204da0f8cb8728f6037a0e9c17b03a6046408b41db835a07b2043c2c30701012e043804a8257148ca4940e1830a069a04cc00f01320772005c00b03b5035600580e0811b002c06a40338066002c095405d801600cc02e808c8147002c051803282ff05fc01941ef80ba09e20c8c191006507b60058207006504860908032837706ec0194095812a00ca0dec1bd0065000e005800283c701740f1407d80ba01f203fc05d00fd02c600580b0835306a401940dd80160372015c05d005507a600584ba83cf002c72540c780ba031a069c0d300650786957803283bb233401941d9801642820eac00b1209074e00582ae83a3002c13f401380ba004a0e7c00b22f5073602e88988397002c8c341c9801647220e2c659006506fe02e85768373017444141b780ba21da0dac00b03dd06ce00589ea83634dd401941af80ba594a0d6c4310065069e0058f46834b002c8ae419580163d520c7cb6d0065032e06580328317321c0194187a59a00ca0c1d165006505f693f8032809700cc005804a82e747ec01940c1818200ca0b8c835006505beab9803282d7017441941698016515a0b3c05d2b8d059602e86b68123024401941639b5a00ca0aed15f0065056e02e87a482b3002c6374153801631c20a8c00b1d8d00fe01f8032807b00f4019414f80163b0a0a4c00b1c0d05160058f188277002c7d2413980163c5a09bc00b1e2904d60058c0a825f002c664412d8016331a094c00b198504960058fa6814b0174052411f801609a208dc00b1d61045e0058dc6822b0994019411180160f72087c00b07c5043600583e48217002c124410980163d3207ec00b192d03e60058c9281eb002c7c940ef80163c42075c00b197903960058228806f00dc019402180ba008206fd16b0065023e0478032818b418c01940ad82d200ca050c159006502260058e02810b002c6ff40778016376a03ac00b1c090166570866d20ca292402c8ade80cb002c77f406380160f8c45d81f480b3121c56e404d862629f201cc03300ba05aa018c033007e0794831402f80163262016c00b1e8e04946ed402380160b4c16f83e4802f01740198955031e45aa00ac2e905c605d2008c0330b4a0042006c2fb1bbd002e019800b01d600cc0058481009d002e0058525001a002c08d80330046005c1e283d5001604740af8273034600540268d0923f5008e0af800b001a31946308ef103363b7a00bc03302be045c002800b0046047400b801d071d005e019800b023a126c0af82730346045c00280230072013400a8d09257e4de488c91fb20da1f6c45b84e1027240740dc8f5f02820cfc07e40158066045c002800b00460072005c0590066005c005802d04c245ac0a0912b0052120403185b3002a01340068dd3183e38646f3927b056a38aa00bc033001600b4895803d04c245ac03185b3001a0b3c16880170112031488a85b7281e0192016c00b281e00546fc8033001a045c002802d02be0214005802d29921384017803302be003408b80051b96377c1658025113500be21d802f180e00c201ac119006900c602e803304e6002c0d1802d02be5324077816f21ca10a40f1870d001a01dc96684e1009a0bac8048195006207a437390bf15e21f2a018c05d02be04fc8d2842903c606cc2cb803112f2375c01a8dea806304fc8d29219061a255c6e480ad1bb900b6019800d022e0014018805b005a373cae48de280b738546e58ddf028a01c2018c033022e0014017807504e6068c026800d007247ecaa8823d0062385402d8f9a806300cc08b8031000901d66098af9183500be019812d0015005600a802f00730b34019402f801601d422b8039281e00ba01cc3c7006500be019800b002a01d422b802f07aa0b5c16a84590a1e16ac031815f04e6068c00690090142039406f86450caa00e42d48149024248641898585247a4f42072c05d08b2143c0af906f0d6e052490c83130b0a4f4206fc05d00661164287815f095204840b2807f0b5211b40a4852324320c4c9e8402f8066002c2d5801500c609cc0d1815f009a00348fd86490c961934254802e80eb00cc005801500c609cc0d1804d085601d48fd82e901e901d6005801500c6057c1ea80e500ea143c8ff869d027501d60198117000a00540af800b0856037c072810307aa16ac031800d0dd21c4403a909901f20284495921924b616143e441039eb62be470540f9806616ac00580150dd210ac08b8063000a55cc0818b391bee187409440758066045c005801500c6001411183112ae61c5c03a40e58066003406f800b2132023c16b82d50832105c00a85ab00c609cc0d1815f009a039428781a5034239f422986e90d8e03e485d8135013a14da07cc03305ae002c21580150b56018c026811702060d046fb830716da0ada072c0330016023c831801507aa0b5403182730346057c026811708b603945c3810908090396019800b0856) (ReplayFast.packedGroup 6 0x8c406bd0e900f100ce03c800b015600cc06b8f6d15f23dfa06bc00b015601e4070802501ad038601987b904c63fdc57c8fd8806700cca4386191f022be47b740338852521c00b81a908b2290451284e101c232a45bd80331d71038637884c1252a3dba03cc0ab00f1035e2149487035a408c1e1849509ce1384a03857b0d924cd2066c6190199007e00f81ac8157057c6ec815f0906002a00ec0d71796044c5d18647059e00742148459210603840af850f03564f7c35180aa81c30b3c16e95cd12e2038c4328bfa803b01ec0708bcb02262e8c0758a1908a600744328c1e81d7219465984f902be2fea00ec1a31746286c31280d71796044c0128865184e007480d8c1881c32e8c50340d7806e059a06ac4290b920482041c0bd011a020c06b803701ca062c0e780d481af43a410980e11bed020e025808d025655fc05e804b02560094046800b02be03ac30780d70106143c1e986c90eba05fc8378a1a81d7041471640d7804a4afc3f0808320921b340e38af91f0103560768052818f03cc04940bd809601ee215807b017a031c7dd84e101ae038c95f81610fc21f943cf877529f64f04014808f0282064c08994471ead031e03d80bd22ae035c7dd84e122a625440898c0f1e0102f6215812908ad01ee05e9153006e03940c580d5203200dc04780c9031610ac8ab807b2036512c0ba407ba03200dc04780c901ca03ac4a8810f0dd2031c057817d03121a2c07c938d125601ea07cc68b16ba32440588c6681e3073c0ce805281af454c21580d7211a3c2a06bc13101623af206ac1ed039e07ac0528052815f03c4049c13b00a50236115802f2032012a017c0af01ae08c406a81190456044407e80f9005e068c0f381270336023408480b10126046a08cc2310015035e05780d50456035c08892bf25021f94046913126ce32c40198ebc822300dc07281ed03ca358206bc0af01ae3df40af92810119035e057849701ae333c04640d7815e035c657812701a9035e33f8bbb033633b2057c0af1bf100e601b80f1007102c624d92bb023205049698037011d02be6008c05180e300c05880d700aa04a46fb8df1089e001c3f08df5209202ba06bc02507de1f848248079015f03540af80d7011a4e5c6e2409583de025204fc3132b9901ee8a981a1028210ac03d811309c200dc09480c70192077425c813d015e027c0888ba70a5e3bda088d2bb1e1d032606481b90382014a057c1a10282077405a8f4325763bea027c14701220baa01ac0fb006900ee1898307017500d601a815f03a200ec02781c502220c24180815f027e018605f80b71f1e19e4057403b82be00dc0c581a502220c240294035806a057c01d8037011e01840a08ddd25763722030c15f006e04fc8d28061011e057c6ea81171d4a13e41d98aa3016a080a030c037011e05040af92bb1bb100ee0af8dd90016057c8d2803a809f0c2cae6403582be00d46ec403b80764b4c24d8dc8806b13e40af91a5027e177c027803500c2262c284806280c3057c03b814900164394001819503aa043c22580750d262a9a01ac15f234a16640308077022e00d421d808480c3057c0308ddd02963a92030c59900c2372401a843b1c15018627c806082870b4c168811e825704ac094805681cb00dc0624055806e023c062800580ae20c4002404380860392002c0550009015e02b800480a7014c00240f381e60012074c0e9000903c607880048277086c002405180a20012095c21f000904a61fe800481db03b40024037806e0012031c17b00c5049e0dd804a824b17340a140c781b205e204dcb8d0015026604d8098807b00f4063404d8d120132075c17103650386840800a81bb171409540d38e8a55c205ac15f01b902b60aa816c80fb420ca364055806e015202bc03700ad014e01b80528007542c0014047a2ae012a016c15f015a3a92015c1fd0015004e184810c801f00b409381a68017002c01584e10016012c215802b2896004c0078509092e126c0a8400f8096002c2159449289640648ab800f0056004c24a8121269a069c0878515214a00f4092892b032900f603e819080573eec02540138096002c215908b02260dba007c04b001610ac8458113004a3eec00781ad092a13849bc400f8096002c7dd842b2032512c8ab8043025200ac009800f007a011c4a581c5039202ea023c04b0086002c8ab842b2896406407581290056004c00781a91f761454048944903460e4402380b527c6058c05d8421058e45c205ac03d001e068c06982eb03060a9c0b287cc8027023c0c58012808f00ac025800b08563eec8ab81290a2a138480c908b0226512c01280430e06011c0478013ab2654f400980ba808f00f40ba80df02d612549bc402b81c2012c005842b0252512c65b8fbb09c2406484581132892455c01281d1038a48440ee81830a5a0fcc3f09049096e012c005842b01d6009480c9157289207149088cb7289604a40e881dd030614b41f987e50eea41bc15d81212116067c06f85f90122068c17582ed00523eec55c80b5212e145438a855f0056177c0d38047029a0ea442c88710f4e119c0ff81df14750386025800b0856422c05a944920de425ca25802b01c104a6025800b08563eeca24944b0056069c8ab901b032a1ba408780f51256049690c818481eb1324268816b01bd03ae025800b017b))) (q (ReplayFast.packedGroup 6 0x439403b8025826e066c077402380ca012c0118f01004e1384012802d0a123c1a012c497004a0dbc1a69406805b009427085150156036414e889b1d49009e0118fbb0065008e1d88f010046012c013806b006e062c04780e5021600b40f681cf03d600dc02981af0d5202941918332805b012c1d88f010046009c035810b003a01cc2078013012200dc0c58147015e0bac1c88cb8804f009c05e8de6804f02f400e8bff17f22ff402a8129006a37946ef80b31bc5008e0258f01003200dc0478141003e00d46ef8de30ec64a8c3b4401f802600dc02e90e51e1d00662ba95c2802f420c05e40138e2a012c00b822b0032023426b80130086012c0088013003e0392009c7150096005c04680190456135c008800b0026002c02580170032004411580232032011c1dc808b13fd008e00587150096005c04680190456135c0088027002707140118013023e09d2013c7150096005c0468429019a006400880e0803f006400b822b00961c54046842909ae03340a1803112550066013871500320b4c86180850046012c00b808d085203343904019804e012c00b808d003208ac80c802d01ba14e403e801f21ee155c3448c13175a309200fc04b002e023421481650e2a08ac013802d08ae0374042801d283a049400f81bf00e900b621b803f03d9009e38a804b002e023421480cd0456021429e804119d600f4390401f803a0f0c00f85148033005c04286c9004e002c2ba84ff0246412c00c4027804e00dc0478017010a1b24024857509ee2dec817802d026d012636484ff004e048c9c283ee808f0224032403d8046004c04180490b1d00ae01589ac802f012c0088016807702f408540178142012c38a80610076035c2158017007a011c0b286e70cd61c82023c04b002e1c54215803d008e002c495938d1206133c04582870e6226e2023c04b0e2a034c4954017809610ac06b87150a2a005c03180ce80770184050804b0e2a00ec02f851509ee018c03f800b008e27ea03fc7150a2a012c06380d316b9018ea6486e8808f1c540ea804680bf012c07d805f006e0394047807f013a018c01b818b01ca0074085811f039e10a40f182e700a65074053407f806e023c0438063816a042a02fc7150016018c055403b80c2028401d805f00fe02ec0559191001502ee005808b077202aa045c04b0e2a280c38c872f140a27ec01e845313ed01fe38a837b06ee022c38a804b00761c841bb837b030e007434580c50d6a064437280910e1219d433982eb017e0c3c41c405f830e012c00e8715006e0394047818b01a601fc06284d100be02ec136407f8e2a012c0698037011e03940c3801d00fe24ac05d80b5816a0f0a05dc0bb015e05f203fc7150096034c03f892a81a7007434480d301ab04a402a407f809600dc047871506f60ddc04589b50996035400e80bb00aa114c03f8120817718fc32486e4811719ac4628f8e807700ec38a8515136a033c33588c524321f4c1bd836505aa02fc04581dd2aca11b2043c037004207ac0f6403b81321c5428a81f10f8203ac063808706ea037c387906f0176032cae6803b00bd037e1d7811501bd031e01b80e50316031a075d4710ad6037a070c515019d035e12380bc80c31c540508169002600c418581c503960182069c18906260c4402940c780961c5428a94710e1e190422d805f02521a7a050c0c70142273a063c04b0e2a031c066c03d002d031e4e4804b0852031c4df87370e62272c06989cc818f021402581b51396270439a8453138900f601e80f508b10316214803d01ea0f0a050c9c90e321c7439289cd139652144df409b83d61aa204bc03702b6014a044c5751bb10216008804a8087000c02180e481070c34018407582de028a021c143031100fe01f803726ae4674181804280bb031404791532032017406481ad020e0772037c6210c2a00440238037011e01bc5fe8bf91bce377c6f483c3016a167c0d684e11bc6003424a8007012e0fb4407856d091901be0088482808f0044019c0790aea035a018c1c50219004e0e280128023057c0418429290e005c01980370006023c0d88141035200440508031008e01bc03a8e171c52033471a406f80de3e045218eee80df138c94a8edd1fb64c6c951806e808f3fdc7ec92951c6500c60af8083290e00cc01b81b10852000c0478141002e0044050804709ee03b4029803103b61254042802726f2044c04086f50c9219040c78f8e810b03b402989650062057c01b81b1011e050402386930112021470d8e150c564132044c037011e05040c5815f003a022460d80c681131da40c68d12808f3e040238e3b1c3a1da48f2922c808f138c94a8b7b1dc500ce041948702f6011c01980790abe219404d8113023a00a422581b101121a4c76040898f722842041c07b010605ec00e808900f2308401b818b01da014c01880c7818e05ca044c0e1011a0222070c17b011a035a050c037011e062c07280f122a50046214859f0022568a041c5ab00f600bc04180a10016022606380ea81070284005812b018e16ac03d80370362057c00e8135011201d40f080b9010607a2050c0f302f616ac03d80e1006e023c050818b018e03b40298031206103ce0bd85ab00f60384063823101d7009c01b81b10316057c00e80ed00a600c41f788b702e6047433f8c5d18aa2ee400340e180f2) (q (ReplayFast.packedGroup 5 0x62a01bc029011d00ae00580e4805300dc005c00b0076038c27c92bf0fc21f943cf8775005653ec0a08029011d00ee03c80851e060214008803b15f23c1a00ac0150091012ea64804a803f007c025405580ba012a028c06f0095001600a8004809f04a4025404d8202012a023d0e50095000e001804a8027004c0564045a90e012a021d043009500fe00a81b680774b5c02540358852012a007c00f032d00ce0098dea805f003c5a6402d88b6012a015c00f0331008e0098c28803b142402540118026012c0088f0e8017002c04281d6803702c46e94015803a012a007c04b004605ec1d88033002a00ac016803b0766003c05e802302f600cc00a802b076200b401d83b3001e00dc01f801b0042026401a802f02ad00fe09781350466570a00dc01b005600e4029803f038602da01fc02b003600e407281eb004605ec00a8037011e007409f8093018100e60748038801f00dc04780e5003a10a48728457013201740e68021001e07ac0ed81f9010203a401c8051009a29ec096403b805600dc04780e5002a00cc011817b0762069c01d84292106439422b8099004207ac0ed81f9010203a401c8051156625ea01dc0bd005600541d880331ebe069c016803f0202219c7ad81a90076272431089c308ea3ed201fc015076200cc1c881a7005600dc0c580e5002a0074011817b076202bc02481cf027e46944bd402d807e000c1c8402b8046005400583b300564a0401a81028057420c03d401580260b0c4a8832d004605ec023801511e200b44f2896f0196027cae68a11061e00ac0bb402d8026008c0bd8951008e0054478800b05860cb41d8802d0abe010c065809f2b9a08740228177134e0a1c4f44045801626dc1438a3c8087004c2af896b01ee05dc2c58976805b1ee400ac951008e0ec4019802d011a0b0c00e802302f600dc072812b015e010c00a818b011e0504024806d009e047c05181cf010e07ac2848053279e034405280a900b21424022806901ce51e2027c037011e062c0728033003a008c0bd810102fa0264a5f80c9012e014c5be904e809300dc0c58048808f0ec4019802d008e008a024c04f004d011e091808d116d005601b808f02560b9c65b801503d9010e01b808f031604ac072801d000a015c65b81cf002b54ac0808014805b10a414b81bd05861b847ae8133085200b2020c243086900fe00e80d4807b004c6fe40338026008c0ea8951250237f2018c0132576375a016c0950301009e01b809b03d9008e042804b0046120c0134023804625446ec40278046012c013895100ed009e01381450016012c0958139011a4652013c013009605640a981952106) (ReplayFast.packedGroup 4 0x48748002800300040464003800202f4014800100060014003806702be002c004801b1bcd002e014800300ce057c03b80b1022d0016008802b001600dc00e80050086446a004c02900160124001806702be013c038806d1bb200240588dd4800f002c008801d005a013c0264003802e37d4014802b00160124000803b010a026401081eb0006013c003803900a600340388e171c32051c05c8bb3271100360248769104a209c3ee87eb196a0fba003c0010cfe30846098bb701663072001c02b001600dc002868f182632dc5b14001805200440058007008e011402a8df500520124008800b008a011c02a8007000600041f787db101a0a246f8400180520044024800b007600ac0018045008e01540038001143e304c02d8147015e026401f40078092000c02584e102464e1c85e800e8007004400180ff008a011c00381530049001e02480110056002c00180450aea006445b912919021f6c406800d0ed2001c78d400d802200ac005804b0026001e0208026800700a40058011006a000c02381a9008a01540258de51bc601dc5fc8bfd1bbe01440068007129a00bc1f680db0eaa030a008c00b010a004400a8033003e02f200ac02b0016012400880af007a420c0118015006100f600880bd0079004694080108093050401b403b8052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36752 : (runProg 6 (evenMask 217) (s36752,get4 s36752 0) p36752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h46 h72 h74 h82 h85 h98 h99 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7852,(R u1 Z3 1)⟩,⟨(R Z1012 u18 18),(R (R Z4856 u8 8) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R Z6049 u21 21) u85 85),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6974,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨Z1212,Z5089,Z1212,Z1212⟩,⟨(R (R Z2220 u99 99) u108 108),Z6333,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7125,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z644,Z4192,Z644,Z644⟩,⟨(R u91 Z1421 91),Z5452,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2452 44),Z6620,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3245,(R (R Z7412 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z781,(R (R Z4755 u8 8) u72 72),Z781,Z781⟩,⟨Z1549,(R Z5777 u36 36),Z1549,Z1549⟩,⟨Z2682,(R Z6830 u99 99),Z2682,Z2682⟩,⟨Z3380,(R (R Z7626 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3749,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1032,(R (R (R Z4875 u8 8) u42 42) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6092,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2872,Z7012,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3980 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5136,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2316 101),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,Z7171,Z3100,Z3100⟩⟩,⟨⟨Z685,Z4448,Z685,Z685⟩,⟨Z1489,(R Z5544 u36 36),Z1489,Z1489⟩,⟨(R u121 Z2516 121),Z6715,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7441,Z3271,Z3271⟩⟩,⟨⟨Z807,(R (R Z4783 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1585 91),(R Z5849 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),Z6879,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3475,Z7665,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3799,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u82 Z1138 82),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1973 37),Z6159,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z7057,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,(R (R (R Z4014 u8 8) u42 42) u72 72),Z512,Z512⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z5187 u120 120),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩,⟨(R u121 Z3144 121),(R (R Z7331 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,(R Z4594 u42 42),Z724,Z724⟩,⟨Z1510,(R (R Z5713 u36 36) u120 120),Z1510,Z1510⟩,⟨(R u82 Z2585 82),Z6740,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3288,Z7486,Z3288,Z3288⟩⟩,⟨⟨(R u82 Z910 82),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1634,Z5955,Z1634,Z1634⟩,⟨(R Z2778 u38 38),Z6900,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3572,Z7730,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3835,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,(R Z5026 u42 42),Z1184,Z1184⟩,⟨(R u121 Z2096 121),Z6281,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z582,(R (R Z4044 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1388 91),(R Z5387 u42 42),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6572 u99 99),Z2435,Z2435⟩,⟨Z3199,(R Z7368 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z760,(R Z4716 u120 120),Z760,Z760⟩,⟨Z1530,Z5751,Z1530,Z1530⟩,⟨Z2648,Z6789,Z2648,Z2648⟩,⟨(R Z3316 u120 120),(R (R Z7586 u21 21) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4826 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1655,Z5999,Z1655,Z1655⟩,⟨Z2807,Z6938,Z2807,Z2807⟩,⟨Z3637,Z7808,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1016 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6054,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2860,Z6980,Z2860,Z2860⟩⟩,⟨⟨(R Z324 u8 8),Z3881,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1223,(R Z5098 u120 120),Z1223,Z1223⟩,⟨(R u44 Z2233 44),Z6338,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7140 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,(R Z4274 u36 36),Z665,Z665⟩,⟨(R u91 Z1425 91),Z5462,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2469,Z6680,Z2469,Z2469⟩,⟨Z3257,(R (R Z7419 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z789,(R (R (R Z4759 u8 8) u42 42) u72 72),Z789,Z789⟩,⟨Z1553,(R (R Z5783 u36 36) u120 120),Z1553,Z1553⟩,⟨Z2689,(R Z6852 u99 99),Z2689,Z2689⟩,⟨Z3386,(R (R Z7630 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨Z1040,(R (R Z4883 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1934 101),Z6100,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2876,Z7027,Z2876,Z2876⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z3988 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2325 u110 110),(R (R Z6432 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3105,(R Z7298 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z692 u10 10),Z4526,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1498 u85 85),(R Z5588 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2529 121),Z6720,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3275,(R Z7458 u99 99),Z3275,Z3275⟩⟩,⟨⟨Z815,(R (R Z4787 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1592 91),Z5854,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2748 u85 85),Z6883,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3512,Z7683,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3814,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),(R Z4943 u42 42),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6244 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),Z7065,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4022 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1364 27),(R (R Z5273 u36 36) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2411,Z6484,Z2411,Z2411⟩,⟨Z3158,Z7339,Z3158,Z3158⟩⟩,⟨⟨Z733,(R Z4616 u42 42),Z733,Z733⟩,⟨Z1514,(R Z5723 u42 42),Z1514,Z1514⟩,⟨Z2606,(R (R Z6766 u21 21) u85 85),Z2606,Z2606⟩,⟨Z3294,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z918 82),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1642,Z5965,Z1642,Z1642⟩,⟨Z2788,Z6921,Z2788,Z2788⟩,⟨Z3591,(R Z7773 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3841,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),Z5039,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6297 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4122,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1392 91),(R Z5404 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2439 46),(R Z6588 u99 99),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨(R Z3208 u110 110),Z7374,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z765,(R (R Z4737 u8 8) u72 72),Z765,Z765⟩,⟨Z1537,(R (R Z5759 u36 36) u42 42),Z1537,Z1537⟩,⟨Z2654,(R (R Z6807 u21 21) u85 85),Z2654,Z2654⟩,⟨Z3327,(R (R (R Z7601 u21 21) u85 85) u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6012,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2815,Z6944,Z2815,Z2815⟩,⟨Z3644,Z7812,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1022,Z1022⟩,⟨(R u37 Z1885 37),(R Z6066 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2864,Z6990,Z2864,Z2864⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3885,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),Z5108,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6348,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3052,(R Z7144 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4304,Z670,Z670⟩,⟨(R u91 Z1429 91),(R Z5467 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6692,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3262,(R Z7425 u99 99),Z3262,Z3262⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1564 27),(R Z5799 u42 42),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2696 u120 120),Z6858,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3443,(R Z7652 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z4888 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1959 37),(R (R Z6117 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2881,Z7031,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z3998 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5165,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),(R (R Z6440 u21 21) u85 85),(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨(R u57 Z3116 57),(R (R Z7320 u21 21) u85 85),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4542,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1502,(R Z5615 u36 36),Z1502,Z1502⟩,⟨(R u34 Z2558 34),Z6727,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3279,Z7464,Z3279,Z3279⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4793 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,(R Z5870 u120 120),Z1606,Z1606⟩,⟨Z2762,Z6889,Z2762,Z2762⟩,⟨Z3545,(R Z7697 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1168,Z4988,Z1168,Z1168⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6257 u99 99),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4030 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5369 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R Z6498 u99 99),Z2418,Z2418⟩,⟨(R u46 Z3174 46),Z7348,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z751,Z4670,Z751,Z751⟩,⟨Z1518,Z5735,Z1518,Z1518⟩,⟨Z2627,Z6771,Z2627,Z2627⟩,⟨Z3302,(R (R Z7575 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨(R u82 Z927 82),(R (R Z4815 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1647,(R (R Z5978 u21 21) u85 85),Z1647,Z1647⟩,⟨Z2799,Z6928,Z2799,Z2799⟩,⟨Z3613,(R Z7788 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3860,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z5055,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2171 44),Z6303,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2976 121),Z7110,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4150 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1396 27),(R Z5412 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,(R Z6596 u99 99),Z2443,Z2443⟩,⟨Z3219,Z7389,Z3219,Z3219⟩⟩,⟨⟨Z771,(R (R (R Z4742 u8 8) u42 42) u72 72),Z771,Z771⟩,⟨Z1541,(R Z5768 u36 36),Z1541,Z1541⟩,⟨Z2662,(R (R Z6814 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3352,(R (R Z7607 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4842 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6022,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2824,(R (R (R Z6962 u21 21) u85 85) u99 99),Z2824,Z2824⟩,⟨Z3651,Z7816,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3743,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1028 82),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1892 101),Z6082,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2868,(R Z7006 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3891,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,(R Z5117 u36 36),Z1238,Z1238⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6404 u21 21) u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3089,Z7164,Z3089,Z3089⟩⟩,⟨⟨(R u46 Z675 46),(R Z4356 u120 120),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R Z1469 u21 21),Z5488,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2487 u108 108) u110 110),Z6706,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3266,Z7431,Z3266,Z3266⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4770 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1571 27),Z5822,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),Z6875,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3465,(R Z7658 u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1134 82),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1969 37),Z6128,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2914 57),Z7035,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4006 u8 8) u72 72),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1330 u10 10),Z5176,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2382,(R (R Z6448 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R (R Z7327 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4570 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1506,(R (R Z5668 u36 36) u120 120),Z1506,Z1506⟩,⟨(R u82 Z2574 82),(R (R Z6735 u21 21) u85 85),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3283,Z7480,Z3283,Z3283⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4797 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,Z5890,Z1626,Z1626⟩,⟨Z2771,Z6896,Z2771,Z2771⟩,⟨Z3564,(R Z7703 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3828,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1180,(R (R Z5017 u36 36) u120 120),Z1180,Z1180⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6263,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2944 121),Z7078,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,(R (R (R Z4036 u8 8) u72 72) u120 120),Z560,Z560⟩,⟨(R u91 Z1383 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2430 u103 103),Z6520,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3186,(R Z7362 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z755,Z4688,Z755,Z755⟩,⟨Z1526,(R Z5747 u120 120),Z1526,Z1526⟩,⟨(R Z2644 u99 99),Z6777,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨(R Z3311 u120 120),(R (R Z7580 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z4819 u8 8) u72 72),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1651,Z5987,Z1651,Z1651⟩,⟨(R Z2803 u120 120),(R (R Z6933 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3620,(R Z7792 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3866,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1205,Z5072,Z1205,Z1205⟩,⟨Z2181,(R Z6316 u99 99),Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z7116,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,(R Z4174 u120 120),Z621,Z621⟩,⟨(R u27 Z1401 27),Z5436,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6616,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3236,Z7395,Z3236,Z3236⟩⟩,⟨⟨Z775,(R (R Z4751 u8 8) u72 72),Z775,Z775⟩,⟨Z1545,(R Z5772 u36 36),Z1545,Z1545⟩,⟨Z2675,(R Z6820 u99 99),Z2675,Z2675⟩,⟨Z3373,(R (R Z7611 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨Z995,(R (R (R Z4850 u8 8) u42 42) u72 72),Z995,Z995⟩,⟨(R (R Z1788 u33 33) u36 36),Z6041,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2845,(R (R Z6968 u21 21) u85 85),Z2845,Z2845⟩,⟨Z3666,Z7846,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1013 u18 18),(R (R Z4857 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z6050 u21 21) u85 85),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6977,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3877,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1214,Z5090,Z1214,Z1214⟩,⟨(R (R Z2221 u99 99) u108 108),Z6335,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7126,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,(R Z4240 u120 120),Z645,Z645⟩,⟨(R u91 Z1422 91),(R Z5454 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2453 44),Z6622,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3246,(R (R (R Z7414 u21 21) u85 85) u99 99),Z3246,Z3246⟩⟩,⟨⟨Z783,(R (R Z4756 u8 8) u72 72),Z783,Z783⟩,⟨Z1550,(R Z5778 u36 36),Z1550,Z1550⟩,⟨Z2683,Z6836,Z2683,Z2683⟩,⟨Z3382,(R (R Z7627 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1033,(R (R Z4876 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1902 101),Z6094,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2873,Z7013,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3982 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5141,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2317 101),(R (R Z6418 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),Z7172,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u46 Z686 46),Z4452,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R Z1494 u85 85),Z5569,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2519 121),Z6716,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3272,Z7443,Z3272,Z3272⟩⟩,⟨⟨Z809,(R (R Z4784 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1586 91),Z5851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),Z6880,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3508,Z7678,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u82 Z1139 82),(R (R Z4901 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1974 37),Z6236,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),(R Z7059 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4016 u8 8) u42 42) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z5189 u120 120),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2403,Z6476,Z2403,Z2403⟩,⟨(R u121 Z3149 121),(R Z7334 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z726,(R (R Z4608 u42 42) u120 120),Z726,Z726⟩,⟨Z1511,(R Z5716 u36 36),Z1511,Z1511⟩,⟨(R Z2588 u98 98),Z6743,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3290,Z7487,Z3290,Z3290⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4805 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1635,Z5957,Z1635,Z1635⟩,⟨(R Z2779 u38 38),Z6917,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3575,Z7731,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3837,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1193,(R Z5028 u42 42),Z1193,Z1193⟩,⟨(R u121 Z2100 121),Z6282,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),(R (R Z7099 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4046 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1389 91),Z5400,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6584 u99 99),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3202,(R Z7369 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z761,Z4724,Z761,Z761⟩,⟨Z1534,(R (R Z5753 u36 36) u42 42),Z1534,Z1534⟩,⟨Z2649,Z6790,Z2649,Z2649⟩,⟨Z3317,(R (R Z7587 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4827 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1656,Z6009,Z1656,Z1656⟩,⟨Z2808,Z6941,Z2808,Z2808⟩,⟨Z3639,Z7809,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3697,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u82 Z1018 82),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1879 37),Z6056,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2861,(R Z6983 u99 99),Z2861,Z2861⟩⟩,⟨⟨Z326,Z3882,Z326,Z326⟩,⟨(R Z1224 u8 8),Z5100,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),Z6339,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7141 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,(R Z4280 u42 42),Z666,Z666⟩,⟨(R u91 Z1426 91),Z5463,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2470,Z6689,Z2470,Z2470⟩,⟨Z3258,(R (R Z7420 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z790,(R (R Z4761 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1554 27),(R (R Z5784 u36 36) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2693,(R Z6853 u99 99),Z2693,Z2693⟩,⟨Z3388,(R (R Z7631 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1095,Z1095⟩,⟨(R u101 Z1935 101),Z6106,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2877,Z7028,Z2877,Z2877⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z3990 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5148 u36 36) u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2339 46),(R (R Z6434 u21 21) u85 85),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u57 Z3106 57),Z7299,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4532,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1499 u85 85),Z5596,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2537,(R Z6722 u99 99),Z2537,Z2537⟩,⟨Z3276,(R Z7459 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z816,(R (R Z4788 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z5857 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,Z6885,Z2753,Z2753⟩,⟨Z3536,Z7685,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3816,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6245,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2936 121),Z7067,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4024 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1371 27),(R Z5317 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2412,Z6486,Z2412,Z2412⟩,⟨(R u46 Z3166 46),Z7340,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z739,(R Z4620 u42 42),Z739,Z739⟩,⟨Z1515,(R Z5724 u42 42),Z1515,Z1515⟩,⟨Z2616,Z6767,Z2616,Z2616⟩,⟨Z3296,(R (R Z7570 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨(R u82 Z920 82),(R (R Z4810 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1643,Z5966,Z1643,Z1643⟩,⟨Z2796,(R Z6923 u99 99),Z2796,Z2796⟩,⟨Z3596,(R Z7774 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R Z1197 u85 85),Z5040,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,(R (R Z6298 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,⟨(R u91 Z1393 91),Z5405,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2440 44),(R Z6590 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3209 u110 110),Z7375,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z766,(R (R Z4738 u8 8) u72 72),Z766,Z766⟩,⟨Z1538,(R Z5761 u36 36),Z1538,Z1538⟩,⟨Z2656,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2656,Z2656⟩,⟨Z3339,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4836 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6014,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2817,Z6945,Z2817,Z2817⟩,⟨Z3645,Z7813,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1025,Z1025⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6068 u99 99),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2865,(R Z7001 u99 99),Z2865,Z2865⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3886,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1228,(R Z5111 u120 120),Z1228,Z1228⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),(R (R Z6401 u21 21) u85 85),(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨(R u44 Z3069 44),Z7149,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z671,Z4324,Z671,Z671⟩,⟨(R u91 Z1430 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2483 u108 108) u110 110),Z6696,(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3263,Z7426,Z3263,Z3263⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4765 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),(R (R Z5812 u42 42) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2698 u120 120),Z6859,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3446,(R Z7655 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3780,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1115,(R (R Z4889 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1960 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2882,Z7032,Z2882,Z2882⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4000 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5171,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6442 u21 21) u85 85),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u57 Z3118 57),(R (R Z7321 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4544,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1503,(R Z5659 u120 120),Z1503,Z1503⟩,⟨(R Z2563 u18 18),Z6728,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3280,Z7465,Z3280,Z3280⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4794 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,(R Z5871 u120 120),Z1620,Z1620⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,⟨Z3546,(R Z7700 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3824,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1170 u21 21),Z5005,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2048,(R Z6258 u99 99),Z2048,Z2048⟩,⟨(R u121 Z2941 121),(R Z7073 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4032 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z5375 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,(R Z6500 u99 99),Z2424,Z2424⟩,⟨(R u46 Z3175 46),Z7349,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z752,Z4676,Z752,Z752⟩,⟨Z1519,Z5736,Z1519,Z1519⟩,⟨Z2633,Z6774,Z2633,Z2633⟩,⟨Z3303,(R (R Z7576 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1648,Z5982,Z1648,Z1648⟩,⟨(R Z2800 u120 120),Z6929,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3614,(R Z7789 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,Z5056,Z1201,Z1201⟩,⟨(R u44 Z2172 44),Z6306,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2977 121),Z7113,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z608,(R Z4154 u42 42),Z608,Z608⟩,⟨(R u27 Z1398 27),Z5431,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,Z6610,Z2444,Z2444⟩,⟨Z3232,Z7392,Z3232,Z3232⟩⟩,⟨⟨Z772,(R (R Z4744 u8 8) u72 72),Z772,Z772⟩,⟨Z1542,(R Z5769 u36 36),Z1542,Z1542⟩,⟨Z2665,(R (R Z6815 u21 21) u85 85),Z2665,Z2665⟩,⟨Z3353,(R (R Z7608 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z982 91),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6030,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2827,(R (R Z6963 u21 21) u85 85),Z2827,Z2827⟩,⟨Z3661,Z7817,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1029 82),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1893 101),Z6084,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2869,(R Z7007 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3974 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1248 u72 72),Z5125,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6406 u21 21) u85 85),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3093,Z7167,Z3093,Z3093⟩⟩,⟨⟨Z679,Z4364,Z679,Z679⟩,⟨Z1470,Z5489,Z1470,Z1470⟩,⟨(R u57 Z2490 57),Z6708,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,(R Z7435 u99 99),Z3268,Z3268⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4775 u8 8) u42 42) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1572 27),(R Z5834 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),Z6876,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3469,(R Z7659 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R (R Z4895 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1970 37),Z6154,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2923 57),Z7036,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z4008 u8 8) u72 72),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5177,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2388,Z6450,Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R (R Z7328 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z711,(R (R Z4574 u36 36) u120 120),Z711,Z711⟩,⟨Z1507,(R Z5670 u36 36),Z1507,Z1507⟩,⟨Z2578,Z6736,Z2578,Z2578⟩,⟨Z3284,Z7482,Z3284,Z3284⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4799 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1628,Z5942,Z1628,Z1628⟩,⟨(R Z2774 u38 38),Z6897,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3566,(R Z7704 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3829,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1181,(R Z5018 u36 36),Z1181,Z1181⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6274,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2945 121),Z7079,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R (R Z4038 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z5379 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2432 u103 103),Z6524,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3188,(R Z7365 u99 99),Z3188,Z3188⟩⟩,⟨⟨Z757,(R Z4696 u120 120),Z757,Z757⟩,⟨Z1527,(R Z5748 u120 120),Z1527,Z1527⟩,⟨(R Z2645 u99 99),(R (R Z6780 u21 21) u85 85),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨(R Z3312 u120 120),(R (R Z7583 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1652,Z5988,Z1652,Z1652⟩,⟨Z2804,Z6934,Z2804,Z2804⟩,⟨Z3632,(R Z7793 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3868,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1206,Z5083,Z1206,Z1206⟩,⟨Z2209,Z6317,Z2209,Z2209⟩,⟨(R u121 Z2981 121),(R Z7119 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,(R Z4176 u120 120),Z640,Z640⟩,⟨(R u27 Z1402 27),Z5441,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2449 46),Z6617,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3239,Z7396,Z3239,Z3239⟩⟩,⟨⟨Z777,(R (R Z4752 u8 8) u72 72),Z777,Z777⟩,⟨Z1546,(R Z5774 u36 36),Z1546,Z1546⟩,⟨Z2676,Z6821,Z2676,Z2676⟩,⟨Z3375,(R (R Z7623 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z1007,(R (R Z4852 u8 8) u72 72),Z1007,Z1007⟩,⟨(R Z1791 u33 33),Z6042,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2847,(R (R Z6969 u21 21) u85 85),Z2847,Z2847⟩,⟨Z3668,Z7848,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1014,(R (R Z4858 u8 8) u72 72),Z1014,Z1014⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z6051 u21 21) u85 85),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6978,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3879,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1216,Z5091,Z1216,Z1216⟩,⟨(R u44 Z2229 44),Z6336,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7127,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4244,Z647,Z647⟩,⟨(R u91 Z1423 91),Z5457,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2454 44),Z6624,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3247,(R (R Z7415 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z784,(R (R Z4757 u8 8) u72 72),Z784,Z784⟩,⟨Z1551,(R (R Z5779 u36 36) u120 120),Z1551,Z1551⟩,⟨Z2687,(R Z6848 u99 99),Z2687,Z2687⟩,⟨Z3384,(R (R Z7628 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3752,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1034,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1034,Z1034⟩,⟨(R u101 Z1903 101),Z6096,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2874,Z7014,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z3984 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5144 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2320 101),(R (R Z6420 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3102 u108 108),(R (R Z7294 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4456 u120 120),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R Z1495 u85 85),Z5570,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3273,(R Z7453 u99 99),Z3273,Z3273⟩⟩,⟨⟨Z810,(R (R Z4785 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1590 91),Z5852,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z6881,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3509,Z7679,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3811,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1140 82),(R (R Z4902 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2011,(R (R Z6241 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u121 Z2933 121),Z7060,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4018 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1351 82),Z5190,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2404,Z6478,Z2404,Z2404⟩,⟨(R u121 Z3150 121),Z7335,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z728,(R Z4612 u42 42),Z728,Z728⟩,⟨Z1512,(R Z5718 u42 42),Z1512,Z1512⟩,⟨Z2594,Z6744,Z2594,Z2594⟩,⟨Z3291,Z7488,Z3291,Z3291⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4806 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1640,Z5958,Z1640,Z1640⟩,⟨Z2784,(R (R Z6919 u21 21) u85 85),Z2784,Z2784⟩,⟨Z3577,(R Z7771 u99 99),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3839,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,(R Z5032 u120 120),Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z6283,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4048 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1390 91),Z5401,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2437 46),(R Z6585 u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R Z3205 u110 110),Z7372,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z763,Z4726,Z763,Z763⟩,⟨Z1535,(R (R Z5754 u36 36) u42 42),Z1535,Z1535⟩,⟨Z2651,Z6792,Z2651,Z2651⟩,⟨Z3322,(R (R (R Z7597 u21 21) u85 85) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1657,Z6010,Z1657,Z1657⟩,⟨Z2811,Z6942,Z2811,Z2811⟩,⟨Z3641,Z7810,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1019 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1880 37),Z6058,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2862,Z6987,Z2862,Z2862⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨(R Z1225 u8 8),Z5104,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),Z6340,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7142 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4296,Z668,Z668⟩,⟨(R u91 Z1427 91),(R (R Z5464 u36 36) u42 42),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,Z6690,Z2471,Z2471⟩,⟨Z3259,(R (R Z7421 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z793,(R (R Z4762 u8 8) u72 72),Z793,Z793⟩,⟨(R u27 Z1558 27),(R Z5789 u42 42),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2694 u120 120),(R Z6854 u99 99),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3390,(R (R Z7632 u21 21) u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1109,(R (R Z4886 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1941 101),Z6109,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2878,Z7029,Z2878,Z2878⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z3992 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5153 u36 36) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2345 46),(R (R Z6436 u21 21) u85 85),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z3110 57),Z7303,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z699,Z4536,Z699,Z699⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,⟨Z3277,(R Z7460 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z819,(R (R (R Z4789 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨(R u91 Z1597 91),(R Z5863 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2755,Z6886,Z2755,Z2755⟩,⟨Z3539,Z7686,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z176,Z3817,Z176,Z176⟩,⟨Z1154,Z4972,Z1154,Z1154⟩,⟨(R (R Z2035 u8 8) u38 38),Z6250,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2937 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4026 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5320,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z6490,Z2414,Z2414⟩,⟨(R u46 Z3172 46),Z7341,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z747,(R Z4633 u120 120),Z747,Z747⟩,⟨Z1516,(R Z5728 u120 120),Z1516,Z1516⟩,⟨Z2618,Z6768,Z2618,Z2618⟩,⟨Z3297,(R (R Z7573 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z4811 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1644,Z5967,Z1644,Z1644⟩,⟨Z2797,Z6924,Z2797,Z2797⟩,⟨Z3602,(R Z7775 u99 99),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3858,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z5041,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6300 u21 21) u85 85),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2974 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4132,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1394,(R Z5408 u120 120),Z1394,Z1394⟩,⟨(R u44 Z2441 44),(R Z6592 u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3210 u110 110),Z7376,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z768,(R (R Z4740 u8 8) u72 72),Z768,Z768⟩,⟨Z1539,(R (R Z5764 u36 36) u120 120),Z1539,Z1539⟩,⟨Z2658,(R (R Z6810 u21 21) u85 85),Z2658,Z2658⟩,⟨Z3341,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4838 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6016,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2819,(R (R Z6959 u21 21) u85 85),Z2819,Z2819⟩,⟨Z3647,Z7814,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1026 82),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1890 101),Z6070,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2866,(R Z7004 u99 99),Z2866,Z2866⟩⟩,⟨⟨(R Z352 u103 103),Z3887,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨Z2276,(R (R Z6402 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u44 Z3072 44),Z7151,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z673,(R Z4336 u42 42),Z673,Z673⟩,⟨Z1446,(R Z5470 u36 36),Z1446,Z1446⟩,⟨(R (R Z2484 u108 108) u110 110),Z6700,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3264,Z7429,Z3264,Z3264⟩⟩,⟨⟨Z800,(R (R Z4766 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1566 27),(R (R Z5813 u42 42) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2699 u120 120),Z6860,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3456,(R Z7656 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1132 82),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1961 37),(R (R Z6120 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2884,Z7033,Z2884,Z2884⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4002 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),(R (R Z6444 u21 21) u85 85),(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨(R u121 Z3132 121),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z705,Z4548,Z705,Z705⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨Z2568,Z6729,Z2568,Z2568⟩,⟨Z3281,Z7466,Z3281,Z3281⟩⟩,⟨⟨Z826,(R (R (R Z4795 u8 8) u72 72) u120 120),Z826,Z826⟩,⟨Z1621,Z5872,Z1621,Z1621⟩,⟨Z2766,(R Z6892 u99 99),Z2766,Z2766⟩,⟨Z3550,(R Z7701 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3825,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1173,(R Z5013 u36 36),Z1173,Z1173⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z6260 u99 99),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2942 121),Z7074,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4033 u8 8) u72 72) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z5376 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z6514,Z2427,Z2427⟩,⟨(R u46 Z3178 46),Z7350,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z753,(R Z4680 u120 120),Z753,Z753⟩,⟨Z1520,Z5737,Z1520,Z1520⟩,⟨(R Z2641 u99 99),Z6775,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3306,(R (R Z7577 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R (R Z4817 u8 8) u42 42) u72 72),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1649,Z5985,Z1649,Z1649⟩,⟨(R Z2801 u120 120),Z6930,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3616,(R Z7790 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z293,Z3862,Z293,Z293⟩,⟨Z1202,Z5065,Z1202,Z1202⟩,⟨(R u44 Z2175 44),Z6308,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2978 121),Z7114,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4156 u42 42),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),Z5432,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u44 Z2446 44) 46),Z6612,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3233,Z7393,Z3233,Z3233⟩⟩,⟨⟨Z773,(R (R (R Z4747 u8 8) u72 72) u120 120),Z773,Z773⟩,⟨Z1543,(R (R Z5770 u36 36) u120 120),Z1543,Z1543⟩,⟨(R Z2668 u36 36),(R (R Z6816 u21 21) u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3359,(R (R Z7609 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z985,(R (R Z4847 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1786 u33 33) u36 36),Z6038,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2829,(R (R Z6966 u21 21) u85 85),Z2829,Z2829⟩,⟨Z3663,Z7843,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1030 82),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1898 101),Z6088,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2870,(R Z7008 u99 99),Z2870,Z2870⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3976 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1249 u120 120),Z5127,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2291 37),(R (R Z6408 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3096,Z7168,Z3096,Z3096⟩⟩,⟨⟨(R u46 Z680 46),(R Z4388 u42 42),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1476,Z5492,Z1476,Z1476⟩,⟨(R u57 Z2493 57),Z6712,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3269,Z7439,Z3269,Z3269⟩⟩,⟨⟨Z804,(R (R Z4776 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1580 91),Z5845,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),Z6877,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3470,Z7662,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1136,Z1136⟩,⟨(R u37 Z1971 37),Z6156,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2929 57),(R (R Z7055 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u82 Z1344 82),(R Z5183 u120 120),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2389,(R Z6460 u99 99),Z2389,Z2389⟩,⟨(R u121 Z3142 121),(R (R Z7329 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4578 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1508,(R Z5710 u36 36),Z1508,Z1508⟩,⟨(R u82 Z2580 82),Z6737,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3285,Z7483,Z3285,Z3285⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4801 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1629,Z5953,Z1629,Z1629⟩,⟨(R Z2776 u38 38),Z6898,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3568,Z7724,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1182,(R Z5021 u42 42),Z1182,Z1182⟩,⟨(R (R Z2086 u33 33) u42 42),Z6276,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨Z2946,(R (R Z7095 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z570,(R (R Z4040 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1385 91),(R Z5382 u42 42),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2433 u103 103),Z6526,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,(R Z7366 u99 99),Z3193,Z3193⟩⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨Z1528,(R Z5749 u120 120),Z1528,Z1528⟩,⟨(R Z2646 u99 99),Z6782,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨(R Z3314 u120 120),(R (R Z7584 u21 21) u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4823 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z5996 u99 99),Z1653,Z1653⟩,⟨(R Z2805 u120 120),Z6935,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3633,(R Z7794 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3873,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1208,(R Z5084 u120 120),Z1208,Z1208⟩,⟨(R (R Z2217 u99 99) u108 108),Z6319,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z7123,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,Z4178,Z642,Z642⟩,⟨(R u27 Z1403 27),Z5443,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2450 46),Z6618,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3240,Z7397,Z3240,Z3240⟩⟩,⟨⟨Z778,(R (R Z4753 u8 8) u72 72),Z778,Z778⟩,⟨Z1547,(R (R Z5775 u36 36) u120 120),Z1547,Z1547⟩,⟨Z2677,Z6824,Z2677,Z2677⟩,⟨Z3376,(R (R Z7624 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z1008,(R (R Z4853 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1863,Z6043,Z1863,Z1863⟩,⟨Z2850,(R (R Z6970 u21 21) u85 85),Z2850,Z2850⟩,⟨Z3670,Z7849,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3694,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1015 u18 18),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z6052 u21 21) u85 85),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2858 u103 103),Z6979,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z323 u8 8),Z3880,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1219,(R Z5093 u42 42),Z1219,Z1219⟩,⟨(R u44 Z2230 44),Z6337,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7137 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z648,Z4246,Z648,Z648⟩,⟨(R u91 Z1424 91),(R Z5460 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,Z6678,Z2455,Z2455⟩,⟨Z3251,(R (R Z7418 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z787,(R (R (R Z4758 u8 8) u36 36) u72 72),Z787,Z787⟩,⟨Z1552,(R Z5780 u36 36),Z1552,Z1552⟩,⟨Z2688,(R Z6851 u99 99),Z2688,Z2688⟩,⟨Z3385,(R (R Z7629 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3753,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1035,(R (R Z4882 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R u101 Z1904 101) u103 103),Z6098,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2875,Z7015,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z3986 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5145,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6430 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3103 u108 108),Z7296,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u46 Z691 46),Z4460,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u121 Z2525 121),Z6719,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3274,(R Z7457 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z813,(R (R Z4786 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1591 91),(R Z5853 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),Z6882,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3510,Z7680,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3813,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,(R (R Z4903 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6242 u21 21) u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z7064,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4020 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5211,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2406,Z6480,Z2406,Z2406⟩,⟨Z3155,Z7338,Z3155,Z3155⟩⟩,⟨⟨Z729,(R Z4614 u42 42),Z729,Z729⟩,⟨Z1513,(R (R Z5721 u42 42) u120 120),Z1513,Z1513⟩,⟨Z2600,Z6745,Z2600,Z2600⟩,⟨Z3293,(R (R Z7567 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z4807 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1641,Z5959,Z1641,Z1641⟩,⟨Z2786,Z6920,Z2786,Z2786⟩,⟨Z3579,(R Z7772 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3840,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),(R Z5038 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),Z6292,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7103 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4050,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1391 91),Z5403,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2438 46),(R Z6587 u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3207 u110 110),Z7373,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z764,(R (R Z4735 u8 8) u72 72),Z764,Z764⟩,⟨Z1536,(R (R (R Z5757 u36 36) u42 42) u120 120),Z1536,Z1536⟩,⟨Z2652,(R (R Z6806 u21 21) u85 85),Z2652,Z2652⟩,⟨Z3326,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4831 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1658,Z6011,Z1658,Z1658⟩,⟨Z2813,Z6943,Z2813,Z2813⟩,⟨Z3642,Z7811,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1021,Z1021⟩,⟨(R u37 Z1881 37),Z6060,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2863,Z6988,Z2863,Z2863⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3884,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1226 u8 8),(R Z5106 u42 42),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),Z6344,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7143 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,(R Z4300 u120 120),Z669,Z669⟩,⟨(R u91 Z1428 91),(R Z5466 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2481,Z6691,Z2481,Z2481⟩,⟨Z3260,(R (R Z7422 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z796,(R (R Z4763 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1560 27),(R Z5793 u42 42),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2695 u120 120),(R Z6855 u99 99),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3441,Z7638,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1110,(R (R Z4887 u8 8) u72 72),Z1110,Z1110⟩,⟨(R (R Z1957 u98 98) u110 110),Z6111,(R (R Z1957 u98 98) u110 110),(R (R Z1957 u98 98) u110 110)⟩,⟨Z2879,Z7030,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z3996 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),(R (R Z6438 u21 21) u85 85),(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨(R u57 Z3112 57),Z7304,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z700,(R Z4540 u120 120),Z700,Z700⟩,⟨Z1501,(R (R Z5613 u36 36) u120 120),Z1501,Z1501⟩,⟨(R u34 Z2553 34),Z6726,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3278,Z7463,Z3278,Z3278⟩⟩,⟨⟨Z822,(R (R Z4792 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1598 91),(R Z5869 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,(R (R Z6888 u21 21) u85 85),Z2758,Z2758⟩,⟨Z3540,Z7687,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z177,Z3820,Z177,Z177⟩,⟨Z1158,Z4984,Z1158,Z1158⟩,⟨(R (R Z2036 u8 8) u36 36),Z6252,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2939 121),Z7070,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4028 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6497 u99 99),Z2415,Z2415⟩,⟨Z3173,(R Z7344 u99 99),Z3173,Z3173⟩⟩,⟨⟨Z750,Z4662,Z750,Z750⟩,⟨Z1517,(R Z5734 u120 120),Z1517,Z1517⟩,⟨Z2621,(R Z6770 u99 99),Z2621,Z2621⟩,⟨Z3300,(R (R Z7574 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨(R u82 Z924 82),(R (R Z4812 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1646,(R (R Z5977 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2798,Z6927,Z2798,Z2798⟩,⟨Z3603,(R Z7787 u99 99),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3859,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1199,(R Z5053 u120 120),Z1199,Z1199⟩,⟨Z2170,Z6301,Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R Z7109 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4144,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1395 27),Z5409,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),(R Z6594 u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨Z770,(R (R (R Z4741 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨Z1540,(R Z5765 u36 36),Z1540,Z1540⟩,⟨Z2660,(R (R Z6813 u21 21) u85 85),Z2660,Z2660⟩,⟨Z3351,(R (R (R Z7604 u21 21) u85 85) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6018,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2821,(R (R Z6960 u21 21) u85 85),Z2821,Z2821⟩,⟨Z3649,Z7815,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1027 82),(R (R (R Z4868 u8 8) u42 42) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1891 101),Z6072,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2867,(R Z7005 u99 99),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z417 1),Z3888,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,Z5116,Z1232,Z1232⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6403 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3074,Z7163,Z3074,Z3074⟩⟩,⟨⟨Z674,Z4348,Z674,Z674⟩,⟨Z1447,(R Z5472 u36 36),Z1447,Z1447⟩,⟨(R Z2485 u110 110),Z6702,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3265,Z7430,Z3265,Z3265⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4767 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5816 u42 42),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,Z6874,Z2700,Z2700⟩,⟨Z3463,(R Z7657 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1133 82),(R (R Z4891 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z1962 37),Z6126,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2885,Z7034,Z2885,Z2885⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4004 u8 8) u72 72),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),(R (R Z6446 u21 21) u85 85),(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨(R u121 Z3136 121),(R (R Z7324 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4550,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1505,(R Z5665 u36 36),Z1505,Z1505⟩,⟨(R u82 Z2571 82),Z6730,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3282,Z7467,Z3282,Z3282⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4796 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,Z5878,Z1622,Z1622⟩,⟨Z2768,Z6893,Z2768,Z2768⟩,⟨Z3551,(R Z7702 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3826,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1174 u21 21),(R Z5014 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6261,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2943 121),Z7077,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R Z5377 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2429 u103 103),Z6518,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3180,Z7351,Z3180,Z3180⟩⟩,⟨⟨Z754,Z4684,Z754,Z754⟩,⟨Z1524,(R Z5739 u120 120),Z1524,Z1524⟩,⟨Z2642,Z6776,Z2642,Z2642⟩,⟨Z3309,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3309,Z3309⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R Z4818 u8 8) u72 72),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1650,Z5986,Z1650,Z1650⟩,⟨(R Z2802 u120 120),Z6931,(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3619,(R Z7791 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3864,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1203,Z5066,Z1203,Z1203⟩,⟨(R u44 Z2179 44),(R Z6313 u99 99),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2979 121),Z7115,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨(R u27 Z1400 27),(R Z5433 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6614,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3234,Z7394,Z3234,Z3234⟩⟩,⟨⟨Z774,(R (R Z4748 u8 8) u72 72),Z774,Z774⟩,⟨Z1544,(R Z5771 u36 36),Z1544,Z1544⟩,⟨(R Z2670 u36 36),(R (R Z6817 u21 21) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3372,(R (R Z7610 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z989,(R (R (R Z4849 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R (R Z1787 u33 33) u36 36),Z6040,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2830,(R (R Z6967 u21 21) u85 85),Z2830,Z2830⟩,⟨Z3665,Z7844,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3747,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1031 82),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1899 101),Z6090,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2871,Z7011,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3978 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5128 u36 36),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2313 101),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7170,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u46 Z681 46),Z4428,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1483,Z5506,Z1483,Z1483⟩,⟨(R u57 Z2499 57),Z6713,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3270,Z7440,Z3270,Z3270⟩⟩,⟨⟨Z806,(R (R Z4777 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1584 91),(R Z5848 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),Z6878,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3472,Z7664,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3791,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1137,Z1137⟩,⟨(R u37 Z1972 37),Z6157,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z7056,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u74 Z1345 74),Z5184,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2392,Z6464,Z2392,Z2392⟩,⟨(R u121 Z3143 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4592 u42 42),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1509,(R Z5711 u36 36),Z1509,Z1509⟩,⟨(R u82 Z2582 82),(R Z6739 u99 99),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3287,Z7485,Z3287,Z3287⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4802 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1631,Z5954,Z1631,Z1631⟩,⟨(R Z2777 u38 38),Z6899,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3570,Z7725,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3832,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,(R Z5022 u42 42),Z1183,Z1183⟩,⟨(R u121 Z2093 121),Z6280,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4042 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1387 91),(R Z5383 u42 42),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),(R Z6570 u99 99),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3195,(R Z7367 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z759,(R Z4712 u120 120),Z759,Z759⟩,⟨Z1529,Z5750,Z1529,Z1529⟩,⟨Z2647,Z6788,Z2647,Z2647⟩,⟨(R Z3315 u120 120),(R (R Z7585 u21 21) u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4824 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,Z5997,Z1654,Z1654⟩,⟨Z2806,(R Z6937 u99 99),Z2806,Z2806⟩,⟨Z3635,(R Z7795 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1210,Z5085,Z1210,Z1210⟩,⟨(R Z2219 u108 108),Z6332,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2999,Z7124,Z2999,Z2999⟩⟩,⟨⟨Z643,Z4186,Z643,Z643⟩,⟨(R u27 Z1404 27),(R Z5444 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2451 46),Z6619,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3241,(R (R Z7411 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z780,(R (R Z4754 u8 8) u72 72),Z780,Z780⟩,⟨Z1548,(R Z5776 u36 36),Z1548,Z1548⟩,⟨Z2681,Z6827,Z2681,Z2681⟩,⟨Z3378,(R (R Z7625 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z1011 u18 18),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),Z6044,(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6973 u99 99),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z3689,Z7850,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36752 ok36752)
