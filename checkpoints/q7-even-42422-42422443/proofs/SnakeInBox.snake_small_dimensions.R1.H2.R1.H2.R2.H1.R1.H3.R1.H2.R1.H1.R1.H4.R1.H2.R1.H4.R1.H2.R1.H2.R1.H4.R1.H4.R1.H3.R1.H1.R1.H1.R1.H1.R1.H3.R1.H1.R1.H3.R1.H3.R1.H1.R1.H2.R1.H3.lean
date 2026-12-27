import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s14965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 127558247841886) (lf 90119) (lf 90119)) (lf 17114325179) (lf 17114816699) (lf 13959299123)) (node (node (lf 14429659287) (lf 9445723872015111913552) (lf 14429659287) (lf 14429659287)) (lf 121510330785989) (lf 3244303) (lf 693629112224530440)) (node (lf 55528088969251) (lf 794705) (lf 3244397) (lf 882782497342308364)) (node (lf 1482931) (lf 8255266859) (lf 1144019870012129344) (lf 8560280120191559106574))) (node (node (node (lf 13221798021) (lf 9445615755937240875034) (lf 13221798021) (lf 13221798021)) (lf 178127595151426) (lf 2089087) (lf 114354578415658)) (node (lf 85232590831888008332066826) (lf 8120967253) (lf 3195179) (lf 1071931485487185928)) (node (lf 15503515811) (lf 59930430971973) (lf 1008911876090257472) (lf 8560181039900245147660)) (node (lf 1515671) (lf 69826572574827) (lf 1117010368754810966) (lf 11006197796))) (node (node (node (lf 13490004103) (lf 1044943972181000234) (lf 13490004103) (lf 13490004103)) (lf 8560226109437932765320) (lf 70926889590849) (lf 76974940848136)) (node (lf 6241624093) (lf 123709890928797) (lf 3293509) (lf 7231763265011608305676)) (node (lf 10994520702000933650442) (lf 134706081079461) (lf 756690506821730332) (lf 90169483231246)) (node (lf 12416524441) (lf 70926084153425) (lf 12013600776) (lf 17180917802))) (node (node (node (lf 1215988393071165446) (lf 8560226106682844512324) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1712209) (lf 3195139) (lf 8707502788712033533960)) (node (lf 52228882915343) (lf 53332690051153) (lf 3342673) (lf 122055186694156)) (node (lf 11142328850567594819598) (lf 62129454243881) (lf 900822190659158046) (lf 8707601871202370748430)) (node (lf 11658900736126696718364) (lf 16443547861) (lf 1071933685114978316) (lf 130855037943876)))) (node (node (node (node (lf 286739) (lf 129757942218856) (lf 286739) (lf 286739)) (lf 4362575929) (lf 68727329366109) (lf 14765416540)) (node (node (lf 1253401) (lf 9445732885811436437596) (lf 1253401) (lf 1253401)) (lf 134155184283844) (lf 3490067) (lf 8191047997842755108872)) (node (lf 125905424130211) (lf 1153045214564942032) (lf 3391859) (lf 1044912086343565324)) (node (lf 1482805) (lf 1639371844329750628) (lf 9371954891426951331886) (lf 8781650056275731136526))) (node (node (node (lf 4764803079) (lf 8781650062872800903194) (lf 4764803079) (lf 4764803079)) (lf 1630279) (lf 141304358887615) (lf 990895278289027123)) (node (lf 86871888846994) (lf 6241869907) (lf 3391797) (lf 8191237149027105013768)) (node (lf 22542605918217) (lf 59930162274341) (lf 1008900884732313624) (lf 8191345237617185357836)) (node (lf 1564839) (lf 69826438324271) (lf 125357748256868) (lf 120957285662756))) (node (node (node (lf 7379454317793297612932) (lf 1062970465587003434) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876635) (lf 70926084087873) (lf 8190984947447971807240)) (node (lf 121508719730843) (lf 123160135106716) (lf 3293511) (lf 8190993956846249820172)) (node (lf 12684992677) (lf 9003074085041038983332) (lf 864785696924631068) (lf 108861181181966)) (node (lf 67624059232299) (lf 2056437) (lf 76969236840460) (lf 120958896275516))) (node (node (node (lf 1171593) (lf 8117504250012521594950) (lf 1171593) (lf 1171593)) (lf 184725470445649) (lf 3178761) (lf 90169080578056)) (node (lf 999886538786652302) (lf 8657838175) (lf 3293533) (lf 140746884644876)) (node (lf 1071961176664227982) (lf 66527500738601) (lf 1008916278968844328) (lf 7305757407988951777294)) (node (lf 139101174472861) (lf 974951) (lf 9530433550) (lf 127556637229126)))) (node (node (node (node (lf 1335429) (lf 882790193923702810) (lf 1335429) (lf 1335429)) (lf 12953559225) (lf 141304224768221) (lf 15838576691)) (node (node (lf 10268885128) (lf 8781695136252470034526) (lf 10268885128) (lf 10268885128)) (lf 1108003719927611542) (lf 3178785) (lf 7305649318299359805448)) (node (lf 8412526040113757855906) (lf 6913040483) (lf 3408249) (lf 8560136003903971360780)) (node (lf 1098979476296319140) (lf 139104127590573) (lf 1008911877164236864) (lf 103364428267546))) (node (node (node (lf 10134560903) (lf 8781641061171104284708) (lf 10134560903) (lf 10134560903)) (lf 15503909063) (lf 9445881521099734106302) (lf 1071971067906097203)) (node (lf 1286173) (lf 8255168603) (lf 3522875) (lf 8560280116893024223240)) (node (lf 10920940896786378440712) (lf 130307497681061) (lf 963880281621315608) (lf 9445723834631716569100)) (node (lf 8120639541) (lf 139654017630382) (lf 136352864600176) (lf 13153894442))) (node (node (node (lf 352267) (lf 8560172059089269456956) (lf 352267) (lf 352267)) (lf 1958097) (lf 141304359002305) (lf 5682236760618164142088)) (node (lf 120958896808076) (lf 53332690001951) (lf 3260747) (lf 84671790792716)) (node (lf 15906349229) (lf 108203214782563847118798886) (lf 1117002669220626460) (lf 127552879132686)) (node (lf 35738222026805) (lf 2056419) (lf 891789696731340812) (lf 130854501072956))) (node (node (node (lf 1712265) (lf 8560289158177139441734) (lf 1712265) (lf 1712265)) (lf 5704933395) (lf 3178765) (lf 108860778528776)) (node (lf 1297089473536049180) (lf 8657838175) (lf 3244383) (lf 8559982881516640485388)) (node (lf 1417385) (lf 136904835899561) (lf 1117002670025932840) (lf 8560172033800502018062)) (node (lf 4362592303) (lf 2023639) (lf 12013748250) (lf 122059750096976)))) (node (node (node (node (lf 11074084997) (lf 7231970438291049119770) (lf 11074084997) (lf 11074084997)) (lf 565315) (lf 141304224522429) (lf 15973376110)) (node (lf 12349284488) (lf 5839167513) (lf 3227941) (lf 882780298319052808)) (node (lf 3154452519) (lf 1876069) (lf 3391869) (lf 8191237151226128269324)) (node (lf 93696104730989123072213014) (lf 16913375404) (lf 1008922878186094676) (lf 122056126218266))) (node (node (node (lf 1122313) (lf 1044938474622779434) (lf 1122313) (lf 1122313)) (lf 128106595147913) (lf 2105473) (lf 1071984262045827123)) (node (lf 33537051025421) (lf 12839366271999406669852) (lf 3547567) (lf 8781650052977196253192)) (node (lf 11342749833) (lf 134705812644037) (lf 1135017067461705752) (lf 8781695091172493295628)) (node (lf 12416622761) (lf 62129856913489) (lf 9298276029010826690656) (lf 14898937898))) (node (node (node (lf 147336437276682) (lf 8117459212916736180292) (lf 147336437276682) (lf 147336437276682)) (lf 1630351) (lf 1157564759124410560) (lf 7305550239107557474312)) (node (lf 2080563215) (lf 17114603743) (lf 3211601) (lf 107761535320076)) (node (lf 130304812884109) (lf 9076870067985174806694) (lf 1116978477548830748) (lf 7674539167076483022862)) (node (lf 35738221977629) (lf 16712114405) (lf 999876089398845452) (lf 120959433146436))) (node (node (node (lf 2080579607) (lf 9445777909713082318918) (lf 2080579607) (lf 2080579607)) (lf 117661972979858) (lf 3293453) (lf 127552476479496)) (node (lf 2885984291) (lf 70925010313297) (lf 3514795) (lf 8117306059743079727116)) (node (lf 434227) (lf 1117020815994978472) (lf 864793394579767354) (lf 8191246159524894654478)) (node (lf 12953575599) (lf 1153058410315284664) (lf 12616958003) (lf 122060555403356))))) (node (node (node (node (node (lf 155655) (lf 129757271130206) (lf 155655) (lf 155655)) (lf 17114325167) (lf 2072701) (lf 13960110160)) (node (node (lf 14429642899) (lf 9445732879214366670928) (lf 14429642899) (lf 14429642899)) (lf 134705007206597) (lf 3260687) (lf 6936669400828223897608)) (node (lf 55528894308389) (lf 1056865) (lf 3309933) (lf 891789696731267084)) (node (lf 1532083) (lf 1941613) (lf 116561655726164) (lf 8707854072781503954958))) (node (node (node (lf 1105927) (lf 8191246166121964421146) (lf 1105927) (lf 1105927)) (lf 116561655931012) (lf 70927023726687) (lf 120952453488682)) (node (lf 85232590957989897477251082) (lf 6510256153) (lf 3309867) (lf 7305757404690416893960)) (node (lf 15503581351) (lf 59930430971941) (lf 1144037459110920203) (lf 8707754992490189996044)) (node (lf 1564851) (lf 62129856929839) (lf 1035951073020133472) (lf 107763145932836))) (node (node (node (lf 13490004101) (lf 990906273405468714) (lf 13490004101) (lf 13490004101)) (lf 1044945627757707400) (lf 70926889525345) (lf 630578717441228808)) (node (lf 51131384569869) (lf 139103322218653) (lf 3342661) (lf 7305550241306580729868)) (node (lf 10994736874783047434250) (lf 130307497435301) (lf 9150341751067296202780) (lf 9529802766)) (node (lf 16711622825) (lf 958515) (lf 1071931485487259656) (lf 107764756545596))) (node (node (node (lf 1215997189164187654) (lf 8781587035567761784900) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 184725470445649) (lf 3318163) (lf 8781289765007005958152)) (node (lf 52228882882575) (lf 70925010329693) (lf 3178845) (lf 127552744914956)) (node (lf 16040452263) (lf 66527500754985) (lf 1008916278297755678) (lf 8781388847497343172622)) (node (lf 106115557187765) (lf 16443416757) (lf 1153019920293822476) (lf 114362497499206)))) (node (node (node (node (lf 548883) (lf 130857453863016) (lf 548883) (lf 548883)) (lf 8657575997) (lf 68726792364093) (lf 14899634270)) (node (node (lf 1677910025) (lf 8707908158857985982556) (lf 1677910025) (lf 1677910025)) (lf 1761367) (lf 3162395) (lf 8781343808202534502408)) (node (lf 125905424130181) (lf 123709958095056) (lf 3506547) (lf 1062926485121482764)) (node (lf 93091568025198314593337380) (lf 1639378441600868458) (lf 1008916279774150708) (lf 8781695092272004923406))) (node (node (node (lf 1543626759) (lf 8781695098869074690074) (lf 1543626759) (lf 1543626759)) (lf 1468229559387742274) (lf 141304358756543) (lf 1071960072789655603)) (node (lf 102265185861787) (lf 8255152219) (lf 3359031) (lf 8781532959386884407304)) (node (lf 31338833158153) (lf 64328208785445) (lf 94568201453592) (lf 8560280119092047478796)) (node (lf 1564823) (lf 13503584177088541573222) (lf 1117018065336205412) (lf 129753378816036))) (node (node (node (lf 106507) (lf 1071978764487606314) (lf 106507) (lf 106507)) (lf 1486246157188874250) (lf 116061638510497148122693696) (lf 8707493781512778776584)) (node (lf 121508719730829) (lf 1135030266232471708) (lf 3342663) (lf 8559928838321111941132)) (node (lf 11611185293) (lf 1892455) (lf 900818891990007836) (lf 114358739402766)) (node (lf 94905178124558541550665754) (lf 2007267) (lf 98415686270988) (lf 122058407919676))) (node (node (node (lf 1712271) (lf 8560226107782356140102) (lf 1712271) (lf 1712271)) (lf 184725470445649) (lf 3211529) (lf 9127149576)) (node (lf 999903581552459918) (lf 794719) (lf 3342685) (lf 6936669403027247153164)) (node (lf 12953444521) (lf 66528037642281) (lf 1026930677478359080) (lf 8560136005003482988558)) (node (lf 9298023808194401697964) (lf 2040055) (lf 16577052686) (lf 129755660517446)))) (node (node (node (node (lf 1204359) (lf 891797393312661530) (lf 1204359) (lf 1204359)) (lf 17248559293) (lf 139105067180253) (lf 15839158380)) (node (lf 12349284502) (lf 1108007568553853078) (lf 3277089) (lf 8117306057544056471560)) (node (lf 8412490009117514285188) (lf 15504023779) (lf 3449251) (lf 8781496932788888633356)) (node (lf 1098981675319574692) (lf 16913375460) (lf 9150593972437638709312) (lf 107762474844186))) (node (node (node (lf 11208302727) (lf 8781650068370359042084) (lf 11208302727) (lf 11208302727)) (lf 1035945575462789254) (lf 9445881521099733975230) (lf 1071977665580089436)) (node (lf 1946378253) (lf 6376087579) (lf 3195197) (lf 8707854069482969071624)) (node (lf 11342766245) (lf 125909316706469) (lf 1008916277895102488) (lf 8560289126291302236172)) (node (lf 4362543145) (lf 62129856946281) (lf 1117015860944175200) (lf 13288128554))) (node (node (node (lf 1155085) (lf 8117459208518689669180) (lf 1155085) (lf 1155085)) (lf 1712271) (lf 141304224751841) (lf 639585916695986184)) (node (lf 1302559) (lf 12913153249393756520478) (lf 3293515) (lf 90169349013516)) (node (lf 15906218125) (lf 9076870068535266394310) (lf 1144024266984898588) (lf 129751902421006)) (node (lf 35738222026781) (lf 9224480056518695862450) (lf 891811141905858572) (lf 140750105870396))) (node (node (node (lf 114358739894408) (lf 8781650087062056714310) (lf 114358739894408) (lf 114358739894408)) (lf 14430150867) (lf 3195149) (lf 114358336749576)) (node (lf 1297089473536049176) (lf 6510321745) (lf 3277151) (lf 738667307521572876)) (node (lf 1581229) (lf 1117020816129425576) (lf 837768498280611892) (lf 8707745986390446866446)) (node (lf 4228341807) (lf 113643749955258445950943288) (lf 12013830180) (lf 127557308317776)))) (node (node (node (node (lf 13221568645) (lf 7305757414586021543962) (lf 13221568645) (lf 13221568645)) (lf 581699) (lf 139104664527069) (lf 90163376373796)) (node (lf 1269787) (lf 8120967255) (lf 3309861) (lf 891787497708011528)) (node (lf 6912548903) (lf 59930162520133) (lf 3416479) (lf 8560172032700990390284)) (node (lf 1515699) (lf 138554371768492) (lf 116561655234644) (lf 127553684439066))) (node (node (node (lf 145137145552902) (lf 891820483057057834) (lf 145137145552902) (lf 145137145552902)) (lf 128106595131529) (lf 70927023841393) (lf 1153049056546455603)) (node (lf 51129237069837) (lf 12839492374438441861148) (lf 3178821) (lf 8781713103371979554824)) (node (lf 15637749925) (lf 134705812644005) (lf 6862900449926877265948) (lf 8781713105571002810380)) (node (lf 12416622745) (lf 70926084202577) (lf 9372063005305799114848) (lf 15570108458))) (node (node (node (lf 11611119757) (lf 8560181070686570725444) (lf 11611119757) (lf 11611119757)) (lf 1958111) (lf 1157564759124213952) (lf 8117206978352254140424)) (node (lf 6375596055) (lf 15101321375) (lf 3244369) (lf 108861046964236)) (node (lf 1433647) (lf 1908841) (lf 837764099294576670) (lf 8559982882616152113166)) (node (lf 68723570810909) (lf 16712114357) (lf 999876091076919308) (lf 122058944790596))) (node (node (node (lf 5838659603) (lf 8781713137456840015942) (lf 5838659603) (lf 5838659603)) (lf 1744981) (lf 3326221) (lf 129751499767816)) (node (lf 11208532131) (lf 6510321745) (lf 3359079) (lf 8191093036038052151308)) (node (lf 483379) (lf 7449976939) (lf 109963646435386) (lf 8560181040999756775438)) (node (lf 12953575583) (lf 1121531563521933496) (lf 12617932860) (lf 127558113624156))))) (node (node (node (node (node (lf 286727) (lf 130856782774366) (lf 286727) (lf 286727)) (lf 17114325151) (lf 70926889492573) (lf 13959618640)) (node (node (lf 14429642887) (lf 8707863122861712195676) (lf 14429642887) (lf 14429642887)) (lf 120960574963908) (lf 3326223) (lf 7231817306008113594376)) (node (lf 1315106069458231330) (lf 8657838161) (lf 3285391) (lf 936825693676060684)) (node (lf 1466531) (lf 68727060930667) (lf 123158725492832) (lf 8781641049076476379150))) (node (node (node (lf 1006706695) (lf 8560181047596826542106) (lf 1006706695) (lf 1006706695)) (lf 125357748953220) (lf 141304358985951) (lf 891816085010481203)) (node (lf 85232590957988797898440714) (lf 8120967193) (lf 3408175) (lf 8781496930589865377800)) (node (lf 8486285992611741450374) (lf 57731139018789) (lf 1144037459110920259) (lf 8781541968785162420236)) (node (lf 1466535) (lf 62129856897071) (lf 123158725001312) (lf 108862657576996))) (node (node (node (lf 11342651529) (lf 999920069864292394) (lf 11342651529) (lf 11342651529)) (lf 1044949476249747592) (lf 70926889525313) (lf 7305541231908302716936)) (node (lf 103914386186381) (lf 139103053717661) (lf 3162439) (lf 7674485122781442850828)) (node (lf 10994736881380117200906) (lf 9003074085041039229092) (lf 810742501396086812) (lf 103363622961166)) (node (lf 1531963) (lf 1007667) (lf 806222408020246540) (lf 108864268189756))) (node (node (node (lf 1215997190170861578) (lf 8781650085962545086532) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 22549364817) (lf 3326211) (lf 9445372551661757775880)) (node (lf 52231030431759) (lf 6510338141) (lf 3195229) (lf 129751768203276)) (node (lf 16040583343) (lf 66528037642341) (lf 9371954882630858309662) (lf 1062927584633110542)) (node (lf 106115557138589) (lf 991351) (lf 9529876494) (lf 120959567364166)))) (node (node (node (node (lf 9518817198302440800262) (lf 130857722298476) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12953575613) (lf 114852675792889672658419804) (lf 15570231400)) (node (node (lf 3825410057) (lf 8781695135152958406748) (lf 3825410057) (lf 3825410057)) (lf 6376054855) (lf 3195163) (lf 9445426594857286320136)) (node (lf 125906229436549) (lf 1153045214564942032) (lf 3539315) (lf 1071933684510441484)) (node (lf 9002857885867424759972) (lf 1639378441399517284) (lf 109963243290676) (lf 90170288537626))) (node (node (node (lf 2617368583) (lf 9445777885523826507802) (lf 2617368583) (lf 2617368583)) (lf 1468220762288046086) (lf 140203773386943) (lf 936857586157355078)) (node (lf 102265051635858) (lf 6241869851) (lf 3408183) (lf 8707754990291166740488)) (node (lf 57727112224777) (lf 128108474425541) (lf 900818891721572376) (lf 8707854071681992327180)) (node (lf 1368215) (lf 13503521126143666995246) (lf 126457259884646) (lf 130852890460196))) (node (node (node (lf 122891) (lf 1153049056546455594) (lf 122891) (lf 122891)) (lf 1712327) (lf 141304359002361) (lf 8781280757807751200776)) (node (lf 990895282651873420) (lf 138553499295900) (lf 3162443) (lf 8707502790911056789516)) (node (lf 15906218149) (lf 61029942616163) (lf 900822190524940316) (lf 120955809267726)) (node (lf 1126004373065261234) (lf 2007251) (lf 135799081615372) (lf 127555966140476))) (node (node (node (lf 1155209) (lf 8191345269503022563398) (lf 1155209) (lf 1155209)) (lf 184725470445649) (lf 3227913) (lf 103363220307976)) (node (lf 999903581552427150) (lf 70925010329681) (lf 3162463) (lf 8117261023746805940236)) (node (lf 1433769) (lf 136904835916005) (lf 1035937876733116456) (lf 7305793436785970806798)) (node (lf 9298023808194401697948) (lf 2089207) (lf 1071934784626606094) (lf 130855172161606)))) (node (node (node (node (lf 1335443) (lf 1044919782924959770) (lf 1335443) (lf 1335443)) (lf 17248559289) (lf 141304224653533) (lf 16577822828)) (node (lf 101165338640520) (lf 9076798001593970114710) (lf 3326241) (lf 8781388844198808289288)) (node (lf 8412526037914533249156) (lf 15369789603) (lf 3187075) (lf 7305793435686459179020)) (node (lf 516147) (lf 138554371768492) (lf 9298167925027583557696) (lf 114359544709146))) (node (node (node (lf 13355786375) (lf 882808885621522474) (lf 13355786375) (lf 13355786375)) (lf 128106595147973) (lf 9445881518900173848766) (lf 1153042459476590643)) (node (lf 4093878299) (lf 1810525) (lf 3309885) (lf 8560289124092278980616)) (node (lf 92919941079177) (lf 130307766132933) (lf 109961364242456) (lf 8707863078881247084556)) (node (lf 3825541145) (lf 62129856946257) (lf 1135030259722092640) (lf 13959299114))) (node (node (node (lf 147336437276682) (lf 8560181066288524214332) (lf 147336437276682) (lf 147336437276682)) (lf 1827015) (lf 141304224751809) (lf 6936615357632695353352)) (node (lf 2080595983) (lf 12913288357932669026334) (lf 3342667) (lf 9395585036)) (node (lf 103915460010125) (lf 9076870068535266394278) (lf 1035913683719208988) (lf 130851414065166)) (node (lf 33539064504349) (lf 8121131061) (lf 891789700019830796) (lf 108864805060676))) (node (node (node (lf 10109185075051814371347) (lf 9445732873716808532038) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 14295916691) (lf 3244301) (lf 120955406614536)) (node (lf 1297089473536032792) (lf 8657838173) (lf 3318163) (lf 7305649320498383061004)) (node (lf 1581225) (lf 1049465172316979368) (lf 864790096044884020) (lf 9445615749340171108366)) (node (lf 4228243487) (lf 1153058410315284712) (lf 417834) (lf 129756331606096)))) (node (node (node (node (lf 11074117765) (lf 8560136011600552755226) (lf 11074117765) (lf 11074117765)) (lf 1613893) (lf 139104127525053) (lf 1071946878650048548)) (node (lf 50031738740763) (lf 6510272537) (lf 3375401) (lf 990866690986557448)) (node (lf 6912598055) (lf 55531981545509) (lf 3383707) (lf 8781532961585907662860)) (node (lf 1564857) (lf 138554371768492) (lf 1117009269243183188) (lf 129752707727386))) (node (node (node (lf 145138219294726) (lf 936856480001851434) (lf 145138219294726) (lf 145138219294726)) (lf 1044949476249747652) (lf 70927023808625) (lf 1153052355081388083)) (node (lf 4093878285) (lf 12839492374438441811996) (lf 3195205) (lf 9445804897225986129928)) (node (lf 128104447385737) (lf 128108474179749) (lf 900812294920142876) (lf 9445804899425009385484)) (node (lf 16711622837) (lf 62129722695761) (lf 9372081019704308629600) (lf 15838576682))) (node (node (node (lf 94568470126724) (lf 8117504248913009967172) (lf 94568470126724) (lf 94568470126724)) (lf 1826959) (lf 1157563659344150720) (lf 8190993954647226564616)) (node (lf 4228112399) (lf 1843297) (lf 3260753) (lf 114358605185036)) (node (lf 61026049810447) (lf 57731273498665) (lf 109962706796574) (lf 7231862345302922264590)) (node (lf 11658630518499585720348) (lf 16980549861) (lf 1071933684510515212) (lf 127556503011396))) (node (node (node (lf 10268893331) (lf 8191345275000580702288) (lf 10268893331) (lf 10268893331)) (lf 51132995625029) (lf 3162383) (lf 130851011411976)) (node (lf 15235063971) (lf 8657838173) (lf 3178861) (lf 8781388846397831544844)) (node (lf 417827) (lf 7315742763) (lf 109964049088576) (lf 8117504219226196017166)) (node (lf 17114341567) (lf 17114833147) (lf 13154803780) (lf 129757136912476))))) (node (node (node (node (node (lf 548871) (lf 140752387571806) (lf 548871) (lf 548871)) (lf 1581121) (lf 70926889361469) (lf 14764703795)) (node (node (lf 7895918115861830975622) (lf 8781650099156684619868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 134155184283858) (lf 3391763) (lf 8117261021547782684680)) (node (lf 1315106070263537698) (lf 141302345490653) (lf 3309935) (lf 990868890009813004)) (node (lf 1466515) (lf 13429788193594314408036) (lf 123156845953120) (lf 8560289127390813863950))) (node (node (node (lf 1543577607) (lf 8191291202118238208026) (lf 1543577607) (lf 1543577607)) (lf 125358554259588) (lf 141304358887647) (lf 891816088298897468)) (node (lf 837756402579759250) (lf 6376104027) (lf 3440943) (lf 7674728314962298044424)) (node (lf 1384489) (lf 64328745918533) (lf 900805697581842456) (lf 8117504218126684389388)) (node (lf 1466519) (lf 69826572574767) (lf 1117015866312949856) (lf 114360215797796))) (node (node (node (lf 13490135177) (lf 1044956066809085994) (lf 13490135177) (lf 13490135177)) (lf 1044949476249731208) (lf 70926621089857) (lf 8117197971152999383048)) (node (lf 121506572230797) (lf 138553499295956) (lf 3227975) (lf 8117206980551277395980)) (node (lf 90068884532267569981440010) (lf 8707908163813707907236) (lf 837764099160358940) (lf 107761669537806)) (node (lf 33539064422427) (lf 111830139851395718072385586) (lf 12013633548) (lf 114361826410556))) (node (node (node (lf 1171597) (lf 8781713136357328388164) (lf 1171597) (lf 1171597)) (lf 22549495889) (lf 3383707) (lf 84671522357256)) (node (lf 855771350710796430) (lf 6510338129) (lf 3277149) (lf 130851279847436)) (node (lf 16040452239) (lf 62129454227497) (lf 954873083440300072) (lf 1071934784022069262)) (node (lf 139101174472885) (lf 1040503) (lf 12013649934) (lf 122059079008326)))) (node (node (node (node (lf 1204357) (lf 140753461313646) (lf 1204357) (lf 1204357)) (lf 17248559295) (lf 141304224768237) (lf 16577790056)) (node (node (lf 204809) (lf 8781713149551467921500) (lf 204809) (lf 204809)) (lf 1108007568553951382) (lf 3277083) (lf 6936714436824497684488)) (node (lf 6641602578041397330052) (lf 140752589668560) (lf 3252619) (lf 8117414146134136815628)) (node (lf 1098981675520925874) (lf 1639378441600868452) (lf 1008916280579457088) (lf 10335109146))) (node (node (node (lf 4764852231) (lf 8707854084876131860516) (lf 4764852231) (lf 4764852231)) (lf 1468229558381068294) (lf 9445881521099734106334) (lf 1071965570347876403)) (node (lf 102265185853586) (lf 6376087635) (lf 3424567) (lf 8117504215927661133832)) (node (lf 10920940896786378440740) (lf 130307497681093) (lf 864774698855563288) (lf 8781641047976964751372)) (node (lf 9076653869361316282518) (lf 17114718383) (lf 1117019164847833190) (lf 140748495257636))) (node (node (node (lf 221195) (lf 7305793462074738245692) (lf 221195) (lf 221195)) (lf 1827025) (lf 141304359002337) (lf 78074452492296)) (node (lf 990895282651873420) (lf 138553297895580) (lf 3195211) (lf 8781289767206029213708)) (node (lf 12684992653) (lf 61029942616135) (lf 109961632677916) (lf 122055320911886)) (node (lf 1126003273486450842) (lf 2023651) (lf 846775145632071692) (lf 129754989428796))) (node (node (node (lf 1712269) (lf 8560280150977884684358) (lf 1712269) (lf 1712269)) (lf 1712329) (lf 3326217) (lf 107761266884616)) (node (lf 1297089471254331416) (lf 6510338129) (lf 3211615) (lf 8191048000041778364428)) (node (lf 1581231) (lf 128108608659625) (lf 109962437984296) (lf 7674728318260832927758)) (node (lf 9298010295745849426076) (lf 2023655) (lf 10335182874) (lf 120960238452816)))) (node (node (node (node (lf 89070240841860) (lf 1153006175592464410) (lf 89070240841860) (lf 89070240841860)) (lf 1153027620231151800) (lf 141304224653501) (lf 15972810803)) (node (lf 101165338640520) (lf 6510272597) (lf 3195173) (lf 846751500763217928)) (node (lf 8412526040113757855876) (lf 15504007331) (lf 3219847) (lf 7674728317161321299980)) (node (lf 417831) (lf 15906668716) (lf 9371954901322555981888) (lf 120956614574106))) (node (node (node (lf 7305658333200028598407) (lf 891816085010481194) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 110514274869385) (lf 9408965512754617893054) (lf 1071978765091717214)) (node (lf 6241361947) (lf 12839492374438441861204) (lf 3350935) (lf 8707863076682223829000)) (node (lf 12416524453) (lf 130307766132901) (lf 1117002668952191000) (lf 8781650055176219508748)) (node (lf 12953526453) (lf 70926084202601) (lf 1144037459111051360) (lf 14764703786))) (node (node (node (lf 17985282058) (lf 8781541995173441486908) (lf 17985282058) (lf 17985282058)) (lf 1958087) (lf 141304224555201) (lf 7231763262812585050120)) (node (lf 6375596059) (lf 12913288357932668993566) (lf 3178833) (lf 103363488743436)) (node (lf 130303739076749) (lf 9076843046387410583718) (lf 9150620974244193681436) (lf 140747018862606)) (node (lf 68723570860085) (lf 16980582645) (lf 990890333708189708) (lf 114362363281476))) (node (node (node (lf 10403111059) (lf 8781695123058330501190) (lf 10403111059) (lf 10403111059)) (lf 14430134419) (lf 3260685) (lf 122054918258696)) (node (lf 1335331) (lf 794717) (lf 3342687) (lf 7674584201973245181964)) (node (lf 105564794618024) (lf 1117020816129196200) (lf 109963243782196) (lf 8117459183229922230286)) (node (lf 12953575611) (lf 9445854497302812360888) (lf 1466410) (lf 130855843250256)))) (node (node (node (node (lf 13221601413) (lf 8781532969282489057306) (lf 13221601413) (lf 13221601413)) (lf 178126521409602) (lf 9445872513900345000124) (lf 103358119960618)) (node (lf 85231410240267290920763402) (lf 8120885273) (lf 3162411) (lf 1062924286098227208)) (node (lf 15503532199) (lf 64328745951333) (lf 3309953) (lf 8117459182130410602508)) (node (lf 1515687) (lf 1957999) (lf 1008923977697722454) (lf 130852219371546))) (node (node (node (lf 145138219417609) (lf 1062957271447273514) (lf 145138219417609) (lf 145138219417609)) (lf 936859236700815496) (lf 70926889590897) (lf 5239505895649074839560)) (node (lf 6241361933) (lf 139103322218709) (lf 3227973) (lf 78074720927756)) (node (lf 15637749897) (lf 134706081079493) (lf 8486258964412544385052) (lf 84671925010446)) (node (lf 16711688377) (lf 70926084186193) (lf 9127223304) (lf 15972810794))) (node (node (node (lf 1171471) (lf 8191291225207982391364) (lf 1171471) (lf 1171471)) (lf 1958031) (lf 3162371) (lf 8559928836122088685576)) (node (lf 6375596047) (lf 6510338141) (lf 3293521) (lf 120955675049996)) (node (lf 61027123585039) (lf 66528037642343) (lf 1144008873956327454) (lf 7305649321597894688782)) (node (lf 11658900734477227950108) (lf 16980549813) (lf 1071955127001006092) (lf 129755526299716))) (node (node (node (lf 10268893319) (lf 8781641085360360095824) (lf 10268893319) (lf 10268893319)) (lf 6241820741) (lf 3211535) (lf 140746616209416)) (node (lf 1351717) (lf 8657838161) (lf 3195245) (lf 846753699786473484)) (node (lf 417811) (lf 7449960491) (lf 105564659908672) (lf 8191345238716696985614)) (node (lf 12819325087) (lf 16980598971) (lf 13289021510) (lf 130856648556636))))))
set_option maxRecDepth 524288 in
private def p14965 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22de28788b70441249e11084c10986126c2378105000a00f2144c245079907ce0f98288924b0df42434923805e0182490c48512250bae04782ea923f0df425649078476241a0ffc0ad03fe02a217ec40505fa0af21f2c1b107c924760ae889892370cbc19f83d29233121427548b582ba22ac44a88988963035428742eb804a0baa1e3c11100520a3445a41cb839612c41e3491786fe050a472c2ad01aa2394050413188ce12740984915912a0192175c0df05d6244c07784838926120a489c0df00c124461bd83a5071107fe0ff83fe921f0d0c47d490d825a227a485c08f0a2d22be45780589213055c00e805c92030f6c4804907866a22a2115c28d069e08aa457c8af0441063e08781130682063a482c28d045922ae1bf80f91155240e093803c88370cdc0a6813b073a0de4008841b082a24060de83f891ff005408948fd8686234a476c1bd031d238e09688ed11c600f247dc14d072d2386470805691f310541c944f588f211c4231889709e923de22f88f588e20162479c0210686089a200c201080210d2478c31306a9107e226841e91df057428648cd919a0162476c325044123ae262846891d30cd41cb48e7912e0182472c48f09060182464c0f902850d161f083449173238c11048b588d2131411648b186ce00f2455c15d0285147e13f821e8a37092415d4519869e08ba264c22f075a141c2644517804a00ea28ac28d09f1143e01280608a1b0094031450b880208040e643f381c20fcc284c00300c113e6017822c89eb018c00281428973012c45844b7809622d21f9c04f11710c461f48310828301440a0414580a2051210fc219043d051e02881468443086411043e587ca0fca04fc04f013d029602780a48147013c051422b843608aa117c21b045d028602780a080cb0134032418b82f2062a030c04d00c108b610d822c80b3012c02c43ff83060ffa258c4b90961119625b8464890b12dc24244ad8a2e12b2006c5170019125e28b849680eb13e403a44ed8a361422230c51b08c1134e28d851889a313d428f44b589ea12d2263c50f098d121e28a848688bf145422f44cf8a2a13b21e3c50d078d133628583c68497134412544ad899e092a244c4d30495121e266824a833312b40cc4075891201d2230c48700e90036230800c88cb1194006445f88be003244cc04d113122a600d82248a0b09dc464450187da14020e1c1c3115512ae1f784aa886f0fac454442f87da10ba21ac3ed086d10c61f6843087f70fac1fd43f787d60fda1fac3eb07e90f461f68434831f06040c7435787de0d5a1acc3ef06b10d4e1f7835286ab0fbc1aa429587e20a52147c3f1051d0a4e1f8829286e30dc41e844f38a0a13ca471c4bd08d5141e27a85068f230cb419c83d28dd70914112403382321baa018c03100650dd61a5837480ab012c02a4033806606ba375c03d007606d43c844fb89f604ba23dc4af071111be25b846e80ab015423d84b709c2099a17bc40b0575045e04782f701e9044601488da8023045c008811085d30ba41c6448d8a2e123205dc0bb0dd602dc38748e188d611ce28b847291a70084112449f91a6127a46fc0bd0dc1237623588db811e00ea376c0bd016a030437645098a120f1a46cc0d705d6023c07748d78572235627284d889ff13fc28b84d891a7145425d41cd83060732468c4e1092b12dc24a43ff87fe0732467c08f01e912ce28b84b285c70b8c15d48cd896e11ea249c5050925139628b84e485230fc4148488981820aea441c01f067a0892274c2ff04d9123e282848e85eb006c02442e9838213a20c2c187030a005a16fc2e905be0b9c179888885bf0ba444082df11050ba617482ff05ea21f2465c00f00b90c4608d83108a070bec13641c189ea140a04bc1c1012d2326041828e88670fb421948c781f2126223ec03b08fa145423448c5804a015c239851708d600ea26ac4d50495230e10c8265043e230625e84d8917f015c13288bd88f612dc27043f987d60fe2236c50f08d922ee28b84fe839705ec0e548b98566038405048b788fe12f628b84bc916b0864458c8b100a922ce10c80571163087c457c47b096e130a456c4ed0a2a135a289c3eb0386144a455c3eb06e20fda44ec3eb0a251e460978199113a1272288c3ed07fa10ba0dbc18103ce06dc1ef818e832706040c944a9830206dc0c740eb89521442074c0e9035603aa05dc79101761f2228ec3eb07b606f41fb44ab86260d5a254c51b0951119e23384ab0331144e1eb83f6831b06040c641918302064227dc4fb0a3a1272280c3fd0861049607d8124839f060c1ff81ce897f0fc40408273051d0f461f583d911550f2e1e8834486930fbc090831706a90d1e1a383cb0691026613f874c812302640d08090895f1404253c50f097d0f3600f8224851305840cc84a70a2612ba142c285079a0a22455c1c307f522a61ec83f4828701440a148a78a2a127a190c21906420882452c1b7042d139e28284e6914708641948220894704b401e446388c6128a450c2190442041c260849b89ea126a250c5170941225644a84a08933126402bc04b00ad227e014803c80c7013403144c58a2a131244ec51d0955226e24f851508e122660178062912f145423e448b8a2a122a44ac51708fd224e28184f508f1126608284750a1e12621a8c1090216005a188c31106a1) (q (ReplayFast.packedGroup 6 0x11cc2f742c9820e188430f805708f205e4459827b08e6136425a83cf02f616fc20181df0162099416e82c88b7f015c23984d9116609ec16382dd04c90f3e02b84790752041c46684b508c60f140cb8195078605ec0be8179070618a405e862303be077424d81410416058420684d30949041e0a88106859f263410f41078952041c035825f0b7e0e5c18c82cf073210543188639079d16fe1cb84f70632181c45742cf8c7622ba083c5f5059e097c2e180bd00ae041c23c861d0b7e186a2e1c17b02fa18ac30f837f11350b3e03582cf04be13dc10c804b0c0e23dc12c83990b86105c31a45c38c5e00a42e146358c0e016431a847908c6230231ac05908e61364133893d077618d2460c49b0c41181e05f86068c7b0c9422f463b817a02fc31443cf879e188231cc63b115918c631886390c7a0f04460463b87720eec31d48c1915a18c2261c0bf115d12a61d485e488f70884460899c820f016423c84b502f605e408381df0632100c1ca43cf8986126a18ac3cf062906c605b88e482ff057448a40eb836203aa03ac17f00e90c461ae831087b311ec11041e583ca12a214ec01f044506ee0dd829c83870f640e1414586fe0512456c61104cd126e1bf849a9137015c44d81448c232304110460188f20dfc4be45f982ba037c48a45f5866e23ea2dfc37f08c6126a083c10700ad126e0bd817d02890ea61d485bf059f0b3c0388600859f2334303849b059e17be26c8544859f11cc25e8059043e02f4059827b0bf217bc20e82ce893718440bd817d00ae11e4231896d0be9041e23c849b020d117e11088c112c50ea610c804d02fe05f4012845f08e2015a1d3c3a705a909ae15382e107460ea413588ad05a923de0bf817d11ed264600c899086430ef4190410782fa05e40834465843201340bf817d004a099c23284e092df007c02e48bd846e22a2261c46312dd00ee014803a859f0324167446f8a0622f44a840338976130c44b846f006526761708264933700944894999854e0aea4cbc3b504cd234e19e88d2932b11b426d893c932700a448244dd89ce137249fc01b046e088a376c93f12790ece1bd83b307110f961de82668317095412d835281d7062c07583e487ab020404940bb8dda02ea0c5c3d50315264609c8112931f080c1e84915922a22aa4c6c8c104d107ee4958268837b07ec10b418d837a0f6c0c644a987c612a24c5c417073113de20e8398890b121427b4989819605524c3c0c700b9055600e815500b926160178518930700ac06c806093030c4c1a9497f84ce118444f48eb8052227c475851892fb118c0a2482586fe20921a0c34106620f4a135c2e104d516ae0ae83f28487091c12682428ae7037c2b9450589b2135c26d84bd098a11b428282208a930ed4134448f8602023c2a443218b560c82244c33702af055c1cb40a5809e0df40e3824b0912123c23180a5001225b2490c8a30982118c0e0832901f20df4450896d071a06240e2840303dd132e28a802f1242132a4bdc2ad016e028217bc0c105ca0a9c17b4979817a01624bbc2ff04c925d611d88a891c70094471422f805208ba49bc3370729233613f88b289d70aec46684ea91cf019c37348b9882e0e520f9c307126d025e0f98144808b011404b482588460eaa023c0470121168600f82268b3f01b433d44dd89ba099223ec47d0a1d15d605980588adb040c0f04549804a0e761ce803a8a8b0c041324115802a0452148c0e10a1d0a3e065805c83b30a4412a828e8043008411341d583b207542a281d10a9107560ec81d303aa15d22b5c56b0ae20d7c2b64579829a0e622b9c02511ce00f22a3c0e1038e158229bc2e704c907662a3857303b215e2298c8b9007501fe3bd80e1104901f603f807d002d0fce012847d00c50a96245889707e50a7e24784dc8107020c00b429d87c6064214dc2a5053a14cc14d8536853b0a7c14e85a6854b167c29882a50b4116be173826a8b57230413343e587aa0f922aac3630aa915ae1b583610b5d0da6012803c86cf00c4024436586ca0d9c2d483690b610d9e1b3836b0b550d962b7857106ca15aa4b9c37b090d25c615384ac923f014448f42cb88ea11cc25384d9043e099413d82dd05951436017822e806700942868061007a00ec0fa8079006525be23c805692db0df40a2422d805208b2461c2f304fe230a217c3d1085e06741e483f892d7048c1aa4969835a0d5a4b3c2671282018a4b2c3fd08650b8e15382e28dd7008437549638772099a4b0c02912bf14641dc895d926a099a4adc14b00b9256621185b6840b081421a495788060e624aac15b11311f163e2866c858b007c0a983350589236e180839d11b5254e4a888bd12791f163e287c692a302fc02c47c58f8a253e1808111073b118413242c580ba089c162839c91cf239c234494d809603e447b494980ae11cc4a4894b89b209924a4c02908e211d4262846d00760a74116494785f6251606a8943927e09924a0c48509c124fe26b88970a1d24f617d826492730ef449c493b89ae098a49cc90d04ce118623784e0801b003423081988a0b14141174937882a0b1a375c3430dd5041607c8104926b131c26d4933917a0162498c8d5057924be1c484ff04cd24b6133892b917a015a282c35d113d0c5618a8313002e08cc12a85049253095425f449f893e228a26ac48509a9) (ReplayFast.packedGroup 6 0x50444985fa91bb23742f889470bcd23760c181870bce1bb4459c0d3015d224e0e3855a904b225c3d1c4d7127918a603385c30b8d06160e385fa8087031c05640418082010c0c24141819610740ac81408c43015c44986208c0b023c300c12d007d0006000800712e516fe23889508833030420c450584220fe227fc25904e201d427dc6010db512e6003897088b70c3c4ac4425807e081c4d1427180ea09643f142638382137c281422b86320a220e4c3b505f6102c314826280f70f64334407580ce01d436e807500d208ac3394075871e01a403a894f04e101d603484fb00ea253c4a9867b0cea053449b8415135619fa03ac1c900f6087403a85c3071f01a4195c94f0c810c76109838e85a70c641c941c98f4e01a44a7866880f701ec4a781c8851b10541ca41c980f608ac36e40d7860e0b1c22d8281084a0f4a03dc4ff00f601a43208069122e16fa03dc07b017301a4320407b80f613fc06b81c9017201a4138c92d03bb0ee433c41c980d224542df40d780d2190403486010cf502e60a8833503b901ee3d1828d00ea252436c407580ce1f5c03a86dd043615ac28240758fae0b4c27f87f500ea054420e8029104a237203ac7b50dba1f1c07c802904362494083894d12f202e445784b904e211e4238832b063a181423184c501ae08b40e4807b00e913fe034867289e304b447540098012051a20cc40b05790b4e169806b00d21e9c339832911461ed426084bb093e07042628911045d0b4e03587d6851b01a4337422b91c204420a2c22b098e106206bc0f90289028627f862080070a3406b82d3056602d427784f1091a131c00180a08c2b108c37445cd8c2a184c0d745cb8b9a172c0d748b1843e09fc36f489f816a1c42412c4bd060516c605f87f88193107406443b7876e20922b5c0bf0fdd0d8e2b585b10b5a0d8c2b747c988fe120444b84bd08da135c11088b104cd18ee05f87fc826f04dc09981ae8a130354284897a8607088418c8394807700ec03883028a0b15b425c430393320a8e02b8471112e170c3da861f0fee095c3f1802f1226267a001c003120900ee151803b1166226c28242f9817e1f22151c03b080e015c23a8477094e124c110831903be226c336866b0c3e19f41c984150cfe2454181820b01e2037c04cc25b0ced00ee01d863b0c9d00ee04c86730546026402b847508da11c426288b300760be43f1456d84fe1fba17cc7b50c3e095c3fb42a38e960266203809905460be41518449918619d217cc05708e6136423a84a704420c641c9841512ee19fa04cc2f9080e193c04c874500ae11d42538221063202f422488f90ead112602b8475094e088418c847309b20e5c0a68741056a1d541c98403089212d612b87488893015c23a84a7044211b423c84b5125a227c45f84490ad90be602b8475094e088418c847309b2101c0a881dd1172026413282a30cea0be433f4407880e26b6038898d0b861fd2203c98d0cf6226c20348ff91fe1452203c98d0ea50b8e20382e293570c1445f475981ae1d6245cc15111710dd618c83748c3f0dfc30f42a391660a8c46249a986b20dca4d3c31902f5269605985bf8b7e01624d1c12702ed268606f8922931b13ec03884fb00d2170c4c6899904ae1f8c265899f84b61fc24ccc5c30e9526362e1874b0fee24ec3da44d38696134a49dc37b0c3d0a5e14b84f8924b02f43e34915817a19b227dc4fb00d624521d2c899074a143248bc0bf0ce9245627d89150c9e19ac48b815d04a219f248bc37d09e904160968104922b13ec03584fb0c77093402b847508da023c08888c50e9113ee2e186730c76170c12c805708ea11b427d48ff898a11c247bc149002205dc109890091cb071c4b68009013d230610981769137023c46242a3854622fa31dc05300e517be0bc85ee8c73137c4cb44af865212ba31ac14902ed18c601a823288fb009423e462f87da0ec20f0c20703c118ae1df892c828712840a1462989b222ec311c37b076a0e2a310c37b076a0e2230fc15d09eb13d402b461d87fe142c22d4099813222ca1efc33b07be004230dc16508520ec21f4c099043d02560cf809487cf0f9c1f483aa819303241664607877e13a2300c3b512590b961728998899b0b9c45f407580ea13322f7c4bb0a3d0eb61bd83ac87b30ed41ec404f85e6013c28cc3b5127513b649a890488bb0144492441989b616ba1c7c41908b9082627f838e833313b41048198895f0884257838c89f704443f143d183fa0f42188c3110236023427d44d382b60ec2051c0b5038e028a167c27f05e60b3a01dc22d053200ea0bcc05102f1013e02784d28a0b09fc33a449f893e1292269c2ad12e50f6619483d88953228c25384db0a8912961be88c887b30dec1ec449b89b212f445186d2802b005408742b9855a02dc15c42d381ae0acc169440d816a02921e7c0c701550f1605e80f08787082c07843a9801e23fa164c3250f4d0ad61dd84e8817302e40e3860100b1077e0a881dd883a0e520cbc15109ed065607c891682fb00a4282417b8c2214da0bcc2a706fe121a0b0c0290a31028e15980d7014505060c0818303dd02b60c381830159041e254806b00ae05f423c84b508c6041c1e782b50752065c0ca817b07060b240a0849b02c2129426985c3078a0f0c0bd81790f8e02f40ef81dd041610322e1c0570b7f))) (q (ReplayFast.packedGroup 6 0x19d44b1822f0ffe095c3f240cf850a033c3eb40bb8176159a067c2a10ada02ee2cd836b0b39016e08580eb019e02ec1b18331066e062c0ea805a812b0934128898080b7042c07580cf01760d8c02d801906620cdc04a82570219025604a8356821b23c404ac095053502ee101801d06860cdc3ee803b0dc5016e20a833703620cdc198810b082a03ac05d810d057e104c1b183ef001e0cc419b81d504f2016c1a041d5846225a4149410d831610dc1b140bb858603ac20a841d0176043400e833707220f740ff81cf0f9a07540df820483ff003c0ff4205839e12dc21e41ff858610740ff420384a6105419b843701d60064085825f04ba09644c083630fe61fa433c85c5100103ae19b83430032090a067c415066e06c205dc0eb021a0064085833106860cdc1c8831905b202ec12b8251048102ee1fe801d001e10a42888205086a100420b841508a202bc1d080cf0176075429f885104061c4216cc24f0a99080e20a841707fa00740078205080202bc05d88ae81d7080c086810b06620cdc1c880ea8407096c0858331066e0e440c5842906c60b6428081fd040510a6226889d033a140216cc42b08a2105420b82d9066e1f3430e810d003a0e4406881d481d70ff400e800f01fe10a42eb8511040a10d42008439082e105422880af0742033c05d836301d510a62148451075e05da075c55103aa03ac2a5442987fa10a42198203840605da214c96504b610c2150c5710ace0a842b4435d86ba16a21d0c1a908520d5217cc2f907421c3a1d3c06b00e9070e0e1839486c316942b483610b450e8606086d683e30a9c02682fb074e25c41d183a100ca121416a41b3892209a2098c1f1023206cc09844418b6616d4220859081db06840ce80ec87130df41c445c784920e1a2e0c0c5029e25ba030c82500c116b62728957057515ce0a9805c8ab300a401e8361045d155e01a8239009106160ae818500c51556491894107c9024e03e80928a9f08ec46943f7842611621edc2190bdd06fe0df83f683ef085c0de81f7015502161ed88ec8107021404141d984e60762257c5110731119e205862285d709ec28742cd8196107416641f5825a15ca0ebc13b0021069e07c832906fa228c25788a10982075c2fb405b80b6068e03881f480b717040fa806b00b6119a059c8970961016e12781a7034603b42f3860b05d6016c05985f088cf01042e3806f0c0507d6020860280f307d403c84668a7b154429e836b0a9d10ce0fe8432826b006409a4553817e1f622a6c255048104d609a85408a8701a436581ad0ee1150607d8112869318c412b8348896f12dc44f86f0896f02cc05e881c887b153c2a685510aa610f425b453f8a86155429f835f0a8115561b585548a87150c2ac83610aad13be1da888c86bb15bc1ae85ac874f037c15382fb08fe13642778065074e140a2fdc38505c90286050899687eb00bc4af41b187ea10dc1eb8392816f031c0a988cb03fe0e62005c0d503620184005847f112e135c05b45f786fa25f20bcc21902f117ce17d893112790f2e24684a111c90f261e483ca8597139445d82ca896f1f4c41681c710990a5e25b8473052e252a28cc9730a31178e0508548873b00a41ce4297852e11c22a3c5470fa5175e22685108ba714dc4a08912862b006c18a45cf922625042d745cd803608dc01a80488b97053449b4297898a0a5a2e2c02909db0b9c2764561809a225c243800712250eb61da83ac8abb09a413d88d68ab70cf445e453b8476220a248c4d90922135a0a0c01f02810c5e13384610a2d01fe03f8870862b22f411b8035062a0c5a276c4ed04c9146e063815312dd14561738265126a1452287c3190b41142606880aa8923123444b8508891705644c54317917a0d1449f4155818a0552090c121062e0d5a1c6c0d51245070602c847908ee070427382cb8a360e320d6c069007502560d6809483df246c45e41eb8ff602fc37141a5882a0e620cac01d12b5061e4ae822e830b22540ca4183829a04ec19b80108303250448e4141866a08d411240e791a203c2021c8af00ae02c416540418c52010402185e6815b0ef449640438b86010a02dc183030e02ba021c5c700da010c02d80ad004a1702056c8970306061c459806080b7016c2f840438086135c49e86088087171c021805b80b602b42eb80cd89161e8a056c61300da02b205bc4e5009a0bec05b82ad0a0612b41c282ba815b18242e0809b81aa143c44b84d708fe1394012804d05f602dc15681b10a060aec00583850959016e0d181a70136039c0d2819b0b8e17342fb805b019626240a7896f0bfa24842f9405b830a03540c185fb016a14ec02d855a808318a40d281a30336069c0c18181028202b404d80e7134a17142e580d50bbe03340208151083a07bc0f580b1040e084c2f1830501e2124444b85d28083173c0e38040819b03540d1819b034e06942e5809b0306175c05b80cd038e173c0a8855c819b156c29d8151019901060c180410ac11576020855c8bbf0984039448b912e122c28440ad828218a405645d38346066c0d381a50b960194491815d0ba6095c2ef40ad8306061c2e385e70bee17c405680b1015e034c02c8471112e248c03285ff02ba095c30c41418bee18a40a9806d0b8223740a086090087010c2f841418346069c04d80e711ba060c2f3860901aa) (q (ReplayFast.packedGroup 6 0xa6429a412780da19f206cc0d50f3d02ee4a0838c811b253c130806d0cfa01d43274061883a0564181403d84c2049c0c2803d011a02ec11782a104b60c2c4a782b705f600bc17484cb00c21c6432485db0bb20364399813f047615a42c2813102e6163a174c82511310b46265825b0ddd0a8626582a0845f00f40468127030a08bc37388b50da908be37e82670de502ee01e8127030a02ec26582d08177049c0c286f9017600f2046c03d024e061404684cb0237096c39a408d8e5a1cec043c93d09ae225c48e870a807b049c0c286bf00d2049c0c2803d129e18fa01ec2e9010e049c0c2825f0079022e12d8648807b0bec13080750c9a177437e85e1005224f426c84d709b60e7425084c508da0234045822f007a046c04b870c85d3049c0c286c7129e01a43234087824e061417486cc80ef01dc04342e9929e01a4325422586fa089215bc32906810a5e48e87bc830b01b40c24203871a035414b4185856e0b7417d832b129e19a40c2866f06ae170410188b50a92136445d84670d2d080e2e082fb0406102c13cc0c104ca17cc26c827b0a1e0b2a112c40b003e0a74112827b06320ba420c420385f61a9434b837d04060cc43e982790f950d5e017800b06ae1a2c45a868086af00bc0058681005e002c17d837d04060cc4346868904f3109c49e827909ad0d4e4d0891905ed0cc6026821b054e13544d041858cd200bc19886bb030a1a7a198c4cb04b61ada195c94f05510c4620588888553019c32741cb8552072a184c0670e810ade15b893d09b212f44a78669114619ea169c38109590aee014839d045e00f41888220856f0aec15b854480f300bc4cb83b509ae259c44b807912450ade26c84bd129e228c359412785a6049c0368069056e1b2c19583090e710cae034806d05f31b2c49e84d7112e0caa15bc06900da241c46186c105f2241c034806d0d821c7449e84d7112e0ada195c91d0e11049e169812706550ade48e8700824f0adc0338331024e197c12d802f0ba61ad2198c153072e0c6403381b504b60d0419886a90996195a15bc2b7062f253c33c42b782a6230c18b801f066a089e4b78227072a02c413d82b6862f019c4a783170d55049e0a9839706320d041cc840300ce24f4198812709b225bc27280b104b60b943c343418c2224f2198c1530732019c49e81270e8d0c5e32b893d09ae225c48e869885a70b7403680690d8e00bc169872f0217151426b8897021504461808111062e09b2169c25f05a61b1a18bc19b08d10c26265825b0e650be6265825b0e310b764a7867485b3241c40542d38ba60b4612d87288487136c236821d0052240c12142bb929e1a4a15bc4030be50a96081858c8543096c37d4011803604e4008428f805e0a3a008c14d11e60d0c140839b0826004214bc3cb08fd010e16980428527225c4aa428f82ba0dfc264427f86320e5a13cc8a7098a2324269850c84df0a0c19c85a084cf24744a0899684c70a9426b4253854e0b8415d424988c618e2123c3ef0c5d08b60a7828e830f0b4411641278052135c26d811d08da096c1d783fd007a049c0c341b582a623a20c3c17708a210ca08ec029112e131403184d3045d01e60c3811d12fe0c5c0da8078848700e413084d909ae12f42628221045e08fc1ba40f9847e106a04bc0f906fa025c252423188c22672008c113002203f41f183d283230f8c0c8411f823e0dbc255420982ba0192102c3c109d107964b781e50b41080e20283bf040609ec131838b049209a446a82b684070efc2d083190412181a0ffc933056907c61b684aa83d70d94255836283cf037c0f84181830224f20eac0b50f3106fe1fe83d7083d06e61f583ed08b106ce06f88b6836301a433640cf87ae033a0c8c1b9032106860f388a48337225c26283a48317023c1f9416185f606ca097c8c30e6101e603c849d025d048e14b8058820f135c44b810700c9042e48e8706817702ec397410782ba1c1a05dc8b50e0d02562d684d880b70cdc371403380b609bc019405b806600641a18337048d00ce00e810b00b600cc04a80bb020e0cdc0c581228177042c04a803300b6007405d8107882e114c068853d05f202f406086de817702ec0838095003200741a183190dba1b643208221049a12ec36d8251098a0584373410781760d0c08387d7021602541988337049a09441a98122820f02ec04a805b0032042c19b83190442130425d8507098a041c091834b0336095c12886af045e21a20cdc34b0176025402d8331066e0d4c126884310fa22041db887e824706c41b141078632130a05dc03300b602ec1c8810b0066025422b845306c605dc198833712d6048c12b84aa817709841844095812a016c00e8343066e0c640cd4095866e025412787f2812b00cc02d801d066e100c3fd86e305ba200415381eb09d500ce00c801d06860cdc07f8319012a02ec33c86e30fe6094c3ee81070c1a1d44019822083371fec0cd88c30e35066e3ee81eb115d04362ac8266819f11540df409580b60d0c19b839107ba0a1404a83eb07f606c40d0819b081e0d0405d80cf0b0603ae2b687d6819f003c127824d052609e205dc3910602161204ac34300b60a14085833706c60d2c04a80cf017603ac086418b86620cdc0c5410d850a1f6415082f30b4a0dac2d340eb8032016c18c82210976129c26284db04fe) (ReplayFast.packedGroup 6 0x1204246846d098e24344c287ab101a262412d87cf0f7a028c40140f982a601b4001809504c208a407c810b00ce04343a0864f121a11b40d284db040a1d5a086c22904c2042c0a9806d071a120444b846d09ae08140d2867f121a1eba07cc06d000603e4086811180ce193c4b08754821b054c033825b072e1d1c4d3874e81f30984001835b00da08a41208153012a0e34240889708da131c26b8985040a03e4086867c81f3017c12d8399034a065c07481cf0f82151c4034003812a014c130822905b203e40368003021701b416286ea81f30254036811104c208a402982d900da03e418b4105864a011a001c09513121f3c114879d1012004c180800301a3096c401409580da014c114800b004202541f284d7112e019c3a6838d0f2d0256010879700a608a4005809500420984068835b04521bac3fe40d180a608a400580210cea1ea4486806701a211a2053c67512c21ffa04ac021014e1f62010c053043608a404a800b00da24f426c8067020a1e743c7805106fa25c449e84d7112e199c3cc896104b60082082c067127a136404a821b055a03343a9891f0e8503fe0d88654812b01b404a894f0ccd02560a982ad01fe25bc05882fb012a24f207fc0a700ce03343a340a780a608a400580a70f2e021c1c68481112e11b426384d7021a01e2068c897071a1d32053c0530452002c49e817d014e02ee03682a8814f0334036866680f301b433a40778a2a19da02dc7730cae24e43ae40478052128c2358497020900c617d83bd0119004e00e898900260cf40a5813b03ae044c2a0808501fa26a2010c755071a1e7a009c989003a09840a58195130e02c407c81110656004c3c987b104061f0a009c0130042099c4cb80bb0f1d0086350868b04061a92009c0790f7e1e7c10187d0801702ac02d82d90042002c371893d018a135c44b892301a622640ad89a1098a124409e804109f21434145834b07620fb416880310676029c0a486351182083410883f900260ddc092804700ee06ba053c50b0a1100c609e801906e623dc28580d1010a0454053401387da004c018842d040202bc37740c580d21afa055c2d90042002c055826100be01ca055c2d90042002c35f825f0041016e16c80210dbe002e036819b00b6042c1cf80ff045e02ac062802f00160bec130811d048a089208ec79b0b821f32062c93d09b2135c26d84bd098a11b43ee82fb057619e2055c14b027607940a582fb0156030449e840b0276136426b84b30596225c18c889903ae056c0c481e102ed02ae49e811d0276052c00e84d909ae136c25e8897098a11b444c892302b6034c0bb82430f86031405580a903c60052121c2fb073e03fc15d8330823b24f409d814b005e002c17d839f01fe136426f84d709b612f42688897098a11b444c815b02ee081c12188c1052e208434283bf080a112c210811c852f0bec07f82bb0ccd090e26d846d09ae131426c84bd0d060aec40c422f8f76052c085819b00b604ec12181e5867a16840eb827b03ca24f4117817709ae0ebc08e42438336016c085802f00160a5c121835304b61ee214bc1550f1d090e34b8835048624f2085c19b00b601b414b80670ea2052c4b780b100ce0bec19e85a104f624f42f984d9081613943a282b902150a5e033893d01fe0e7c17d84d909ae136c25e84c508da193c15d8746845f24f426c84e505f61064198893d09b2139417d82b90ccd066e03682dc810f019c3a6405b80b601b418b405b89120a62010c2d90542016c01086bf010e1b9c17d854909ae225c17440878e5e099c38340218042021c0cd802f0ff60bec005880b076a152426c84d709ca22ec44b891d102a055404688388337086c3c58781076a013c17d85030eb613640aa84e511761dac046c31105d61062043c751101601b43ee80790cf100861308087067a14ec010827b033600bc04682fb001624f426c84d709ca225c20c889902b608bc133814b027606543e280b10b82230417e8816845f1e7c2e087d083370cf4010827b0a7609843a682fb127a1364272841905721f14085c5c10e7d021e043810b05f6066c2a484d7112e24743d882fb0a92135c44b891d00f208ba149c94f0cf9042e043808d8ffe099c3db40878e9a230c3a3405b85b20a84046808700b61cac17c8738810f1cec39680870d99016e16c82a1011a016c08586bf0bbe04f40a685cb0306264409a80fd06b20dcc4808455127a05dc14984d682171cbc08586c6811b253c1a0808d0bea203449e84d7112e0a5c3a94341929e0d0403686b0868317d444787830a8a135c44b891d10910a8603382a08623102c2e383108663055433642d9807a0b64198825b0d7e132c3704331807a0e3a181c2670da90b6616c803d0a8a135c44b86e705d3247436a42d9807a1afc01e82a184c201d4373403d807a096c150806d06550ade12d82a1805e174c4a7806d0ced0a660368111929e19ea046c06d0cf100f601e819b011a044445a894f045f01b4335419b929e049a0c2c0bb0a89044613387a080f30dec1da899709be141c1f383d908ca01e201ec08d007a203403681110cf500f601e808d030a066c088806d0cde0b1433c411192161184088419b83361f8416c867c8337023c23e80d50fc20b1428d882a830b0234130821d129e049c036823f0122151426c84d7097a13140cd821f09f2)))) (q (q (ReplayFast.packedGroup 6 0x23a412d802f000602ac28f804281731a9c1e3885e80b7097c02d40ab922621f2045c08b0025026617883c28117097c12d8003124a1d2c47a802f0006225c48987f080b71b1401d876e8087244c42f40318062010c12d80030fe223fc02b404380061fcc02d80310086243c00187a70006096c33981f50fe101de017800312260e34413405b8062017c001805b00ee00ec430407780b6000c04589250fae000c03b88af029a0b22045c00302a21f5c03bc0030ad609fc457405b8062010c00186dd02a60e5c3eb831904b61fc40d986728087000c03686dc8063000c12f874a8053262c0c74021889e2592009c0030db9002e1de84ee8007253c009802900160084001866b127619f2014c00b0006096c03b4013802600a448780428053253c01480210062015602f803a806300c4010898d0087000c33d40318062000c01082610086105402a803b117e01d402d40558042010c20a8003002623ec2fa8319115a097c33283c10cbd00c64a78029129e230c00186748053000c3374011877a0152001c021131a00844d682290026000c1cf803100d200a402082610116026400885eb07ea183a04cc74707ea1f72045c1ad004100a6001839f002608a4014803100d2008404583f5017e1d32014c003073e004c114802900d200c4045c7fb0ea206043dd4031829a01a409c8019066e060c2e58113026a0f7c0db80fd02ee0d640b48373033a021445c83f88053008449989628007000c406800300d21d4c12d80288007004c48780030062004c47d8319029a13dc2fa8021017a02ac3e687c3078222b2018c021035a154a001c00300d200843aa81230fc1000e009808b0bea05340d288fb063200c403480210006150c457877507820152045c08b00630084091802f0ba600c2045c0690e9a254c01040298a2a200a010c08b000600a41818013000600842fa86e4804300a4045802f12be0082014c0990051029e21c830e8133022c01785d30006042a045c0030d7e253c00180b8808f102418f83868023004437540138026170c04c8003011624e427880a7008e046c39d4047814e170c001810b0132022c486846d09b613c42e18003008e081439e40478006026404584f10b860314397841507260c6402340c58132022c4ca890c808f170c04c808b09e2000c023870c814f0264045890d08d2031423684db014e0992062c08b0132243423484c50b86000c062899304be096c36440c58132022c4868469098a13c42e180030d9e264c12e8736814b0aac169400b818a170c005408b800602942e181050222193401784ed011504462e1809900060d3c1dc828f0c85041605285c3000618fc12f80a50132170c001864d0772051412e8648814b0314082825b0996170c052410b84b61b82082c5c30132000c08283b90dcd04162e1809900060c0413684d7098a261437340c58006170c06240f98c9a01a436740d187ca136445d8323076502ee34a80690ec502ae0d281970fa5029e44b84c5030e248a009c5c30025029600186e0813308a42e182d8810f03d4044836680b70bfc35e405391861ca2014c0030dcd008600186e28027000c369400b8c82000e0058003003a0082001c013000608a402982d900da0442009c003002608a402982d900da00bc4af867d005e257c47187ac8007016c014800b00ce0adc001814f09ee1d4a001c2b70016016c114805305b2000c0338013005201b405b87650ec2041433040138016004c02d8029010e000a04ac15309ed021e043814f09ee1f7a043c0b70fbd016e00580c7000500a6029822905b20c84114805305b20e0c009835b068e00a4036806700b500a61f284d7098a000c130806d002608a41ad8241077a155428680d3069602a4007805d02e20d72009c00b003e004c010c14b130e000a009c00b003e08b4114805304c20b641ad8003130e146c036817100ce0a241e48245053a0a0c1a2831306c60fec0ce81cd079e03b416d830106c1002e03680130016021c01785d30052029a009c06d0026014c11480ab05f6099426b8897098a00840be80bb1342261433b825b0525008601082fb04ca135c262889713422614149803184b61f6a010c0670e8d004e03680210026014c11480ab00ce00c401ec90f0ea500c611482fb04ca135c262889706b609844d089850dd60344406402180da004c0298261045202ac1f2802109b2055427288bb00621f12009c19b0026002c01e806d127a136c236890d055100f600983088017014c114800a8053096c3fc401380a608a4005802f0ba6257c4a78127129e01b404c4003814a00a4052802f0ba6000c4af803d0f3d000e1148003012a03e401c80a50216004c3cd410b805e174c052803d84b61e62001c003014a014c114803d07ca0ef426c88bb0f1a0c8c1c4878e8053019c39f400381f20294001810b0052257c3cf410b814a1e7408a8229014a0254130825b021623ec18c879902f61e4a08ac0a50f3a08a4029803d01f202940a9839706321e34023878e81f301b433380a5812a03e408a811d030a26240338745032a02c401c8261043608a43a1837d014a0acc3a7812506b60ef4190892f04561d1a092c067007208a43a8825b002504760298229007a0f9449c84d7112e0e341844115830a02ea086c669034e19aa07cc0f9000602542cf810d00ce1d4a086c38d08fe) (q (ReplayFast.packedGroup 6 0x1f1c105802f0fee108c033800d02a612bc02580c7119602a407681bd0b01012e00680b901d201ca017c029001a1fdc13880290066012c053802e80e712bc2af402f801a1fdc017814d00761b1437b85f90e090116145834b046500be00680130f8e1fdc211820b05e210e42578597007601fc362401388720034178802f08460c3c21c8151095e10740ef8077058e16f41f0843f002614142dd4033808a00a403e87c7041610e418682f1001a01cc0a984af006621fc211859700ce1df403fc0df01161592019c1530872003425782190f8e082c17882a701820b8c271802f084600cc2918597090e0e8c0b78588808b00a403e87c7041610e418682f1001a218c42e8423018200cc022806d0d4e01fc033876e80ff037c4cd8483013101de21c80330b6e081c288898f00ee070c0bb407d82a210e4014800d009601cc257802f00ce1ed421c830d05e2108c29187ef06fe0864153824b09e60b5406f874a80e7012c014802f00e61c9c1ed870480e701cc466884280e71fbc0bc85be809700a43eb4045801a217421c830d107a1c5c05f804b054e218c21182f108720dfc4a884eb08e21114243852507a2148201bc30f059900a601b8067005100de02282ed087200340148153095e116c03682ed04d2135c44b8755133619f2014c045005210e400686e708460c3c1768439006d011601483bb008a019c02dc00d0dcd0116006804507761d5403683bb05da037c4a1867c808b00341dd86e680870c3c0644037806616dc1038511085e01da019c5b707a21642017c00d0fed00a617688be80430d0c075401580a20292009c44500b5003e0dc80d6801b004c006800f0b9606dc0c14013806e0034007801304ae005424487d5035a1b6a00ac00d001e12240a6813b0085003e009825701ca003c20b800d121e0534014801d02ae01b412d8319048204140108045019e0052010c00d121e095c014806d0482004c07e80e5001e105420b825b02ae0074084811f02da186c12383b1026e06fc0108072802b004c12b802900da003448780e5001e105c12d815706320414120801d029a05dc022816502c6114c0f883ff06c2021400a4029801a05341cb802f001e095c072845100fe00340198215029a05bc1d88121005100be006802f11f501ce03e8083053500be12d825f001a004c12b80e506320534487800f082e10542018073027205dc0b2816307fe0314017823d03d602160428094805f21ac438872110de0a9c17080c309d5003e009825701ca003400780cf015624240f4890f00da23ec0ba8241063200bc12d8217020a067c0f5404583d6067c02240ab84be096c006814d00e60e5c006813900320534007825701ca00bc4b281a1021e04840b783b080ff047c0b583b0808b03ec0c74037921e0032007c00f11f60032007c25b0026095c072800d07220d0c007813902ee058c11e813900d201b41a180e0801f004c12b80e5001a0d0c120800f0a26047c03f825f006e0b0c4848072806f095c072800d06860904007851304be04cc0848033020206ac01b8351008a038c14d407f861a0b7c2c785a30b4a169c1af844710f1003e006834304ae090400980e507220c64021817700ce05940b184ab00fe0ffc08281eb0a3a2274007809501da02bc3e586a30f8e1da442780ab10350416435887102f6216a03fc01304ae019c006819702aa0c3416f80e906c201fc2b1410184ae047c4b2816d076103f6020862c81c310dc0f580e081d705341ca402f835207f40fc802e81c709dc07140e58af20032071c08305290386390803b10b503163e388530f9611ec42740b981be1d62055c0250f920a4204ac57d0aee07442bd401586021f1a007c00f002901de22080770b72111c2ca4077888a110c21f859280b710ec2218596808705dc0b38072801b038c02d8257002619c40098257001a010c04a825f04b602dc0a981a500ee02ac3a480df1285028e29b829f01450036006801301c1003612d805b0026003412b8670801b004c12b87e504ae010c00681590026031447480b8818b095c021800d002603940ac896f0162019c1cc8403127a136426d84e508da094c06240e584ae010c006801301730564033839706321f9c0bd876d01be1bb2006c257001a004c02d8670801b096c009825701ca010c0a9839706320034436877703ea21bc0da817b10b102ae3bc89451045003602181530732100c009825701ca003406082fb0fce1374172400d90a61da43e586270c4a00940558855001a06d4427400d81720032072c0670087010c071c01304ae1f8a070c2570f49010e12b8042818b1de44388025094502e607082e11285003610c8025009a0b844ce894309b2136c07180e5097a11b410f822106d209f4095812902020032055c2310945016e12b805a811703b40de4077860a0bbc43a405b80261f8c03680438026170c36d403191861caa017c4ab0761004e00980670006010c018819704b602dc3e3874b000600ba021c0430006004c033874a8087004c12d81b500da000c114823f0086065c245830b050a0b7c07585988087004c12d81b500da000c05c801302a6010c001806d045206d411f82850ada160a021c0030f8e004c12d80b7005f01dc23f848d0fe21e5405187b48027004c045819700620544474800300ae11c423a8897094e016c0cb803102a2) (ReplayFast.packedGroup 6 0x1442ef848f012e0172013c08f0ea61d042f485e5004e1d0a04bc091017206540588989020a1d4a013c3291146127c29884c1124e04640138463012d0146028806701650316194817a81831d043a281a70e8502e63a083d90ea502ce00f848f0602099426c84bd07d102a6461801e80a3170c028405989b211cc31d805880a3007c2a284d9097a22c201ec2cf0e0d007e00f803d0cdd007e01e801f0189008632280c10cb1007e12b80a9004200f433a8051003e243c33d401f80a2052c033867d003e261c335864f007e199a028c051016619f433d86690cd6019c28d864f0cce03540bf40b38cfa19e4068866880a30b1433d806700a1028605086a080a319f4327866904920142054c257007a02a412c864e815300f433e8641013b187c335403f82ba0ed41bd899712ce136426b80050942225c0008147013a019201ec0e7007a123c0338094807b095c0738067007a000c2478748807b039c010803d007e1f643a3808f08fa0fcc06980d50166057440f8867018e02a2059c0d31022031c054883e807f1d1c06487e0807b00fc05980cf012202e401e808f019a1d52067c0910172033c28d808f01d6036423e40eb8a36023c180847d0a2e16ac06a846d09b609b41dc8814819f203404785ab0f7902e600f822d058a08d4441826f0f9e023c14e8193046a14b412a80cf0a660afc160853903b6149a059c74d0ffe02e40a0888f0f06023c2d58848807f02cc07580ed01e2007c01f814b032a261c05880fb132e138424a874f11b21cfa07dc3b5004a173c4cb84d7112e12c43cc40ed846a024407883b5011e14d2075c0b301d61d34180854909ae225c4cd87f88167007c07680fb012203f40a5898702021d542a284d701661e7a080c01f0296261c0ca80b1045a0404082c99709c21254180808f01ea1d141058757060e14a2080c3b5004a259c4cb815d09ae225c258878e81fb03c401fc99709b611b4485899709b611b4047803f0ea204b43a040fb8ffe1d344cb84d7112e23bc3db40ed81da03c6247875481db08d41e68319014103ae247878481d3096402440e781c6170c02440e58776082c29581730a5d038e12c85de81731fec05c87b6812f04ac04b408387e2020a070c78507721e02067c2e71005010e17388848043010c01080c48097225c02540c5800619c2060c93b0d350086060804304b20082061c261001a19ea046c5fb0189008601082570cf900862ef80210b82033c061808c819f17040a081dd011b193c0b086668043177c0108255011a030e1da867a811b0bec13484d909ca19b433b82f70cf500860a086790772193c179801f0ae602c4134808d09b223cc272827b00420af2046c2690cd213642508051915619aa025c0df018a09ac03240438182010c028825900a2177c247808d029e17044b780b100960ed428184d70e7e0ab400088da80970bec3a98141019e1cfc3a88343055a0ee4025408d80a2177c24780c3076a0bec28184d909ca22ec0468744818703840ca80b101861d4a070c7530282033e04780cd8e82033c3a840c391e609ec2f980218806008204dc15d0da9014602883a712a6030a028c05112a6000c3a483b50a06135c44b84d91176139400182fb013623bc381808d106e000c2e0881280a309840018051048a01cc49e88fd09b611b4247877b0c0a1d7a028c0730bbe0cd400f8153044d010e02180510199035e22e870c819b254c47340c380ce1b6a028c25f008703042ef80430186033402840c38086026c02ec755000612d2021c04304c2000c02e87ed001a1faa02ec05104ae009400f893d09ae136c270889708da1254031815b101a054c02e80b1018501463aa8261001a1d4a021c0510086095c3df405180a2123c39f40c3811e109408b405180a2102c17d827880a317041be805101ae030c3e540d784b61f42067c96308c21802054c153119602a2064c025076a259c0ae87b08183030433740c5854e1582060c0c100ce123c3a340c3927a236c25c84d88183254c36c40b991de25044b140ab80061c7a053c2370c62076449f40a580061f9204cc0030de9025600187488117000c392408580061fb200bc01b120e08dc49f88bd067e005c143408387de08ca014c02909b101fe001870280fb04f42ab407780061c52039c0030fd5012e2ae85a08093000c36d404380061eca00bc03504ea09cc1a48016806f10040f64033847600cc2e6893f097e18c41b6897480670dc44ba402f837606440244029800a050a009c0130fe200cc014815300da004c21c800d060a00bc06388cb0152019c06980ed006e1f2c0fb820b00860eec2bf40438d72250c3c4402f860a01b40cb87cb041607540178305056a138424a80f100861a2406a80670cb9010e3cc894500ce1d3a017c06d00ce00ba019c0130fe200a400984390066010c3e588df0026003440281ff0dc100ce009800d060a00cc3e5820b009601cc05e80b50ddd01ce3e5820b060a07fc37780770d9201a4039864880ef0c1406a80e7056901ce13284e1092a233a025c737105215d4001847710e6124c1e280d504b21e22019c00d002600a43ed81df063220141dd88ac8053004c21c800d05be0c3401487f102a620141dd8586805f20a435c89450f1100a600987f100261b84009800d005216c40ff402990ca230c4434013806600a421c800d0026))) (q (ReplayFast.packedGroup 6 0x8640268519055e0ac40bd832706361bfc2e481988027005c00882ef0026006a00ec3ab008a0b5a00dc0c50132095c37e401389361522008c01300021c6400082ef001201a4360801101be095c38e854909ae225c1048700802b001c00a401780261b82007c007001d004e004806d0026095c02440158dc60c84007401384aa0024036800900d2022c00186c30e0605741da837b132e00a44b34011800201da007c6d90003170c000400b801201b437140018002095c004806d009100060058001003a0212000c00b0012000c00880150012068c00780010016000c0088027002e006c406862b0026203a00dc00b0fd9005e00080090036002c007822d0dcd0046004801b0002003c116800b00060d6c0108139002e1fb2007c00900da000c00580090022003c00ac54f0272005c43b400f8022002c0018009034601a4000801b004e08ec09f8975065a088c19c82810dce1fb401a80830f221d5400587d10012002c00187ed0b9a022401a8083101a002400d80010346002c4bc80bd060218ac23b880f0926005420880ef001e037c40240118016000c004835b004204e400b887b0e4a215c05e8010802f24fc45e85cd0666005a010c35b0016002418a8020804f0c5443b402190f602b4392400b8006002c00e800900da01a448380210772009c3bd40218602002403681fb0db5007e01086c2803b01040048001046e00d449f8083050207bc20988bd065e24fc48380170b9a05c41cc4017846e006c00b801d07aa02040cf8355014d0076318801f11e1002e00587eb0016002403684fa802f24a41a44013917a24fc1408237006a020c3c884110036153c017832d0506084c0078033063a0fdc16080368017002c180800900d200743a9861f0f79002e004806d0dca0c0400e40018026002c0528001002d009e390861f1081008637a88ab0e0500060058001012a002403689070092000c30f846f07722102000c001002f002c0424001801600041da8072802b081c1078215010d0006000800780da0022000c00b002e000c013846f02c20bec13484d7112e137c28384d9094222ec00185d50ba21c8c381872106f607240ae8209008e0eb403180dd069a00140038001028e00540e540178042005a013c46f0d8500862a78008802f0bec13484d9094211cc001846f0d861bd400b815d0c3e1294391401780ae1c0a005c0170042002412a800b120e009c01c84cd110d009e0048069004e03840fd40398012241c01c80df007e16bc1dc861f108d00fe26b889704121eda01cc61f1089002e00b802104aa002c44780430072222c1dc805904d100e600480690f06221406f855b105e05fc424402192a6005e004806d00161b9400b8008803f067c049400b84aa0024036801f0042221c39780391062156c005892b0b5d00e600f82550042221c009878501be0bbc319800900da1cbc30b8035046e00e402b847108ee07ec44b8493077a002c4c1891300ca04fc00282f5011222f4079831902621262010c021001222f418c862080430ed400f800900da095400987290d8e037c08385ae803f004c12a801f0042002401f855b009d00fe004855b00da00e417d873701f21ce4153803e80430084025804f817e2544237847108ee0ef42738891011a1e2a025c35b001208dc01a813f05ea022445e831905f602fc30b80090072254423781c108f211c423b838508c6225c24980ef01ea012c06f80db0ece17b405d88c702621292025c6170f1218dc419884b1306231c09884f4807f0ef413485cf09ae001c06b4021801201b4373401f85f6007600482370bc60c64454401380d2002600f8013007e000c01080610012017402f804b080e19140a7898901960072010c2570026008433e403f80260aa4073402785f60bbc3bf402180120084013898900f20182013c06107b20084004802700260554334402780f6013c0308013004e1a1c01f869c804f01840098026809f004c1cf804b0432013c32d407b80ce008203cc01300f50186009804b0cf5008600180130096098407186ad09fe0082025c013000619c4130800d002619f402581970011012e009825501c6019c025807880b7098402d405d8026112200ec69112421a6a004c05d01ce002406381950026007c130801d001a018434784a90f9d018606180c7032a043200ec05d01ce002406381950026007c03080ff0d4a1a3c34b80b702ba1f3c25283b50652229c00e4061818e065405b867b0cd20ca40d380a08013004c00f80e700120244336866700ce02d40308261001a0864330865d05661034329409184b60022030c54504c619da004c01301ce199c00480ff0d4a03542a284d7112e082434b400980ce02d433581c70c9e0354004867c80bb004c054867480a3135c44b8208809724f432786770096135a004c37f02ba082423f848d0942002404f404f8ca219840278662804f08640278666803b13f41c440138026019c00985c301d1004e028801f0bbe009c247801d02a61d3c0bd8319051a098410e80130ead007624785df003e017400f80510bbe009c2478061003a26244c3874f0e8a1cfc051874280c31d4c3a780c50e8101760a7814b01821d4a013c0510bbe007c247802704c200340488755011e151426c84bd043e018413d874503e603943ab4027891e007c2ef805d029602e4013405d803e) (q (ReplayFast.packedGroup 5 0x61c18003000a0024000400b84be000a004c2590005001e0078002800b01ac001c00b0006001c0088005078e0022008c071000d002e1278006801309340054005800a01ac004400d80ce01bc003400380061d3a005c0030e910026001864e800f000c00340018002002400680750015003e00084ff0015000e007800300de004a007c003002a0042001c00f00de00541288002802300443734015802a01c41514015802a094415140158022226c33e400f84ae0024265825b001d004e00580118022023c46280128023004c008807101390046009861f0021004e02f801300da01bc002801102ba062a009c0130d7e1904012890b08d2225c04d8062802701c4001400180021fd2008c0010f69003e00087f0801700043fb400980021f8a003c0010e950016000867280071b74000c001001201a401d800900d2000c03686be8003002403480010e8e000e2e1800900da001402d85451256001c00285f50005001e004806d0dc6003c003831908bd001e4b184d7112e1364250800500060534004806d027226441d480f70daa0dfc0ae8209028e034c06a81c5015e1b42001c5c300120014036805b00be000c01d8012800709840018009000a01b400383bb07720c040078219002e002c185801100a600c4097813f047205ec2b48319020622e41bc818d0b15004600180070df2079c37d400b801201b4001800f04aa005a001c5c300060c04005826509b21284455400b801201b436a4003801201b400186fb01be14dc02886f28007002c02f803b04aa002c00180010c3e20ea005c00900da001c1dd80050602003c13284d9097a004410f40078b860024002806d00b6005402a80150016001c004806d060209a426c84a1115600f200bc8c30155002e003800b08de1ea2005c007002a002403682cf0df1001e49680150006001c180826909b21284004800500da017c4568319001604fc0ef801f04720de42b7818d0549002e00a80070c7a002a003c00700110056009800104c20014006800900da24b438e4013801e000430f87b0802309ec0f986e8800f01b43694005801201a420380070dca170c004806d001200440348015002e004c35f80050092095c3734005800a052406f82ef001204fc1da85490b9e135c011889700ca056c460854909ae133c26f8507076a0dec00480490472185400e40058036012406f800900320bbc12b807d0e2602242a285d309b2138400284a1092a03cc077870d03a625b200dc0df05de152426b889700ca057c104837b076a137c28383e709c212540048019027e006c07980890aae01fa00dc0df05de152426b889704120ed42e7802d0056) (ReplayFast.packedGroup 0 0x20034002800b000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14965 : (runProg 6 (evenMask 217) (s14965,get4 s14965 0) p14965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h16 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7283 u10 10) u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1592 91),(R u121 Z3144 121),(R (R Z6201 u10 10) u74 74)⟩,⟨⟨(R u91 Z548 91),Z7807,(R u91 Z548 91),(R u91 Z548 91)⟩,Z2148,Z3385,(R Z6766 u85 85)⟩,⟨Z887,(R u44 (R u16 Z2453 16) 44),Z3813,(R Z6961 u85 85)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u37 Z2720 37),(R Z5463 u22 22),Z7159⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7361,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),Z3211,(R Z6417 u85 85)⟩,⟨Z640,(R u44 Z2235 44),Z3519,(R Z6816 u85 85)⟩,⟨(R u91 Z977 91),Z2553,Z4527,Z7005⟩,⟨(R u91 Z1381 91),Z2808,(R Z5765 u36 36),(R (R (R Z7202 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z7601 u85 85),(R u72 Z174 72),(R u72 Z174 72)⟩,Z1867,Z3277,(R (R Z6714 u10 10) u74 74)⟩,⟨(R u16 Z687 16),Z2368,Z3639,Z6891⟩,⟨(R Z1063 u22 22),Z2585,(R Z5084 u120 120),(R (R Z7039 u10 10) u74 74)⟩,⟨(R u91 Z1428 91),Z2876,(R (R Z5962 u10 10) u74 74),(R (R (R Z7226 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z7744,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,Z2011,Z3319,Z6745⟩,⟨Z739,Z2437,Z3696,(R (R Z6912 u10 10) u74 74)⟩,⟨(R Z1173 u24 24),Z2654,(R Z5248 u36 36),Z7092⟩,⟨(R Z1526 u22 22),(R u121 Z2980 121),Z6095,(R (R Z7255 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7287 u10 10) u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u16 Z1618 16),Z3175,(R (R Z6210 u10 10) u74 74)⟩,⟨⟨Z565,Z7836,Z565,Z565⟩,(R (R Z2169 u74 74) u108 108),Z3408,Z6774⟩,⟨Z913,(R Z2482 u108 108),Z3835,(R Z6967 u85 85)⟩,⟨Z1307,(R (R Z2776 u22 22) u38 38),Z5571,Z7165⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7390,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1765,Z3246,Z6509⟩,⟨(R (R Z666 u69 69) u109 109),(R u37 Z2281 37),Z3564,Z6843⟩,⟨Z992,Z2560,(R Z4959 u22 22),Z7022⟩,⟨(R u91 Z1387 91),Z2821,(R (R Z5775 u36 36) u120 120),(R (R Z7209 u10 10) u74 74)⟩⟩,⟨⟨⟨Z191,(R Z7620 u85 85),Z191,Z191⟩,(R u37 Z1885 37),Z3284,Z6726⟩,⟨Z707,(R (R Z2377 u102 102) u109 109),Z3649,Z6896⟩,⟨(R u88 Z1132 88),Z2593,(R Z5091 u22 22),(R (R Z7044 u10 10) u74 74)⟩,⟨Z1456,(R u121 Z2931 121),(R Z6049 u85 85),(R (R Z7242 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z7770,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3351,(R (R Z6750 u10 10) u74 74)⟩,⟨(R Z772 u80 80),(R u44 Z2441 44),Z3747,(R (R Z6916 u10 10) u74 74)⟩,⟨(R Z1200 u85 85),Z2662,(R Z5375 u36 36),Z7119⟩,⟨Z1542,(R u57 (R u27 Z3014 27) 57),(R (R Z6103 u10 10) u74 74),(R (R Z7261 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7322 u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u88 Z1643 88),Z3187,(R (R Z6221 u10 10) u74 74)⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z7844,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,(R Z2220 u108 108),Z3469,Z6797⟩,⟨Z931,(R u57 Z2490 57),Z3859,Z6988⟩,⟨(R Z1357 u74 74),Z2797,(R Z5734 u120 120),(R (R Z7177 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7555,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u103 Z1808 103),Z3259,Z6621⟩,⟨Z671,(R u37 Z2290 37),Z3596,Z6870⟩,⟨(R Z1014 u24 24),Z2574,(R Z5013 u36 36),Z7026⟩,⟨(R u27 Z1398 27),(R (R Z2854 u117 117) u120 120),(R (R Z5783 u36 36) u120 120),(R (R (R Z7217 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z7693,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u103 (R u101 Z1987 101) 103),Z3294,Z6732⟩,⟨(R (R Z723 u74 74) u80 80),Z2389,Z3666,(R (R Z6901 u10 10) u74 74)⟩,⟨(R u88 Z1136 88),Z2616,(R Z5154 u36 36),(R (R Z7049 u10 10) u74 74)⟩,⟨Z1501,(R u121 Z2939 121),Z6065,(R (R Z7246 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z7787,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R u57 Z2074 57),Z3372,(R (R Z6755 u10 10) u74 74)⟩,⟨(R u16 (R Z801 u8 8) 16),(R u16 Z2445 16),Z3753,Z6928⟩,⟨(R u88 (R u72 Z1239 72) 88),Z2688,(R Z5379 u36 36),Z7133⟩,⟨(R u27 Z1558 27),(R u121 (R u91 Z3041 91) 121),(R (R Z6170 u10 10) u74 74),(R (R Z7267 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7343,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u37 (R u1 Z1666 1) 37),Z3200,(R (R Z6226 u10 10) u74 74)⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R u44 Z2227 44),Z3491,(R Z6808 u85 85)⟩,⟨(R u27 Z941 27),Z2541,Z3874,Z6996⟩,⟨(R u27 Z1377 27),(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5754 u36 36),(R (R Z7183 u10 10) u74 74)⟩⟩,⟨⟨⟨Z141,(R Z7584 u85 85),Z141,Z141⟩,Z1854,Z3264,Z6693⟩,⟨Z679,(R Z2351 u38 38),Z3620,Z6876⟩,⟨(R u88 Z1027 88),Z2581,(R Z5019 u36 36),Z7032⟩,⟨(R u91 Z1422 91),Z2865,Z5850,(R (R (R Z7222 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z7735,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,(R u103 (R u101 Z1997 101) 103),(R Z3312 u120 120),Z6739⟩,⟨(R u16 Z729 16),(R u103 Z2416 103),Z3690,(R (R Z6907 u10 10) u74 74)⟩,⟨Z1141,Z2646,(R Z5187 u120 120),Z7060⟩,⟨Z1512,(R u121 Z2974 121),Z6081,(R (R Z7251 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z7793,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z2112 u97 97) u109 109),Z3378,(R (R Z6760 u10 10) u74 74)⟩,⟨(R u1 Z836 1),Z2449,Z3763,Z6953⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z2699 u120 120),(R Z5443 u22 22),Z7140⟩,⟨(R u91 Z1584 91),(R Z3101 u108 108),(R (R Z6189 u10 10) u74 74),(R (R Z7278 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7284 u10 10) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1597 91),Z3158,(R (R Z6202 u10 10) u74 74)⟩,⟨⟨(R u91 Z554 91),Z7811,(R u91 Z554 91),(R u91 Z554 91)⟩,Z2160,Z3386,Z6768⟩,⟨Z898,(R u44 (R u16 Z2454 16) 44),Z3816,(R Z6962 u85 85)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2753,(R (R Z5464 u22 22) u36 36),Z7160⟩⟩,⟨⟨⟨Z88,Z7365,Z88,Z88⟩,(R (R Z1760 u97 97) u102 102),Z3219,(R Z6425 u85 85)⟩,⟨Z642,(R u44 Z2236 44),Z3524,Z6830⟩,⟨(R u91 Z980 91),Z2554,Z4669,Z7006⟩,⟨(R u91 Z1383 91),Z2810,(R Z5769 u36 36),(R (R Z7205 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z7606 u85 85),(R u72 Z180 72),(R u72 Z180 72)⟩,(R Z1868 u108 108),Z3278,(R Z6718 u85 85)⟩,⟨Z691,Z2371,Z3641,Z6892⟩,⟨(R Z1065 u22 22),Z2586,Z5085,(R (R (R Z7040 u10 10) u74 74) u85 85)⟩,⟨(R u91 Z1429 91),(R u57 Z2918 57),Z6021,(R (R Z7238 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z7746,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3326,Z6746⟩,⟨Z742,Z2438,Z3742,(R (R Z6913 u10 10) u74 74)⟩,⟨(R u88 Z1181 88),Z2656,(R Z5270 u36 36),Z7093⟩,⟨Z1527,(R u121 Z2982 121),Z6098,(R (R Z7257 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7288 u10 10) u74 74),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u16 Z1622 16),Z3178,(R (R Z6214 u10 10) u74 74)⟩,⟨⟨(R u16 Z570 16),Z7837,(R u16 Z570 16),(R u16 Z570 16)⟩,Z2170,Z3441,Z6777⟩,⟨Z925,(R (R Z2483 u80 80) u108 108),Z3840,(R Z6968 u85 85)⟩,⟨Z1329,(R (R Z2777 u22 22) u38 38),(R Z5610 u36 36),Z7168⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7393,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1786 u36 36) u39 39),Z3247,Z6525⟩,⟨(R (R Z668 u69 69) u109 109),(R u37 Z2284 37),Z3572,Z6846⟩,⟨Z1003,Z2561,(R (R Z4962 u22 22) u120 120),Z7023⟩,⟨(R u91 Z1388 91),(R Z2827 u39 39),(R Z5776 u36 36),(R (R Z7212 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7625 u85 85),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3288,Z6728⟩,⟨Z717,(R Z2378 u109 109),Z3651,Z6897⟩,⟨(R u88 Z1133 88),Z2594,(R Z5117 u36 36),(R (R Z7045 u10 10) u74 74)⟩,⟨Z1470,(R u121 Z2932 121),(R Z6050 u85 85),(R (R Z7243 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),Z7772,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3352,(R (R (R Z6751 u10 10) u74 74) u85 85)⟩,⟨(R Z774 u80 80),(R u44 (R u16 Z2442 16) 44),Z3749,Z6921⟩,⟨(R u88 Z1232 88),Z2665,(R Z5376 u36 36),Z7124⟩,⟨Z1548,(R u121 (R u91 Z3029 91) 121),(R (R Z6104 u10 10) u74 74),(R (R Z7262 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7323 u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1647 88),Z3192,(R (R Z6222 u10 10) u74 74)⟩,⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z2221 u108 108),Z3472,Z6800⟩,⟨Z932,(R u121 Z2516 121),Z3861,Z6990⟩,⟨(R Z1358 u74 74),(R (R (R Z2800 u102 102) u117 117) u120 120),Z5735,(R (R Z7178 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7559,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1815 u97 97),Z3260,Z6667⟩,⟨(R u16 Z673 16),(R u37 Z2291 37),Z3599,Z6871⟩,⟨(R u88 Z1016 88),Z2577,(R Z5014 u36 36),Z7027⟩,⟨(R u27 Z1399 27),Z2860,(R Z5847 u120 120),(R (R (R Z7218 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨Z247,Z7699,Z247,Z247⟩,(R u103 (R u101 Z1988 101) 103),Z3302,(R Z6735 u85 85)⟩,⟨Z724,(R Z2404 u39 39),Z3668,(R (R Z6903 u10 10) u74 74)⟩,⟨(R u88 Z1137 88),Z2641,(R Z5156 u36 36),(R (R Z7050 u10 10) u74 74)⟩,⟨Z1503,(R u121 Z2945 121),Z6066,(R (R Z7247 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R u72 Z401 72) u80 80),Z7789,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R u121 Z2093 121),Z3373,(R (R Z6756 u10 10) u74 74)⟩,⟨(R u16 (R Z802 u8 8) 16),(R u44 Z2446 44),Z3754,(R Z6946 u85 85)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z2695 u120 120),(R Z5431 u22 22),Z7134⟩,⟨(R u27 Z1564 27),Z3074,(R (R Z6178 u10 10) u74 74),(R (R Z7268 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7344,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u37 (R u1 Z1672 1) 37),Z3201,(R Z6349 u85 85)⟩,⟨Z618,(R u44 Z2229 44),Z3495,(R Z6809 u85 85)⟩,⟨(R u27 Z945 27),Z2547,Z3875,Z6997⟩,⟨(R u91 Z1378 91),(R (R Z2804 u102 102) u117 117),(R (R Z5757 u36 36) u120 120),(R (R Z7184 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z7588 u85 85),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,Z1860,Z3266,Z6697⟩,⟨Z680,(R Z2353 u38 38),Z3632,Z6881⟩,⟨(R u88 Z1028 88),Z2582,Z5061,Z7034⟩,⟨(R u91 Z1423 91),Z2867,Z5851,(R (R (R Z7223 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z7737,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u103 (R u101 Z1998 101) 103),(R Z3314 u120 120),Z6742⟩,⟨(R u16 Z731 16),(R u103 Z2417 103),Z3691,(R (R Z6908 u10 10) u74 74)⟩,⟨Z1148,Z2647,(R Z5210 u22 22),Z7064⟩,⟨Z1519,(R u121 Z2976 121),Z6083,(R (R Z7252 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u27 Z528 27),Z7794,(R u27 Z528 27),(R u27 Z528 27)⟩,Z2117,Z3380,(R (R Z6761 u10 10) u74 74)⟩,⟨(R u65 Z859 65),(R u16 Z2450 16),Z3784,Z6954⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u37 Z2703 37),(R (R Z5444 u22 22) u36 36),Z7141⟩,⟨(R u91 Z1585 91),(R Z3102 u108 108),(R (R Z6190 u10 10) u74 74),(R (R Z7279 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7285 u10 10) u74 74),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1598 91),Z3172,(R (R Z6203 u10 10) u74 74)⟩,⟨⟨(R u91 Z558 91),Z7834,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z2165 u74 74) u108 108),Z3390,Z6769⟩,⟨(R (R Z906 u2 2) u22 22),(R u16 Z2455 16),Z3823,(R Z6963 u85 85)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2755,(R (R Z5466 u22 22) u36 36),Z7161⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7366,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1761 u97 97) u102 102),Z3240,Z6497⟩,⟨Z643,(R u44 Z2242 44),Z3538,Z6837⟩,⟨Z985,Z2557,Z4671,Z7007⟩,⟨(R u91 Z1384 91),Z2813,(R (R Z5770 u36 36) u120 120),(R (R Z7206 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z7618 u85 85),(R u72 Z184 72),(R u72 Z184 72)⟩,(R Z1869 u108 108),Z3279,Z6722⟩,⟨Z705,Z2374,Z3642,Z6893⟩,⟨(R Z1067 u22 22),Z2589,(R Z5089 u22 22),(R (R Z7042 u10 10) u74 74)⟩,⟨Z1447,(R u57 Z2925 57),Z6030,(R (R Z7239 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z7761,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3327,Z6747⟩,⟨Z744,(R u16 Z2439 16),Z3743,(R (R Z6914 u10 10) u74 74)⟩,⟨(R u88 Z1183 88),Z2658,Z5297,(R Z7104 u85 85)⟩,⟨Z1538,(R u57 (R u27 Z3003 27) 57),(R (R Z6101 u10 10) u74 74),(R (R Z7259 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z7290 u10 10) u74 74),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 Z1634 88),Z3179,(R (R Z6219 u10 10) u74 74)⟩,⟨⟨(R u16 Z582 16),Z7838,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u44 Z2175 44),Z3443,Z6778⟩,⟨Z929,(R Z2485 u80 80),Z3841,(R Z6969 u85 85)⟩,⟨Z1355,(R (R Z2778 u22 22) u38 38),(R (R Z5613 u36 36) u120 120),(R (R Z7174 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7394,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1787 u36 36) u39 39),Z3257,Z6570⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z2285 37),Z3574,Z6853⟩,⟨Z1005,Z2570,(R Z4981 u36 36),Z7024⟩,⟨(R u91 Z1390 91),(R Z2829 u39 39),(R (R Z5779 u36 36) u120 120),(R (R Z7213 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z7629 u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u103 (R u101 Z1985 101) 103),Z3291,Z6729⟩,⟨(R Z721 u80 80),(R (R Z2379 u102 102) u109 109),Z3661,Z6898⟩,⟨(R u88 Z1134 88),Z2595,(R Z5128 u36 36),(R (R Z7047 u10 10) u74 74)⟩,⟨(R Z1495 u85 85),(R u121 Z2933 121),(R Z6052 u85 85),(R (R Z7244 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),Z7782,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3353,(R (R Z6753 u10 10) u74 74)⟩,⟨(R Z775 u80 80),Z2443,Z3750,Z6926⟩,⟨(R u88 (R u72 Z1233 72) 88),Z2675,(R Z5377 u36 36),Z7128⟩,⟨Z1549,(R u121 (R u91 Z3038 91) 121),Z6163,(R (R Z7263 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7328 u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1650 88),Z3198,(R (R Z6224 u10 10) u74 74)⟩,⟨(R (R Z615 u74 74) u108 108),Z2222,Z3475,Z6804⟩,⟨Z933,(R u121 Z2523 121),Z3866,Z6992⟩,⟨(R u27 Z1367 27),(R (R Z2801 u117 117) u120 120),Z5736,(R (R Z7180 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7578 u85 85),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1847,Z3262,Z6669⟩,⟨(R u16 Z674 16),Z2329,Z3603,Z6874⟩,⟨Z1018,Z2579,(R (R Z5017 u36 36) u120 120),Z7028⟩,⟨(R u27 Z1402 27),Z2862,(R Z5848 u120 120),(R (R (R Z7219 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z7701,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,(R u103 (R u101 Z1995 101) 103),Z3303,Z6737⟩,⟨(R u16 Z726 16),(R Z2406 u39 39),Z3670,(R (R (R Z6904 u10 10) u74 74) u85 85)⟩,⟨Z1138,Z2642,(R Z5183 u120 120),(R (R Z7051 u10 10) u74 74)⟩,⟨Z1506,(R u57 Z2950 57),Z6067,(R (R Z7248 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z429 u10 10),Z7790,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u121 Z2100 121),Z3375,(R (R Z6758 u10 10) u74 74)⟩,⟨(R u16 (R Z803 u8 8) 16),(R u44 Z2447 44),Z3756,Z6950⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z2696 u120 120),(R Z5432 u22 22),Z7136⟩,⟨(R u27 Z1570 27),(R Z3099 u108 108),(R (R (R Z6181 u10 10) u74 74) u85 85),(R (R Z7269 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7349,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1712,Z3204,Z6393⟩,⟨Z634,(R u44 Z2230 44),Z3508,(R Z6812 u85 85)⟩,⟨(R u27 Z954 27),Z2551,Z3881,Z6999⟩,⟨(R u91 Z1379 91),(R (R Z2805 u102 102) u120 120),(R Z5758 u36 36),(R (R Z7185 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z7589 u85 85),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,(R Z1865 u108 108),Z3269,Z6709⟩,⟨(R u16 Z685 16),(R Z2355 u38 38),Z3633,Z6883⟩,⟨Z1031,Z2583,(R Z5078 u36 36),Z7036⟩,⟨(R u91 Z1424 91),Z2871,Z5852,(R (R (R Z7224 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7742,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u103 (R u101 Z1999 101) 103),(R Z3316 u120 120),Z6743⟩,⟨(R u16 Z732 16),Z2435,Z3692,(R (R Z6909 u10 10) u74 74)⟩,⟨Z1164,Z2651,(R (R Z5212 u22 22) u36 36),Z7085⟩,⟨(R Z1521 u22 22),(R u121 Z2977 121),Z6093,(R (R Z7253 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u91 Z541 91),Z7803,(R u91 Z541 91),(R u91 Z541 91)⟩,Z2122,Z3382,(R (R Z6762 u10 10) u74 74)⟩,⟨(R u65 Z866 65),(R u16 Z2451 16),Z3810,Z6957⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u37 Z2710 37),(R (R Z5454 u22 22) u36 36),Z7146⟩,⟨(R u91 Z1586 91),(R u121 Z3132 121),(R (R Z6194 u10 10) u74 74),(R (R Z7280 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z7286 u10 10) u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1606,Z3174,(R (R Z6209 u10 10) u74 74)⟩,⟨⟨Z560,Z7835,Z560,Z560⟩,(R (R Z2166 u74 74) u108 108),Z3403,Z6773⟩,⟨(R (R Z908 u2 2) u22 22),Z2464,Z3824,(R Z6965 u85 85)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z2774 u38 38),(R (R Z5490 u22 22) u120 120),Z7163⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7372,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1763 u97 97) u102 102),Z3245,Z6499⟩,⟨(R Z665 u69 69),(R u37 Z2278 37),Z3539,Z6840⟩,⟨Z989,Z2558,(R Z4911 u36 36),Z7010⟩,⟨(R u91 Z1385 91),Z2815,(R Z5771 u36 36),(R (R Z7207 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z7619 u85 85),(R u72 Z185 72),(R u72 Z185 72)⟩,(R Z1870 u108 108),Z3282,Z6725⟩,⟨Z706,(R (R Z2376 u102 102) u109 109),Z3645,Z6895⟩,⟨Z1068,Z2590,(R Z5090 u22 22),(R (R Z7043 u10 10) u74 74)⟩,⟨Z1455,(R u57 Z2929 57),(R (R Z6034 u10 10) u74 74),(R (R Z7240 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z7766,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3341,(R (R Z6748 u10 10) u74 74)⟩,⟨(R Z771 u80 80),(R u44 Z2440 44),Z3746,(R (R Z6915 u10 10) u74 74)⟩,⟨(R u88 Z1184 88),Z2660,(R Z5373 u36 36),(R Z7105 u85 85)⟩,⟨Z1539,(R u57 (R u27 Z3012 27) 57),(R (R Z6102 u10 10) u74 74),(R (R Z7260 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7292 u10 10) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u88 Z1641 88),Z3186,(R (R Z6220 u10 10) u74 74)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z7840,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R Z2219 u108 108),Z3446,Z6795⟩,⟨Z930,(R (R Z2486 u80 80) u108 108),Z3854,Z6986⟩,⟨(R Z1356 u74 74),(R (R Z2779 u22 22) u38 38),(R Z5710 u36 36),(R (R (R Z7175 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7554,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1788 u36 36) u39 39),Z3258,Z6593⟩,⟨(R (R Z670 u69 69) u109 109),(R u37 Z2287 37),Z3575,Z6857⟩,⟨(R Z1011 u24 24),Z2573,(R Z5008 u120 120),Z7025⟩,⟨(R u91 Z1393 91),(R u103 Z2852 103),(R Z5780 u36 36),(R (R Z7214 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7688,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u103 (R u101 Z1986 101) 103),Z3293,(R (R Z6731 u10 10) u74 74)⟩,⟨(R Z722 u74 74),(R (R Z2380 u102 102) u109 109),Z3663,Z6899⟩,⟨(R u88 Z1135 88),Z2600,(R (R Z5153 u36 36) u120 120),(R (R Z7048 u10 10) u74 74)⟩,⟨(R Z1498 u85 85),(R u121 Z2936 121),Z6058,(R (R Z7245 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z7783,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R u103 (R u72 Z2044 72) 103),Z3359,(R (R Z6754 u10 10) u74 74)⟩,⟨(R u16 (R Z799 u8 8) 16),(R u16 Z2444 16),Z3752,Z6927⟩,⟨(R u88 (R u72 Z1235 72) 88),Z2677,(R (R Z5378 u36 36) u120 120),Z7129⟩,⟨Z1551,(R u121 (R u91 Z3040 91) 121),(R (R Z6169 u10 10) u74 74),(R (R Z7266 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7331 u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R Z1655 u80 80),Z3199,(R (R Z6225 u10 10) u74 74)⟩,⟨(R (R Z616 u80 80) u108 108),(R u44 Z2224 44),Z3489,(R Z6807 u85 85)⟩,⟨Z935,(R u121 Z2529 121),Z3868,Z6993⟩,⟨(R u27 Z1368 27),(R (R (R Z2802 u102 102) u117 117) u120 120),Z5737,(R (R Z7182 u10 10) u74 74)⟩⟩,⟨⟨⟨Z139,(R Z7579 u85 85),Z139,Z139⟩,Z1848,Z3263,Z6683⟩,⟨(R u16 Z675 16),(R Z2350 u38 38),Z3613,Z6875⟩,⟨(R u88 Z1026 88),Z2580,(R Z5018 u36 36),Z7029⟩,⟨(R u91 Z1421 91),Z2864,(R Z5849 u120 120),(R (R (R Z7221 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),Z7703,(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,(R u103 (R u101 Z1996 101) 103),Z3306,Z6738⟩,⟨(R u16 Z728 16),(R Z2407 u39 39),Z3689,(R (R Z6906 u10 10) u74 74)⟩,⟨Z1140,Z2644,Z5184,(R (R Z7052 u10 10) u74 74)⟩,⟨Z1507,(R u121 Z2973 121),Z6078,(R (R Z7249 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z7792,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z2106 121),Z3376,(R (R Z6759 u10 10) u74 74)⟩,⟨Z830,(R u44 (R u16 Z2448 16) 44),Z3757,Z6951⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z2698 u120 120),(R (R Z5433 u22 22) u36 36),Z7139⟩,⟨(R u91 Z1580 91),Z3100,(R (R (R Z6182 u10 10) u74 74) u85 85),(R (R Z7270 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7360,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),Z3207,(R Z6405 u85 85)⟩,⟨Z639,(R u44 Z2233 44),Z3517,(R Z6815 u85 85)⟩,⟨(R u91 Z971 91),Z2552,Z3891,Z7003⟩,⟨(R u91 Z1380 91),Z2806,(R Z5761 u36 36),(R (R Z7186 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z7594 u85 85),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,(R Z1866 u108 108),Z3275,Z6713⟩,⟨(R u16 Z686 16),Z2367,Z3635,(R (R Z6884 u10 10) u74 74)⟩,⟨(R u88 Z1034 88),Z2584,Z5083,(R (R Z7037 u10 10) u74 74)⟩,⟨(R u91 Z1427 91),Z2873,(R (R Z5961 u10 10) u74 74),(R (R (R Z7225 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨Z300,Z7743,Z300,Z300⟩,(R u103 (R u101 Z2000 101) 103),Z3317,Z6744⟩,⟨(R u16 Z733 16),(R u44 Z2436 44),Z3694,(R (R Z6911 u10 10) u74 74)⟩,⟨Z1168,Z2652,(R Z5221 u22 22),Z7086⟩,⟨(R Z1525 u22 22),(R u121 Z2979 121),Z6094,(R (R Z7254 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u91 Z546 91),Z7806,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u44 Z2128 44),Z3384,(R (R Z6763 u10 10) u74 74)⟩,⟨Z883,(R u44 Z2452 44),Z3811,(R Z6960 u85 85)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u37 Z2716 37),(R (R Z5460 u22 22) u120 120),Z7158⟩,⟨(R u91 Z1591 91),(R u121 Z3138 121),(R (R Z6198 u10 10) u74 74),(R (R Z7281 u10 10) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14965 ok14965)
