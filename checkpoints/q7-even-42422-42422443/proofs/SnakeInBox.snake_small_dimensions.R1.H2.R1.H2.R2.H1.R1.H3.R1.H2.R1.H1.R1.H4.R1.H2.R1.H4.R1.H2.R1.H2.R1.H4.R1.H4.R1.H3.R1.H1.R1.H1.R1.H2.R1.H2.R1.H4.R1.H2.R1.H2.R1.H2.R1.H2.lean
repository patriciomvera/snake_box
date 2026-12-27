import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s24665 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 107213659177000) (lf 155655) (lf 155655)) (node (lf 88521357631633) (lf 936847138313863182) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228341791) (lf 7674728324857902694426) (lf 4228341791) (lf 4228341791)) (lf 69826572574767)) (node (node (lf 7526974222789667537028) (lf 1026927929504596020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959808045) (lf 990879885126164512) (lf 3959808045) (lf 3959808045)) (node (lf 1794253) (lf 8117459208518689669180) (lf 1794253) (lf 1794253)) (lf 16846250171)) (node (node (lf 7822122132367603810436) (lf 864790094165835828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 1112510068198965328) (lf 864788446912544936) (lf 864788446912544936)) (lf 16443416725) (lf 3522835)) (node (node (lf 33537050976269) (lf 9297996777246626889772) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 7231862345302922264590) (lf 1531963) (lf 1531963)) (lf 15369789603) (lf 3424585))) (node (node (node (lf 1335443) (lf 13087408240) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 882803943187972116) (lf 6644080675) (lf 6644080675)) (node (lf 11806208975238779568160) (lf 8117360113933724549152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 811059)) (node (node (lf 7600842271574581174410) (lf 1135014321366990912) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941055082509) (lf 990890335318802468) (lf 26941055082509) (lf 26941055082509)) (lf 1679557) (lf 2072765)) (node (node (lf 10330428900450345598996) (lf 138548129792112) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 5903651734897633214476) (lf 33538661720085) (lf 33538661720085)) (lf 1794139) (lf 3293467)) (node (node (lf 121506840682645) (lf 864793389479493690) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 8117504219226196017166) (lf 68723839311931) (lf 68723839311931)) (lf 16443547845) (lf 3244381))) (node (node (node (lf 2617368583) (lf 878300893853155356) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 792718200235491354) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953460897) (lf 8781641058972081029152) (lf 12953460897) (lf 12953460897)) (lf 8389566565)) (node (node (lf 114910844690577) (lf 138551552344184) (lf 114910844690577) (lf 114910844690577)) (node (lf 7449468943) (lf 882808893070671932) (lf 7449468943) (lf 7449468943)) (lf 1695943) (lf 2081020)) (node (node (lf 1515673) (lf 810733702350274588) (lf 1515673) (lf 1515673)) (node (lf 417815) (lf 7674584201973245181964) (lf 417815) (lf 417815)) (lf 53332555816989) (lf 3195179)) (node (node (lf 34636696870927) (lf 806232303625043980) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714816837451367415836) (lf 7231916391796985692180) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1884388) (lf 3457393))) (node (node (node (lf 11342651537) (lf 1135014319756378152) (lf 11342651537) (lf 11342651537)) (node (lf 15503515783) (lf 806234503990509600) (lf 15503515783) (lf 15503515783)) (node (lf 6912925767) (lf 7231970450385677025328) (lf 6912925767) (lf 6912925767)) (lf 2023655)) (node (node (lf 29139004497941) (lf 837756401773658142) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 1112510067393658948) (lf 35737416622121) (lf 35737416622121)) (lf 5839151123) (lf 3383707)) (node (node (lf 18143888236565) (lf 954849990474891294) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361316282518) (lf 8781541968785162420236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1135028616360984732) (lf 3522875)) (node (node (lf 10671579279) (lf 806229005224329230) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472861) (lf 6936696432321592819738) (lf 139101174472861) (lf 139101174472861)) (lf 16846282987) (lf 3219847)))) (node (node (node (node (lf 1161964990027153414) (lf 107214061830190) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 106113677893785) (lf 990890333842407438) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 8117459189826991996954) (lf 12953575599) (lf 12953575599)) (lf 110621361578709332299202606)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 1342130966160048162) (lf 792723697793630244) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794255) (lf 8781641074365243818044) (lf 1794255) (lf 1794255)) (lf 1711436586065756252)) (node (node (lf 7822230220957885309060) (lf 954865385248292922) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446778294416) (lf 1071977664975962163) (lf 864788446778294416) (lf 864788446778294416)) (lf 1761491) (lf 3277077)) (node (node (lf 88521223397525) (lf 810743597954924590) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 7674638246268285353998) (lf 105016045559963) (lf 105016045559963)) (lf 55531981545509) (lf 3260747))) (node (node (node (lf 1155205) (lf 138551552508028) (lf 1155205) (lf 1155205)) (node (lf 1351717) (lf 936830091722645524) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 7674692299359418548256) (lf 106115691421873) (lf 106115691421873)) (lf 2007251)) (node (node (lf 114908697059469) (lf 116561319755860) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686309) (lf 882803945067020336) (lf 11879686309) (lf 11879686309)) (lf 1679501) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 6346391615862070296604) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 7305604284502109274124) (lf 103916265447573) (lf 103916265447573)) (lf 6107586587) (lf 3211553)) (node (node (lf 103914386137229) (lf 98415686901772) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 7231817312605183361044) (lf 33539064438813) (lf 33539064438813)) (lf 15369543845) (lf 3440993))) (node (node (node (lf 1171591) (lf 963877533110681628) (lf 1171591) (lf 1171591)) (node (lf 8412490009117514285188) (lf 1112492472388780058) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7231970443788607258660) (lf 1614019) (lf 1614019)) (lf 7852433461)) (node (node (lf 1812127763) (lf 810733704497758236) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 936852081955274803) (lf 105015240155279) (lf 105015240155279)) (lf 1695887) (lf 2080960)) (node (node (lf 10404224882845128286226) (lf 837755300114546716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 8117360102938608271372) (lf 1564857) (lf 1564857)) (lf 68725718556701) (lf 3326251)) (node (node (lf 88521357615255) (lf 882803942651101196) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187741) (lf 7231970434992514236436) (lf 106115557187741) (lf 106115557187741)) (lf 1884328) (lf 3473779))) (node (node (node (lf 92369178378372) (lf 878307491996762156) (lf 92369178378372) (lf 92369178378372)) (node (lf 1333096279248805926) (lf 846775146974248992) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1035941177349128326) (lf 7674728336952530599984) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307161144)) (node (node (lf 10182836931263069331474) (lf 810742500590780460) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 62126769446957) (lf 1112519962998456388) (lf 62126769446957) (lf 62126769446957)) (lf 8043744303020015894674) (lf 3195149)) (node (node (lf 15944730714125) (lf 954855486422417448) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 7305577264003856629774) (lf 4362543145) (lf 4362543145)) (lf 119861130412190) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 738668407637180430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 8117288053041151606810) (lf 139100905906333) (lf 139100905906333)) (lf 16980418733) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 105562781081664) (lf 1335429) (lf 1335429)) (node (lf 725166411895472272) (lf 720657307662549012) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12819325087) (lf 6493992592248802672672) (lf 12819325087) (lf 12819325087)) (lf 1144045712696787118)) (node (node (lf 1216014783430647814) (lf 107214866874426) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1417261) (lf 882803944261713956) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 8781587035567761784900) (lf 1925315) (lf 1925315)) (lf 2072827)) (node (node (lf 10671562903) (lf 1135009370343440442) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 8781289767206029213708) (lf 417827) (lf 417827)) (lf 14430036119) (lf 3424537)) (node (node (lf 86322065875085) (lf 864786793483468846) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 7674692289463813898254) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1876195) (lf 3211601))) (node (node (node (lf 10000375941) (lf 783709907374686232) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 990890334245060628) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 7674728328156437577760) (lf 12953575585) (lf 12953575585)) (lf 1859763)) (node (node (lf 97317584773263) (lf 13087211616) (lf 97317584773263) (lf 97317584773263)) (node (lf 12684992677) (lf 1112497971423395888) (lf 12684992677) (lf 12684992677)) (lf 5436465167) (lf 2089211)) (node (node (lf 10805780629) (lf 6862963500321660567580) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 7231844329804901122060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16846135515) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 135801497608240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 7231844334202947633172) (lf 35738221977629) (lf 35738221977629)) (lf 16040911075) (lf 3391845))) (node (node (node (lf 10134610055) (lf 107212853674012) (lf 10134610055) (lf 10134610055)) (node (lf 3154452519) (lf 1112497969947000858) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 7674728330355460833316) (lf 1613893) (lf 1613893)) (lf 16443547861)) (node (node (lf 10403094675) (lf 85771571429404) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 990895278289027123) (lf 131404458745999) (lf 131404458745999)) (lf 1513271053890756686) (lf 3227907)) (node (node (lf 102815008792731) (lf 1134992876326813724) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 7674692288364302270476) (lf 1564851) (lf 1564851)) (lf 12839492374438441811996) (lf 3211569)) (node (node (lf 88521357582479) (lf 936847138179645452) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 8117450179329202356244) (lf 103916399599773) (lf 103916399599773)) (lf 8255299691) (lf 3375481))) (node (node (node (lf 1171595) (lf 878300895061114926) (lf 1171595) (lf 1171595)) (node (lf 1384615) (lf 1112496870838009888) (lf 1384615) (lf 1384615)) (node (lf 22012362822) (lf 8117459201921619902512) (lf 22012362822) (lf 22012362822)) (lf 8523833435)) (node (node (lf 86321931657363) (lf 94567664582700) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678124) (lf 990900775847247923) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14832804051) (lf 3326221)) (node (node (lf 51129237069837) (lf 783720899605282860) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 7305604285601620901902) (lf 8120639529) (lf 8120639529)) (lf 53332555735073) (lf 3547567)) (node (node (lf 53330676293663) (lf 846754799298174990) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401632412) (lf 7674584209669826576410) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 138554170441900) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 13087408224) (lf 1335431) (lf 1335431)) (node (lf 864779649611399312) (lf 792714901700608020) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 17114325151) (lf 7674584212968361459744) (lf 17114325151) (lf 17114325151)) (lf 202317723713584)) (node (node (lf 113810124972175) (lf 107215269396544) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094009381) (lf 936838887815667748) (lf 4094009381) (lf 4094009381)) (node (lf 14832771277) (lf 8781641079862801956934) (lf 14832771277) (lf 14832771277)) (lf 16980598973)) (node (node (lf 7895918115861830975622) (lf 116557897007188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 7231790286609372577804) (lf 1466531) (lf 1466531)) (lf 1753300) (lf 3162395)) (node (node (lf 121506572230797) (lf 864790090944610356) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 8781532962685419290638) (lf 1548349) (lf 1548349)) (lf 15369789605) (lf 3424597))) (node (node (node (lf 13221666949) (lf 107212585041944) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370633253) (lf 806232304564568090) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953559201) (lf 8117459193125526880288) (lf 12953559201) (lf 12953559201)) (lf 8389599349)) (node (node (lf 97317584773261) (lf 1144039662764933220) (lf 97317584773261) (lf 97317584773261)) (node (lf 1433647) (lf 990888681219186736) (lf 1433647) (lf 1433647)) (lf 14027448519) (lf 2089151)) (node (node (lf 1253525) (lf 783712103512260636) (lf 1253525) (lf 1253525)) (node (lf 466995) (lf 8781370831999322030092) (lf 466995) (lf 466995)) (lf 1794203) (lf 3457321)) (node (node (lf 8117414157133615890572) (lf 806222408020246540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 8781370836397368541204) (lf 68723570745373) (lf 68723570745373)) (lf 16040911015) (lf 3211631))) (node (node (node (lf 10268844167) (lf 783713205909569566) (lf 10268844167) (lf 10268844167)) (node (lf 15503532199) (lf 990876586591281178) (lf 15503532199) (lf 15503532199)) (node (lf 954875284410613892) (lf 8117459195324550135844) (lf 954875284410613892) (lf 954875284410613892)) (lf 1040503)) (node (node (lf 7748434236364146507923) (lf 1144000076923781148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410574) (lf 1112497972765573188) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 114912791199888) (lf 3326211)) (node (node (lf 8043618172539944263818) (lf 6862963501421172195358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 8117450174931155845132) (lf 1564823) (lf 1564823)) (lf 995415378645057692) (lf 3359031)) (node (node (lf 12819112095) (lf 1071955127001006092) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138589) (lf 8117504222524730900500) (lf 106115557138589) (lf 106115557138589)) (lf 1958123) (lf 3473785))) (node (node (node (lf 17985536013) (lf 878304193998700596) (lf 17985536013) (lf 17985536013)) (node (lf 1384613) (lf 1112497970349654048) (lf 1384613) (lf 1384613)) (node (lf 876635) (lf 7674728343549600366652) (lf 876635) (lf 876635)) (lf 16980599019)) (node (node (lf 117108525703317) (lf 864786795630952494) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783057) (lf 1071965574978715718) (lf 106114751783057) (lf 106114751783057)) (lf 16443482325) (lf 3260687)) (node (node (lf 51129505521685) (lf 810742497369554988) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 7305631307199385174030) (lf 12416622745) (lf 12416622745)) (lf 1585320401323032608) (lf 3260741)) (node (node (lf 10625612834976808796184) (lf 891790796242968590) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 8117360110635189665818) (lf 4362592315) (lf 4362592315)) (lf 138553767592108) (lf 107212853870620))))) (node (node (node (node (node (lf 286727) (lf 94567664803884) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 936826795805245454) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 8117450182627737239578) (lf 8523341883) (lf 8523341883)) (lf 61030076833839)) (node (node (lf 7527046280383705464964) (lf 107214464221236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7181033517) (lf 990890335050367008) (lf 7181033517) (lf 7181033517)) (node (lf 1925325) (lf 8781541995173441486908) (lf 1925325) (lf 1925325)) (lf 16846119099)) (node (node (lf 7822230220957885309074) (lf 98965710962740) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 797232803100295312) (lf 1071971067906097203) (lf 797232803100295312) (lf 797232803100295312)) (lf 9003002017000365523092) (lf 3178773)) (node (node (lf 51129237020685) (lf 864785692898099244) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124059) (lf 7674584203072756809742) (lf 4094124059) (lf 4094124059)) (lf 15504007331) (lf 3162443))) (node (node (node (lf 1597587) (lf 9664815224) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1112496870032703508) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779502624) (lf 8781442900588476366880) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 679987)) (node (node (lf 7600842271574514024582) (lf 116561319559252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 1071946878650048548) (lf 33538393350157) (lf 33538393350157)) (lf 13758931085) (lf 16980353213)) (node (node (lf 1261038683667218452) (lf 138548129792120) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 93091568025198314593337380) (lf 6493947545257412608012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241869907) (lf 3326235)) (node (node (lf 103914654638221) (lf 954865383637680186) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 8781587005880947834894) (lf 33539064504365) (lf 33539064504365)) (lf 16443547813) (lf 3277149))) (node (node (node (lf 4764852231) (lf 878304192388087836) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 806241100657721370) (lf 125906229502117) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 7231916400593078714404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389566549)) (node (node (lf 7674638256168252850316) (lf 954846693550620696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91277957943850287122137102) (lf 1112496872717058108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16040714439) (lf 17047716032)) (node (node (lf 1269787) (lf 810733702887145500) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 7231916387398939181068) (lf 516135) (lf 516135)) (lf 68725987057749) (lf 3244331)) (node (node (lf 86440483642843358226989070) (lf 806234502648332300) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 95509714830349899516968988) (lf 7305703368091958116372) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15436906664) (lf 3482023))) (node (node (node (lf 756688309946728580) (lf 783720902490964012) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1384489) (lf 792721498770374688) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 7305757426680649449520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023639)) (node (node (lf 46731190542357) (lf 86871083253790) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 1071964470836232243) (lf 62125695688745) (lf 62125695688745)) (lf 14430150867) (lf 3424519)) (node (node (lf 18143888236557) (lf 783718701655769128) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 8117504218126684389388) (lf 4362543157) (lf 4362543157)) (lf 17114521759) (lf 3178813)) (node (node (lf 12819095707) (lf 720654009127665678) (lf 12819095707) (lf 12819095707)) (node (lf 103915996946589) (lf 7231844337501482516506) (lf 103915996946589) (lf 103915996946589)) (lf 16980467941) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 107214464483380) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 1071934784022142990) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 8781541976481743814682) (lf 12953575583) (lf 12953575583)) (lf 140203773452463)) (node (node (lf 25840603750407) (lf 954870335869190202) (lf 25840603750407) (lf 25840603750407)) (node (lf 1342130966965370924) (lf 806241101328810020) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925327) (lf 7674737355146901635140) (lf 1925327) (lf 1925327)) (lf 1711436586065756220)) (node (node (lf 2080579607) (lf 102264245846074) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 7231763265011608305676) (lf 1466419) (lf 1466419)) (lf 14430134471) (lf 3293461)) (node (node (lf 88521223397517) (lf 7084387489496965791790) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 8117360104038119899150) (lf 138001394393243) (lf 138001394393243)) (lf 64328208785445) (lf 3293515))) (node (node (node (lf 1220741) (lf 139647641542782) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 936847138716516372) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575613) (lf 8117414157129253093408) (lf 12953575613) (lf 12953575613)) (lf 2007219)) (node (node (lf 10805715087) (lf 1135023667417153620) (lf 10805715087) (lf 10805715087)) (node (lf 12685025453) (lf 1112496871911751728) (lf 12685025453) (lf 12685025453)) (lf 1695823) (lf 1720444884832141374)) (node (node (lf 10268893333) (lf 6420178592157042720796) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 7674539165976971395084) (lf 103915996881045) (lf 103915996881045)) (lf 8255135771) (lf 3244321)) (node (node (lf 121506572181645) (lf 135799215906830) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 7674539170375017906196) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3490145))) (node (node (node (lf 1237127) (lf 107212853477404) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 882803943590625306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 7305757420083579682852) (lf 1630403) (lf 1630403)) (lf 16980549861)) (node (node (lf 5570256915) (lf 837755302262030364) (lf 5570256915) (lf 5570256915)) (node (lf 131404458762415) (lf 936852088599216188) (lf 131404458762415) (lf 131404458762415)) (lf 16040714383) (lf 2064576)) (node (node (lf 10404368998033204142098) (lf 864776896805077020) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515687) (lf 8781442889593360089100) (lf 1515687) (lf 1515687)) (lf 12839366271999406669852) (lf 3408175)) (node (node (lf 88521357615247) (lf 1112496869495832588) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 7674692292762348781588) (lf 139101174472891) (lf 139101174472891)) (lf 1867944) (lf 3506547))) (node (node (node (lf 92369178460294) (lf 954870334929666092) (lf 92369178460294) (lf 92369178460294)) (node (lf 11342766245) (lf 882793492458659872) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 8117450194722365145136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056315)) (node (node (lf 10182981046451145187346) (lf 837764098355052588) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 62126769446953) (lf 936857579513495603) (lf 62126769446953) (lf 62126769446953)) (lf 1744981) (lf 3244301)) (node (node (lf 33537051025429) (lf 6641611587432091074604) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543129) (lf 7674512145478718750734) (lf 4362543129) (lf 4362543129)) (lf 139652608213150) (lf 3375425)) (node (node (lf 1318945) (lf 806234502782550030) (lf 1318945) (lf 1318945)) (node (lf 7084401006900703232156) (lf 8781370839695903424538) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15369609389) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 107215269789760) (lf 1597573) (lf 1597573)) (node (lf 864779649745649816) (lf 806232304161914900) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 6936714450018637217824) (lf 17114325179) (lf 17114325179)) (lf 1144045712428351662)) (node (node (lf 1216014783430770703) (lf 107214866939962) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288703013) (lf 1112496871106445348) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 8781641078763290329156) (lf 1925339) (lf 1925339)) (lf 16980599005)) (node (node (lf 14429659287) (lf 105562780729408) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 5682263784414951669772) (lf 417811) (lf 417811)) (lf 14430134471) (lf 3473689)) (node (node (lf 103914386186389) (lf 954858786031042606) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 7305793436785970806798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15369789637) (lf 3293521))) (node (node (node (lf 11074117765) (lf 878297595049787416) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418941878306) (lf 1071938082557026324) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115557171377) (lf 8117450185926272122912) (lf 106115557171377) (lf 106115557171377)) (lf 1728691)) (node (node (lf 10805715085) (lf 138551552344160) (lf 10805715085) (lf 10805715085)) (node (lf 11611185293) (lf 936845484885434416) (lf 11611185293) (lf 11611185293)) (lf 7449731143) (lf 17114816703)) (node (node (lf 101715631349909) (lf 7084324429206577840156) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 7305631306099873546252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832853147) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 98418102820912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 7305631310497920057364) (lf 68723839311925) (lf 68723839311925)) (lf 15504007367) (lf 3457381))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 936833390257528858) (lf 6912548903) (lf 6912548903)) (node (lf 6778691653) (lf 8117450188125295378468) (lf 6778691653) (lf 6778691653)) (lf 16443547829)) (node (node (lf 14161191059) (lf 85771571560476) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969049742) (lf 1071960072789655603) (lf 855780697969049742) (lf 855780697969049742)) (lf 14027440332) (lf 3260675)) (node (node (lf 120407194837147) (lf 7822176178857304195102) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 8117414146134136815628) (lf 1466535) (lf 1466535)) (lf 121510330736797) (lf 3309873)) (node (node (lf 10805829783) (lf 1112503466565697548) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 8781532965983954173972) (lf 139100906021037) (lf 139100906021037)) (lf 909419) (lf 3408249))) (node (node (node (lf 1269899) (lf 95666840666158) (lf 1269899) (lf 1269899)) (node (lf 11879653541) (lf 891800691847618592) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 8781541988576371720240) (lf 745551) (lf 745551)) (lf 8523833403)) (node (node (lf 99516071190675) (lf 94567664648236) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661736) (lf 990900781685899334) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14295916741) (lf 3162383)) (node (node (lf 51131384569883) (lf 783720900679024684) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 7674539167076483022862) (lf 8120639513) (lf 8120639513)) (lf 193520556802128) (lf 3178821)) (node (node (lf 53328528777241) (lf 846775145766289422) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 7231916395095520575514) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 128658162942124) (lf 83572548526104)))) (node (node (node (node (lf 1597575) (lf 125357412974692) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 806241100255068180) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7231916398394055458848) (lf 1581121) (lf 1581121)) (lf 202317723467824)) (node (node (lf 6420178585566483398790) (lf 1026927930309902400) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3020201997) (lf 936847139790258212) (lf 3020201997) (lf 3020201997)) (node (lf 1712333) (lf 8781641085360360095824) (lf 1712333) (lf 1712333)) (lf 2072821)) (node (node (lf 1253401) (lf 1135023663994601556) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 7305577262904345001996) (lf 1466515) (lf 1466515)) (lf 14363033752) (lf 3195163)) (node (node (lf 121508719730843) (lf 864790092018352180) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 7674737325460087685134) (lf 35738222026805) (lf 35738222026805)) (lf 2007269) (lf 3473751))) (node (node (node (lf 13221798021) (lf 107212585173016) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063587) (lf 1112477079225761818) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 8781541979780278698016) (lf 106115288670369) (lf 106115288670369)) (lf 8121131109)) (node (node (lf 11879587985) (lf 1135033563021803622) (lf 11879587985) (lf 11879587985)) (node (lf 3288719375) (lf 990890336124108848) (lf 3288719375) (lf 3288719375)) (lf 1712335) (lf 17114816751)) (node (node (lf 12416393365) (lf 783712104586002460) (lf 12416393365) (lf 12416393365)) (node (lf 516153) (lf 6936714439023520940044) (lf 516153) (lf 516153)) (lf 14698569883) (lf 3506473)) (node (node (lf 1302559) (lf 806225706555179020) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 6493992585651732906004) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15503777959) (lf 3285391))) (node (node (node (lf 11342585991) (lf 837756401438113822) (lf 11342585991) (lf 11342585991)) (node (lf 11745419427) (lf 1071941381091909658) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 8781541981979301953572) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974951)) (node (node (lf 1220629) (lf 756691608480841758) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 936856486645727300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027440272) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 774706004842872862) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023615) (lf 8781532961585907662860) (lf 2023615) (lf 2023615)) (lf 1135028616763703452) (lf 3424567)) (node (node (lf 87421577519247) (lf 666610813599121422) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 8781587009179482718228) (lf 139101174472885) (lf 139101174472885)) (lf 1925347) (lf 3506553))) (node (node (node (lf 147337511141389) (lf 878307492533633076) (lf 147337511141389) (lf 147337511141389)) (node (lf 12416589993) (lf 936836688792412192) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 8117450201319434911804) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980599003)) (node (node (lf 117110136316053) (lf 95667176079406) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 1112519963132674118) (lf 106114751766697) (lf 106114751766697)) (lf 14832803989) (lf 3293455)) (node (node (lf 33537319477261) (lf 9297969755648862617644) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 7674566188674247294990) (lf 12953526441) (lf 12953526441)) (lf 6913040483) (lf 3342661)) (node (node (lf 10625756950164884652056) (lf 891811142040076302) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 7231970438291049119770) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 86871083409438))))) (node (node (node (node (node (lf 286739) (lf 107213927612460) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 1112503466699915278) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 8781532969282489057306) (lf 8523341871) (lf 8523341871)) (lf 110620845065368920025317422)) (node (node (lf 7527046286980976582794) (lf 107214464286772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7181131821) (lf 1071944679626792992) (lf 7181131821) (lf 7181131821)) (node (lf 1679499) (lf 8117504244514963456060) (lf 1679499) (lf 1679499)) (lf 9372081034554964132026)) (node (node (lf 7822230218758660702340) (lf 98965711093812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544912) (lf 1071971072536854608) (lf 864788446912544912) (lf 864788446912544912)) (lf 1761367) (lf 3195157)) (node (node (lf 51131384569877) (lf 9298023798844391161900) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341787) (lf 7231916388498450808846) (lf 4228341787) (lf 4228341787)) (lf 8634112179769926238370) (lf 3195211))) (node (node (node (lf 1597603) (lf 13087408248) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 891794094777851924) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238511067168) (lf 7231970441589584003104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 111830139851395718072385586)) (node (node (lf 9731956877) (lf 1026937276360065108) (lf 9731956877) (lf 9731956877)) (node (lf 33538124849165) (lf 846773490995847216) (lf 33538124849165) (lf 33538124849165)) (lf 1810637) (lf 16980549853)) (node (node (lf 1261038684137005078) (lf 6346391613663047041048) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 93091568025198314593337364) (lf 6936669403027247153164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8255152219) (lf 3440927)) (node (node (lf 121506840682637) (lf 1135009369001033786) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 5903651739295679725588) (lf 33539064504349) (lf 33539064504349)) (lf 15369543845) (lf 3342685))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 846761396367941658) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 7305703376888051138596) (lf 565315) (lf 565315)) (lf 8389566517)) (node (node (lf 1204243) (lf 711654512695427100) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 891816085010481203) (lf 97318524477583) (lf 97318524477583)) (lf 13893165199) (lf 17047716032)) (node (node (lf 32437673631771) (lf 7084387479601361141788) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 7305703363693911605260) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332555767837) (lf 3260715)) (node (node (lf 10551816850933027094542) (lf 806241099718197260) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 106115557187765) (lf 7674638249566820237332) (lf 106115557187765) (lf 106115557187765)) (lf 15436906664) (lf 3539313))) (node (node (node (lf 83572548485252) (lf 878300894926897196) (lf 83572548485252) (lf 83572548485252)) (node (lf 26940786663461) (lf 806241101060374560) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575865442498) (lf 7674692308155511570480) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 206716307161204)) (node (node (lf 46732801155093) (lf 837761899331797032) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 1071964475467087940) (lf 62126769446959) (lf 62126769446959)) (lf 14698586323) (lf 3490055)) (node (node (lf 33537319477275) (lf 810740299420041256) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 8781587004781436207116) (lf 3825639449) (lf 3825639449)) (lf 17114456223) (lf 3277117)) (node (node (lf 10671546511) (lf 806232303759261710) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 7305631313796454940698) (lf 139100905971885) (lf 139100905971885)) (lf 15772459181) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 102264246198330) (lf 1138821) (lf 1138821)) (node (lf 106113677861009) (lf 1071955127135223822) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 8117504225823265783834) (lf 17114341567) (lf 17114341567)) (lf 1144045712696983758)) (node (node (lf 1215997190170861574) (lf 107214866743354) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1342130966965354530) (lf 846766893926080548) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695883) (lf 8781541999571487998020) (lf 1695883) (lf 1695883)) (lf 14020088513050675216444)) (node (node (lf 2080563219) (lf 1035930178541109306) (lf 2080563219) (lf 2080563219)) (node (lf 434227) (lf 7305550241306580729868) (lf 434227) (lf 434227)) (lf 1761479) (lf 3326229)) (node (node (lf 103914654638235) (lf 837765195719196718) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001528610971) (lf 7231970431693979353102) (lf 138001528610971) (lf 138001528610971)) (lf 1603345245797105732) (lf 3342667))) (node (node (node (lf 1351813) (lf 139651064135806) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 1112503467102568468) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 8781496943784004911136) (lf 106115691323553) (lf 106115691323553)) (lf 2023603)) (node (node (lf 11879456911) (lf 1144030866671910996) (lf 11879456911) (lf 11879456911)) (node (lf 11879686285) (lf 891809487940640816) (lf 11879686285) (lf 11879686285)) (lf 5436465223) (lf 1720444884563640382)) (node (node (lf 10805780631) (lf 6862900449926877265948) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460773) (lf 8117261023746805940236) (lf 134702859460773) (lf 134702859460773)) (lf 1810651) (lf 3277089)) (node (node (lf 121508719730837) (lf 135800021213210) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 8117261028144852451348) (lf 68723570860061) (lf 68723570860061)) (lf 61029808365639) (lf 3514795))) (node (node (node (lf 1368199) (lf 1035935127148740636) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 891797393312735258) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7674692301558441803812) (lf 1728707) (lf 1728707)) (lf 16980549845)) (node (node (lf 82814444134824463330082835) (lf 864776900026302492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403519221903) (lf 936852084572684348) (lf 131403519221903) (lf 131403519221903)) (lf 1712209) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 864776897878818844) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515671) (lf 7231970430594467725324) (lf 1515671) (lf 1515671)) (lf 12839492374438441861148) (lf 3440943)) (node (node (lf 105014166282395) (lf 891789696731340812) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 8117414150532183326740) (lf 103916399665309) (lf 103916399665309)) (lf 1925227) (lf 3539315))) (node (node (node (lf 92369178460292) (lf 1026927928967725100) (lf 92369178460292) (lf 92369178460292)) (node (lf 11342766245) (lf 882803943993278496) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 8781532981377116962864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523849851)) (node (node (lf 10182981059645553156114) (lf 864785696119324716) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11215908654132681343016) (lf 936857586157355078) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 51132995510293) (lf 3260685)) (node (node (lf 51129237069845) (lf 6862972516317008347180) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 5903651735997144842254) (lf 8120705081) (lf 8120705081)) (lf 139652608147614) (lf 3440961)) (node (node (lf 35736342749209) (lf 792711603165724686) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697964) (lf 7231862351899992031258) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16980222125) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 116561319952468) (lf 1138823) (lf 1138823)) (node (lf 864779649745649808) (lf 738671706172063764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819226783) (lf 7231862355198526914592) (lf 12819226783) (lf 12819226783)) (lf 62129856716849)) (node (node (lf 9961593105864873598982) (lf 1135014320964337722) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094042157) (lf 891802890870874148) (lf 4094042157) (lf 4094042157)) (node (lf 1794187) (lf 8117504250012521594950) (lf 1794187) (lf 1794187)) (lf 16980598973)) (node (node (lf 10671546515) (lf 105562780926016) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 5903624713299868942348) (lf 1482931) (lf 1482931)) (lf 14430036119) (lf 3490073)) (node (node (lf 121506572230805) (lf 1135002771931398190) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 7674728318260832927758) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15369789605) (lf 3342673))) (node (node (node (lf 13221601413) (lf 878300893584719896) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923201055662114) (lf 1071955127537877012) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115557105825) (lf 8781532972581023940640) (lf 106115557105825) (lf 106115557105825)) (lf 9224480056518695862450)) (node (node (lf 11879456909) (lf 125357412712548) (lf 11879456909) (lf 11879456909)) (node (lf 12684992653) (lf 936847140595564592) (lf 12684992653) (lf 12684992653)) (lf 5302181903) (lf 2089199)) (node (node (lf 10805780629) (lf 7822194192156302082076) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 7674566187574735667212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1794259) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 135802302988339) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 7674566191972782178324) (lf 68723570810925) (lf 68723570810925)) (lf 15504007335) (lf 3506533))) (node (node (node (lf 13355835527) (lf 774706006654812190) (lf 13355835527) (lf 13355835527)) (node (lf 6912598055) (lf 936847139119169562) (lf 6912598055) (lf 6912598055)) (node (lf 1459221260487139394) (lf 8781532974780047196196) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16443416757)) (node (node (lf 10403111059) (lf 85771571626012) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410598) (lf 1071960077420576828) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 114912791199888) (lf 3293443)) (node (node (lf 6862900449933387776138) (lf 6420241643651337650206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466519) (lf 7305793435686459179020) (lf 1466519) (lf 1466519)) (lf 139103053717661) (lf 3391797)) (node (node (lf 105014166282383) (lf 990890333708189708) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 7674737328758622568468) (lf 139100906021021) (lf 139100906021021)) (lf 876643) (lf 3424633))) (node (node (node (lf 1155085) (lf 107214061568046) (lf 1155085) (lf 1155085)) (node (lf 11879653541) (lf 891811143248035872) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 8117504237917893689392) (lf 876623) (lf 876623)) (lf 8255266875)) (node (node (lf 86321931657349) (lf 810743600102408238) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 1112510067527876678) (lf 106114751783085) (lf 106114751783085)) (lf 14295916693) (lf 3211535)) (node (node (lf 18143888187405) (lf 6862999537914772619308) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 6493974567954688507918) (lf 12953526453) (lf 12953526453)) (lf 193520556802080) (lf 3195205)) (node (node (lf 53330676293661) (lf 882803942785318926) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 7305703371390492999706) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 138554170245292) (lf 107212585435160)))) (node (node (node (node (lf 1335435) (lf 126456924602470) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 846758097833058324) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 7305703374689027883040) (lf 35738221944865) (lf 35738221944865)) (lf 958515)) (node (node (lf 7600770206283894702214) (lf 107215269527616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094009357) (lf 1112503468176310308) (lf 4094009357) (lf 4094009357)) (lf 14027432077) (lf 16980549821)) (node (node (lf 18143619768341) (lf 9664659552) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 7674512144379207122956) (lf 1482805) (lf 1482805)) (lf 1753240) (lf 3244315)) (node (node (lf 88521223348365) (lf 954862083492184116) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 8117459183229922230286) (lf 35738222026797) (lf 35738222026797)) (lf 1876165) (lf 3178845))) (node (node (node (lf 1105927) (lf 107212585238552) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 738675004706947098) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526449) (lf 8117504229121800667168) (lf 12953526449) (lf 12953526449)) (lf 8121131093)) (node (node (lf 14027071633) (lf 13087211632) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 1071953475719815216) (lf 7449485359) (lf 7449485359)) (lf 16040730831) (lf 17114718399)) (node (node (lf 12416458905) (lf 7822230220953321111580) (lf 12416458905) (lf 12416458905)) (node (lf 516147) (lf 7231862344203410636812) (lf 516147) (lf 516147)) (lf 16846119067) (lf 3522857)) (node (node (lf 18144022454287) (lf 806229005090111500) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919687724) (lf 7231862348601457147924) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 10268844165) (lf 837756396606275614) (lf 10268844165) (lf 10268844165)) (node (lf 15503515811) (lf 1071955127940530202) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 8117504231320823922724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974935)) (node (node (lf 46730922074131) (lf 774706006990356510) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071961176664227982) (lf 1112503470323793988) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14027423888) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 6862972508620426952734) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1368215) (lf 7674737324360576057356) (lf 1368215) (lf 1368215)) (lf 1135028616763637916) (lf 3506487)) (node (node (lf 10671579287) (lf 806225706689396750) (lf 10671579287) (lf 10671579287)) (node (lf 106115557073053) (lf 6051252716781923729434) (lf 106115557073053) (lf 106115557073053)) (lf 2056427) (lf 3539321))) (node (node (node (lf 147337511141389) (lf 954870335466537012) (lf 147337511141389) (lf 147337511141389)) (node (lf 1450153) (lf 936847139521822752) (lf 1450153) (lf 1450153)) (node (lf 1695949) (lf 8781532987974186729532) (lf 1695949) (lf 1695949)) (lf 16980598971)) (node (node (lf 117110136348821) (lf 95667176210478) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 990906273405468723) (lf 106114751766673) (lf 106114751766673)) (lf 16443416773) (lf 3326223)) (node (node (lf 51129505521677) (lf 7084387488397454164012) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 8117288046444081840142) (lf 12953526425) (lf 12953526425)) (lf 7181475939) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1112497969141694478) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 7674692296060883664922) (lf 4362592287) (lf 4362592287)) (lf 69826572574823) (lf 86871082819614))))) (node (node (node (node (node (lf 548883) (lf 95667176431662) (lf 548883) (lf 548883)) (node (lf 106113677910161) (lf 990869989521514510) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 7674737332057157451802) (lf 12953575611) (lf 12953575611)) (lf 110621361578709332567638062)) (node (node (lf 7527046286980775231620) (lf 1135014320561684532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342104577880981538) (lf 1071955128343183392) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1695939) (lf 8781587031169715273788) (lf 1695939) (lf 1695939)) (lf 2072701)) (node (node (lf 7822230220957683957892) (lf 864793392700719162) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864788446912512144) (lf 1112519963803762768) (lf 864788446912512144) (lf 864788446912512144)) (lf 1540295949585891350) (lf 3227925)) (node (node (lf 51131384569869) (lf 7084360467899201519662) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 7305703364793423233038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876069) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 138548129915004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1017911383462019235) (lf 891811142442729492) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806208974138999439392) (lf 7305757417884556427296) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 2023669)) (node (node (lf 88520417992845) (lf 116561319690324) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915728511141) (lf 846775148047990832) (lf 103915728511141) (lf 103915728511141)) (lf 14832738445) (lf 16980353213)) (node (node (lf 88520954929301) (lf 783709905562746904) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 7231817308207136849932) (lf 103916265447589) (lf 103916265447589)) (lf 6241869851) (lf 3178785)) (node (node (lf 121508719763613) (lf 1135012667535917120) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 6936669407425293664276) (lf 68723570860085) (lf 68723570860085)) (lf 16443547845) (lf 3318163))) (node (node (node (lf 9666409167489918418951) (lf 954870333855924252) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 8412526040113757855906) (lf 846775146571595802) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 7674638258362913259556) (lf 581699) (lf 581699)) (lf 7852564533)) (node (node (lf 1812111379) (lf 774704907478728732) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 891816092325429308) (lf 131403519221927) (lf 131403519221927)) (lf 1958095) (lf 17047716032)) (node (node (lf 32437539397651) (lf 837755299040804892) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515699) (lf 7674638245168773726220) (lf 1515699) (lf 1515699)) (lf 68725987057693) (lf 3309867)) (node (node (lf 10551816850382935736334) (lf 846775145632071692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115557187757) (lf 8781442893991406600212) (lf 106115557187757) (lf 106115557187757)) (lf 15436906664) (lf 3359091))) (node (node (node (lf 92368641507460) (lf 878304193461829676) (lf 92368641507460) (lf 92368641507460)) (node (lf 10920724719606218145828) (lf 846764694902824992) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 963883583311200390) (lf 7305793455477668479024) (lf 963883583311200390) (lf 963883583311200390)) (lf 1693419988264583224)) (node (node (lf 46732801187861) (lf 783720902826508332) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 1071964471440556100) (lf 62125695672361) (lf 62125695672361)) (lf 14295916691) (lf 3178765)) (node (node (lf 51129505521691) (lf 7822257249148155150376) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639541) (lf 7231790287708884205582) (lf 8120639541) (lf 8120639541)) (lf 139652608213198) (lf 3309885)) (node (node (lf 12819095695) (lf 1112477078420455438) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 7674566195271317061658) (lf 139100905971869) (lf 139100905971869)) (lf 16980418765) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 107214867136570) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 806229005626982420) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325103) (lf 8781587012478017601562) (lf 12819325103) (lf 12819325103)) (lf 1076488969238724782)) (node (node (lf 1216014782356905990) (lf 1026927929907249210) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1342130966965370914) (lf 846775147242684452) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794243) (lf 8117504248913009967172) (lf 1794243) (lf 1794243)) (lf 1711436585662906428)) (node (node (lf 10268893331) (lf 102264246042682) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 7674485122781442850828) (lf 483379) (lf 483379)) (lf 1761431) (lf 3375385)) (node (node (lf 121506840682651) (lf 8412580084404233699374) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 7305757407988951777294) (lf 855787295844221082) (lf 855787295844221082)) (lf 1603345245797105700) (lf 3178833))) (node (node (node (lf 1613957) (lf 878287699444989976) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 990873288056397844) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 7305793446681575456800) (lf 12953575601) (lf 12953575601)) (lf 2056371)) (node (node (lf 14026940559) (lf 125357412614240) (lf 14026940559) (lf 14026940559)) (node (lf 103915460010125) (lf 891811144321777712) (lf 103915460010125) (lf 103915460010125)) (lf 7449747535) (lf 17114816751)) (node (node (lf 1253527) (lf 6641602571436743295004) (lf 1253527) (lf 1253527)) (node (lf 6936804533563976614036) (lf 6936696424625011425292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832853203) (lf 3326241)) (node (node (lf 121508719730829) (lf 135800423866400) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 6493974571253223391252) (lf 35738221977645) (lf 35738221977645)) (lf 13208400242012121219110) (lf 3375461))) (node (node (node (lf 1630343) (lf 107212853608476) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 891811142845382682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 7305793448880598712356) (lf 1859779) (lf 1859779)) (lf 16980549813)) (node (node (lf 10134659219) (lf 954848892573876252) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 1112503469786923068) (lf 131403384938639) (lf 131403384938639)) (lf 7584096337) (lf 3195139)) (node (node (lf 10404369013426366930962) (lf 9298023790048298139676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023609) (lf 7305757406889440149516) (lf 2023609) (lf 2023609)) (lf 12839492372788973043740) (lf 3178801)) (node (node (lf 10805829787) (lf 891811141905858572) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021045) (lf 7674728321559367811092) (lf 139100906021045) (lf 139100906021045)) (lf 7449960547) (lf 3252619))) (node (node (node (lf 1155211) (lf 1135014320024813612) (lf 1155211) (lf 1155211)) (node (lf 11879653543) (lf 882793495881351200) (lf 11879653543) (lf 11879653543)) (node (lf 5436399685) (lf 7674737344151785357360) (lf 5436399685) (lf 5436399685)) (lf 8389615675)) (node (node (lf 10182981059645553180693) (lf 94567664451628) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11216124826914795126824) (lf 1112503470458011718) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12544308438262509879316) (lf 3293453)) (node (node (lf 33537051025421) (lf 7084333445201925619756) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 7231817309306648477710) (lf 3825541145) (lf 3825541145)) (lf 139652339712158) (lf 3522881)) (node (node (lf 53328528793625) (lf 806241099852414990) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 7305649328194964455450) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 138554170441932) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 9664815200) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 806234503185203220) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325167) (lf 7305649331493499338784) (lf 17114325167) (lf 17114325167)) (lf 202317723713616)) (node (node (lf 96217938927759) (lf 954870336271843392) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702989) (lf 891811143516471332) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478226382986) (lf 8781587036667273412678) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980599005)) (node (node (lf 14429708439) (lf 1135012668878323776) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 6936642381429482881036) (lf 1532083) (lf 1532083)) (lf 14430150809) (lf 3522841)) (node (node (lf 103914386186381) (lf 837768493180338228) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 8117450176030667472910) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369789637) (lf 3375445))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 720660606197432346) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559217) (lf 7674737335355692335136) (lf 12953559217) (lf 12953559217)) (lf 2007157)) (node (node (lf 14026940557) (lf 125357412778084) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580074636) (lf 1112503468981616688) (lf 846773498580074636) (lf 846773498580074636)) (lf 7449731087) (lf 17114718399)) (node (node (lf 12416393365) (lf 7084333436405832597532) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 8117288045344570212364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2056411) (lf 3375401)) (node (node (lf 8117414157133615939724) (lf 135805658841139) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8117288049742616723476) (lf 68723570810909) (lf 68723570810909)) (lf 16040911047) (lf 3359079))) (node (node (node (lf 13356032135) (lf 878296495940796446) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 1112503467505221658) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276964839618) (lf 7674737337554715590692) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 991351)) (node (node (lf 14161240211) (lf 1134992877669023772) (lf 14161240211) (lf 14161240211)) (node (lf 1071953480082833550) (lf 891820490371940420) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 114912791199888) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 6641602572536254922782) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 7674728317161321299980) (lf 1564839) (lf 1564839)) (lf 1135028616763703500) (lf 3424565)) (node (node (lf 10805829775) (lf 1071933684510515212) (lf 10805829775) (lf 10805829775)) (node (lf 106115557138605) (lf 8781541973183208931348) (lf 106115557138605) (lf 106115557138605)) (lf 1007723) (lf 3449251))) (node (node (node (lf 17985404941) (lf 1135014320159031342) (lf 17985404941) (lf 17985404941)) (node (lf 12416524453) (lf 891800695136108576) (lf 12416524453) (lf 12416524453)) (node (lf 745539) (lf 8781587024572645507120) (lf 745539) (lf 745539)) (lf 17114833147)) (node (node (lf 99516339658901) (lf 837765197866680366) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 1071965570347876403) (lf 97318524526737) (lf 97318524526737)) (lf 14832804037) (lf 3244303)) (node (node (lf 33537319477269) (lf 7084360466799689891884) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622761) (lf 7231844330904412749838) (lf 12416622761) (lf 12416622761)) (lf 193520556703776) (lf 3227973)) (node (node (lf 53330676293657) (lf 1112496869630050318) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 7674638252865355120666) (lf 1564735) (lf 1564735)) (lf 1135035764260307116) (lf 85771571781660)))) (node (node (node (node (lf 1597579) (lf 9664815216) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 846775146168942612) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 7674638256163890004000) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1007667)) (node (node (lf 7600842263877932630150) (lf 107215269593152) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538393350181) (lf 990882084149420068) (lf 33538393350181) (lf 33538393350181)) (lf 14832738501) (lf 2072797)) (node (node (lf 31338296188949) (lf 138548129792096) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638464533) (lf 8117234002149041668108) (lf 31339638464533) (lf 31339638464533)) (lf 1736856) (lf 3277083)) (node (node (lf 103914654638229) (lf 1135006070466150452) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 8781541969884674048014) (lf 35738222026781) (lf 35738222026781)) (lf 1876133) (lf 3195229))) (node (node (node (lf 1543626759) (lf 878296495806578716) (lf 1543626759) (lf 1543626759)) (node (lf 125905692598437) (lf 806234503587856410) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526433) (lf 8781587015776552484896) (lf 12953526433) (lf 12953526433)) (lf 8121131061)) (node (node (lf 14027202705) (lf 138551552344176) (lf 14027202705) (lf 14027202705)) (node (lf 61026184060943) (lf 1071955129416925232) (lf 61026184060943) (lf 61026184060943)) (lf 14027448463) (lf 17114833089)) (node (node (lf 1319065) (lf 810733701276532764) (lf 1319065) (lf 1319065)) (node (lf 417831) (lf 7305649320498383061004) (lf 417831) (lf 417831)) (lf 1810525) (lf 3162411)) (node (node (lf 18144022421519) (lf 1112473779751305228) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 7674584206371291693076) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15504023721) (lf 3342703))) (node (node (node (lf 11342585989) (lf 107212987826206) (lf 11342585989) (lf 11342585989)) (node (lf 15503581351) (lf 738678303241830432) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 8781587017975575740452) (lf 1630279) (lf 1630279)) (lf 2089207)) (node (node (lf 46732801122323) (lf 783713206245113886) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 990899682174271556) (lf 1450033) (lf 1450033)) (lf 5704933395) (lf 3358983)) (node (node (lf 1286173) (lf 783713204097630238) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 8117459182130410602508) (lf 2023575) (lf 2023575)) (lf 9298154428528259072156) (lf 3359035)) (node (node (lf 105014032031887) (lf 693632411363393550) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 6493974574551758274586) (lf 139101174472877) (lf 139101174472877)) (lf 16040943843) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 107214464090164) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515689) (lf 1112503467907874848) (lf 1515689) (lf 1515689)) (node (lf 1679555) (lf 7674737350748855124028) (lf 1679555) (lf 1679555)) (lf 17114816699)) (node (node (lf 6641530511650192507012) (lf 837768496401563700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751733905) (lf 990906279244038224) (lf 106114751733905) (lf 106114751733905)) (lf 14295802005) (lf 3490067)) (node (node (lf 51131384602653) (lf 837764095133827116) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 8781370833098833657870) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3211591)) (node (node (lf 10625756967207516209176) (lf 936826793187762190) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 8117414153830718210074) (lf 8523358271) (lf 8523358271)) (lf 62129856897071) (lf 107212988088350))))))
set_option maxRecDepth 524288 in
private def p24665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a3d1c0731a551de63d187bb0ef1360e024802b00c51ade35b82d10c2136066a5855c9aff35fc0bd816502fe2cb26bfcd7f030e05cc5904d7f966e05bc5f44393862e0e4a6bec31d020935ee20e82f08edf14b43b74d79826208426bbc11b01d135d60a78005051935ce00c82489ae305940bb8baa9adf13ac2af4d6d8d0e3582382c7e10e0935ae1ac84428f031f5c3c04d6981da1c1e3e787069acf031c0a74d658faa1ea238cc7190fbe1dca6b1c25705a90e4618b83909ac31ad43604d5f809202946684d5d8a5a15726adc049005202940334d598a661572397c7690e5d177e2f085df0c6934de0388d369aaf0dd42214d55889200bc22d4499893213526a9c6bd0ad9354615d88e69a9f1ad43084d4d8d6a1b226a5c67d0721352624b8d47889e18d26a2c5330edd1cfe1be8442877f0efc39f87df0ec5350e41382169a4711cc6914d418262019269fc49909a51d963dd87648de31da43784d3d8a5a129c69dc1ab0edd1cb63dd872c9a731cfc3ef874e8f3f1f843cf4d2580e2029c692800b013934de02480a2905714b44154d3580de0124052809c8b4b112425180350b4a116a699c07301a23382698c071009202ac04e4d2b81a214e40ab4d25894e01c405381a5010133ee331865f0acd33ae23f847d19b133a60d3821897f305a46914b4985720a2a42dc16303aa031c68e471f8f761c7a42cc4fb035a156a415c6b50ad91a7601780688d2b1a5434e8634904f10c421f8360904711fc242881186360c64013480d8b6e11a23a9c7a70ea51fce2b7827106c115be13f813700d107560ba807683a307440ea83608ad715bc244856a8f1b0c5407b837906650e3e18b838e8cd3161c2f7448d8f1a11ea1fbc6f10ed21e521c7c411071d045e08b8858803b1fcc5fc8827003a07ac35f8b22822f2154140885a803b20445fc801d03d62d240398071092a12342b3811703d210441fb882b101a208c32c867306da1aac33487ed99f61fb2408c81117f307ac3fbc07100de1fdc0614b49803a1254246856c803b1fdc0f5806f00e2030c00e47f38fee1fca00ec01d10212c8e24a8073091a01c42b685670a1e33aa3fbc485091a134a3f9c1eb00e601bc03880c3102e2d243fb8b230fe607bc6928d2b0816110c0f483dd07920d74401880d05a60a044034b238fee2d24038806f03d6030c3438495090a01cc59185170aae34640d94b23892a1234674840d0acd1fde038806f03d6030c3438495090a1fdc2ae8b22969301c403781eb01861a1c408801d0d892c8e039806f16922c8c0be8bf8870f0c3c0a283869a5f0c3c1c34d2d81862042695c07300e234a61a6834903d12d260b181671691349e3f787ec9a4b07ac037807101861fea691c0c7029534862b180788eeb1f843ba4d1f89ee116268ec14b1a3732bc373476f89f615622b1c6f10ed21dea088ccb3011d007e3b787710fd500760f58073003e00740068015091a01c468d8563083207a4088881703ee1fca68dc7fb03e2205a68cc00d002a345e09c80648eaf1f5c3ab4d1581ca0c923afc7ef0ebd344e32b86689a2310541694d0f8b2218d2677ccef0649343609f806499e30c3431f8cf09a1714342b44213827e084a684c4f10c6933c632b836719e1341e09a80fe9a0b105c3074d03830a2cb2192c30d064934065998b3108de2cd267fc31507b60dd4327833299fb0a6c5ee4cfb8fde1f4267ac3710cae33d267cc76d0fab1f5c3ea4cf78a1215a219bc315066d33d613486670e731ce43e187d899e70c541ba8332845b0dc432b830d0c7e08b4678c667064633be3aa87d299db10640f44ceb881607a25e6c16d16412e9e5d3817117991b7636e876e8f8f33ac09247118fae1c42370c6e10f8e18923aac7e70ea91d66370875906891ede3f787b699d71c443eb876c8f831f0c3e04ba582fa2e92389c36f04d2049439c87c30e2533a624a848d00e601c400f801d002a00342b48111040a07a219ac65306692ede09f80688e2b05c40b18bb68db71b6c38a4ce7862e197c33f863486630c541984335862a0cd2672c015001a0b6609c806885af0b5c1ab82d899c703ac3bc87098f761c22670c53302ad0cbe18a832e99bf0c5c1c74cdd833a336e0378031010110f621e842f06c13366286846699af01bc15984a90066020a3bbc7cf0eed3356253803103560202650c035194111a6225846899a701bc01a84a30105045618d811519490446088810f0ad212540134cd180e2027a667c2a100f20bbc37487e10ea10dfe038809d013e019c0328117082a0dfc6524ca980de32a2666c7df0e7d332e3768cc98f761e8a3a3c25d04b6183a36bc6d70e8d331e2ec84968e6b1e9c39a4cc58a6a18d23a0c7e10e81330e15f80908e631bcc3984cc1812232ae6558740997f14e424b4ca7994e01e265ec5d3057a0a223bec7df0ef932ee139806699731cfc3ef86e6996f010c0484cb584f2019a659c6e70de71f7c3794cb1825a0d82657c7df0e3132b638d8cab8fc21bd2654c49d0105329e11a87ab8dd61cce3e7873289bb12fc04f44db89b611f426e40f58f5a1eaa078c0f101ea009a309c4c70c253296330825906c1328e26580a29943128c22d4c9f87fa07c4212460b8cbe182c13dc25f0b7908c61b1830d04620ebc191426f84f609bc1b04c9d86c60e6c20f45af8af616ba332c6570cc9) (q (ReplayFast.packedGroup 6 0x1e943a18cbd0512321c2e684c709ca31e42768da7027e161c032801b1b8d1396224845b08b2125c2cb85a709ca14dc31a4e0b89da03aa163ccb3196d08061638b9116a204cc0af807d0dde1b5c1008c870996075c69842018156012409985d304020ae4144821f189a00b46864201809213241004e09815637ce0248d0c9b3309bc03142c796a204cc0af8df318fe013c1638c651b321e646434e078d3618d2702c4a51bcf1a7c2f74d998576174c25b807d0faf1bbc37386d70de61f5a309c21f00fa32e465e42c795962b3c05d8de704fa366416386129bcf04cc0af8c870ba60b0403e86ef0dae0a2410d821f1bce3132700c59d1aa937ce5a8813302be2b2c5678dff18ca02ec6f98c8704fa36647008307058f0b1c701c13d00d5380605d820900d537ce099815f00fa1bbc36b8dff18ca174c1608df30512313410d8de7855209cc6f34dff9bf21f326fec6cd08b937ce2e982c10266057c6f94ca18b3a32826e3cdc71bd617ba6fdc6870bdd37ce10f8df288bb1b9c03e403b807616a422e4df9996601f2100ccd10402028a687c59b1a1d37de02a878a9beb1a7c365478b889619723c1c58f0f161e0a6f9c07d1be332e41444def813a01441b04ded8e661bac03e4deb8d0e153a6efc03b094216a422d4133852204cc25480290166020a6ecc5d90be504ce5a88133172237646ef802d01560124139813f00c537666ec8b50996317742ed84fd89e613f431a413396a232c414d829115962b3c62681331bbd3786293814e826700b405d82730606366418482c7027a04ca658cb511bc2376209ec13d196137a63bd8de58de201da6f0cde11bc9379e016859f049137960448291052e3194139802d0b3e0c0c1848249085a088c16e4de38b3e17ca6f0c297017631926efc29718c937760178ddb89fe11626ecc29b1899375e27580ea8e331c646e94dd589c61ad42b34dd3818e05b40a54dd18e3e1be40474dcf8dea023a6e6c7c902b5025604a8cab0511372e32885028e331c646d34dc9802e01922dbc21f0511119628685b708c932fe2638cbe9b8f14846e2c4c7092d370e02780269b8314342324dbf827e01aa6decdb9051136ee6cb80629b731d242464db7894600d40404595844a16526dac1891b4136ce05d827d060d36c616082889b5f14142314dad8572028a6d5c527029936a60c1807c9b4f13b422a412d825a09ba6d2c5ab08c5001e65785270296001c37f4da38a4e359a6d0c0d102ad36762168d9c8c2716dc35a86129b0302c41668cd099d733ac63241339b3a018a093c12702660d822cac5950b6216126a9c2c10121352e11586cc803f007c3464ceb8576024a66cc2bb051532763e68c7e905709e4034480d8ada104e33f841307211fce15f8cb68fdf000404747e18fc2321a3f3c4c500aa02723f2c2c1190d1f860dd87708fbf075c2648d308faf024400182888f9f1bcc3e6c2bb196d1f2e15d80908f930c5c6c047c380561fca1bfc04906fd1ade26586b68adf00ac2b747b3898e353a38ac4c71aa5199e0b487148cbb130466c45af8cb616ba22ac44508a9141e32e85068caf195c33346ab8cb21aaa356c6590d591aa632c86a888c7111c2314323861a0c8a3d8c3f919391eb618b8d4a8f4f013c6754799898620323b8c4c710551b7e3b886de8ec31dc43b0473d8ee21cf238bc7710e2d1b963eb86e48dc71f5c37147698fae1e6236cc7690db11d263b487488e471da4391470d8ed21c3237ec7690df91d6e3f0875a8d9f1f8436740cd8f5a0332369c7ad0da51e2e3e187b28f131f9c3f247878fce1ec2023c7ef008d1d9e3d387668da31f3c36846ff8fbe1bfa366c7df0d9918963e686248f0b1f2c31247838f92189223dc78908f51d763c3847a8eb71e1423d47018f1611ea37fc78308f50d163ae83448dcb1d6c1a240cd8dfe033236fc7010199011e36f80468dc71b8c02346d38dca011a004c6d300111b3e36780088db31b6400446d58daa0022368c6d100111b36366800899c3062c040848102ad32de25a8cb6994701cc670415980e605620aac07302a9056e039815a82bb01cc0ae446d889611b2232c44b08c9026e038809a8c8f01c465140a380e2028a1cbc317072d0e5618b839482af01cc0ab44e9889a13a2042c06f0109021e037808688b3112422c40d986360362199c315066509ee330827a8b7b19842de42318c8e08c2235c44b08d5119e22584668b0b113c2c244578892115a22ec44908b9116e224845a844f0c6411340a180e2028204ec0710139137603884dc810701bc041408180de020204fc4cb013d33560378cd4994311246504d9f89d6156268ec169018e347403e4d918986125a298c5311b21342e2608d0a8f7b0b141b045a18f4e1ef22c9c5930b4218d26cec43b1b2d366e05d8d929b2f012c6cb4d99885a0b2c1834d95816636526cbc04d06c1365603784a7034a00a40404d93827e01b613e806b80d6002c03648278a1e209a13bc2790491093e13b8360848f093c0088246813f01c402982cf013d364629786349b1f00140a74d8d84fe0d826c5c28b1b131b5c3904d87864203b26c2c383121534ae08d851e8e371f8438d457f8b9617242bf85bc9a3f00b413c824e9857112424f802f1a3d2cbe6158b2f164a059c5a94c2b9856058c0be8bfe985730ac0b88be08dd31f8437447bb889a) (ReplayFast.packedGroup 6 0x347437586ed0e0e33247334d499c460b6234bc05b172201c45658acf0a5a12942ac855d09f213c434b8e2f1a91139632e805b172201c45658acf005e128422c8cb109c9343606881951a191ef604e87bd19a132ee1bc833285b33134016805b172201246ef8c791cc60b645a88c4d005a016c5c8804900da30a45e5817503aa1bac3838777197632140dc8da70b0e09e4034811b03c239ac0aa865d02ae028c29e840f072132ee0368c2916a22f2c0ea86eb0e0e1bbc36b817500b62e446268cbb18ca00b4024807115962b3c13c8069023616542cf8c871cd639b472e8e6f089e12443dd489b88a6226a737c05b172201240388027043632f2736c02d00b62e44024807116a2121c013821b052e32f2735c021018a092c18e80e89cc7398c6264e6981460b446434e639bbe31e4731802d00b62e4402482d984f20b62731cb5100da30a45fe816300ee1bb466486eb0e0e1b9c6578bcb018e398c642852709da374c733c54b1ccb07bc0754e6380da06c4730c52d094a1a7c2ae4e5f859e0b441b04e5d852e2d4272dccbd18c939660f281e706c11ef620a87bc9caf07840ae4cbb805a01240568cba9cab14f424b4e53832a393e068815a9c3714b42ab4d918dc21f8c3454d4584c6172a461c5bd0b851e1615c82cd190e1cde2e982888cbb016c2648b908b13132c04e4525899202721c6ce2f092d016e02d80d798fe0336225865c80b72d4406b8c8500da30a40be80770dda332437386f30dde1b5c0448acb159e111c25a80431c9632dc0478bfd037606fc29c8d9101b600ac09c80d11a8a057463c8e1b0032393c62685250b0e114c066805b0a0213d471785891b2e0e3431a8e250b0a16c4643458984fe172a02dc02b0272386c461805b0b9503360368c2903de0332292cb5101ae32140368c2902fa01dc375877708aa13ac39b40cd95922b3422985890b16152c29185250f0a033410f86cc8e6f00ac0688105063a01b40448e1b0032393c6268b5101ae3214614817d00ee1bbc39a829b0e6d393e2cf82bb04f2319415482489c3701943ac80689b2301b46148b5101ae32140be80770dce1bcc0218e4b17fa14e425a808f0376111c37587770e0e06e45e58157001e005c06286cd1b2231e42768da701d6327408d882b189936466ef8e1a807300e46a2c4a11bb51976027865c9a47149c0de8dd102951d6613e80c28e6f087c11b44ab8eb21cdc134413b827604ac1b041339956024a06bc06d094a035c0af8b51185205d45e581631a8a2ff206bcb5100ee1b9c37980d718fe112c6918bcb0266393c252844b0a5a023c25580150cb9348e03b86e7195e1bcc63f844b1c9e348a699c44b1b21348e252844b00da30a42968d2317fa130428680730ad212ac0dd808e826701b461481bd026634ca728c02b05b1393e01e865c9a4706f4691808e8fcb031c07540d780da30a45a88c2b18f2392c5fe80d71c9e1f940ea8e3f9796371e068802b1a1b13ec71f47e5896a010c3f2806d1852392c5fe8533094a111c37386eb0de61c1c65b8dc7011e34345e581bb189a05d465180c50ab213ac64e84549c9f2b2c5678e0c9c9b00ac71fc13902011f960368c290ee61dec37986f11c7d035e0368c291c962ff45658acf02be01dc37386eb0de61ddc65b80d70fca01cc25285d9098e32fc22787ba81af14cc25285870b36164422a84eb0aae1a5c31a80d709d314242744e4b808612d4724c1bd02c6391e0478cb300ed391613c85c69c87176465fc073197d34ce0368c29037606f46998bfc895712ac25b84970bb2321a686c2bb058231946868c869c8310443d64e3f83aa2f2c6e3c06d185214b404781bb037a371a099c19517f901b6099806d095238f601480b3010138ee25482b30066021a6c8c5d91b2102e625480b9055a0212036c13f00d9158e2b18da69c731c243764e378b7611aa6a5c7070e390846150807880db04cc5658acf00da2e44055806b04fe09c4108406d9a96013c0368c7e9a9701b463f844b1c71080610f828680db01b46328b51040209e462682a11c4d32766a580ec84032d440368c651c6e313415080790dce1bcc100804f193908060368c6516a238dc62682a100f201a400982011c73197463f4e018942380271bc02d0b3e0aec0348019009e092463f82911c6338c465b406d817601b211dc07301a203fc11d80269c6b03fc32a8100842307441084e338156132c04f81d11a6136062658d809c631bd437480789c5f17742ed86349c5b03fc0808655066138ae2fa84970d0e14842a74e298d3e17d2713c20100f1389614d8db09c470a6c5a84db18ba6087c6d84e218a6218d42ee84968b2b01c426585d90b3e165270fc4490942125a261c5d30eb5119626184649c3b00841244e19896e354a13ac2bb1c3232da084c59f04ea172a081c109001e040a2cac5950f75386e10f8c4c9c331bd470bc6e91c2b0a5c03c4e13839e36d2708c6970c691eee25285ef0d4a1a5c29887bb0c69383e0e58db49c1b12942cd85910a6215742ac86971a1137ce20787ac9b8f36845fe4d0d8bb20aa42f942018f9e1b9a099c201005202cc0998c7f009e3432099c201016600a40998df317211b662658d348267111c10080b319ae313425480290106087c1568c65033a2f2c0c58bfd018e0694642806f0266057c5658acf00860aec36c86d10ef6))) (q (ReplayFast.packedGroup 6 0x5026c6c0291b19374e2938dd285b31de42a741df8e461e920edc1df03b60b62194c3f709a104de09b832901fd366605d8d989d0b1bbc03c4e83830601da740c17100ed39fe2658cd09b1b12a46c645f98996357a2f8c5f1090617e273ec53902b119ee08581ef024919e633c867b092d39ee15e828a9cf3112424f84969cef01542628cd09ceb19b43544e738c860dac1d98d1488430ff4210478d87ce1e32737c5d90be9399e24d84d29b8b14b46e24e5d80ee32cc734476f82be1dba715ce6d0926379a6fec5cd1bd71a1c2fa4ddb85821bd465b4d919c5636826abc0b103ae085a6a4c4930be5156629985589a7711046fa4ceb8cae33e420f4cdb806206ac0434cd989e213e47174ca383223682643c17d00ed3216299815a98ff069405c4c658536087c6fe4c4d8da21baa614c4c903ae02725fec69f0aba124c2f74bcb818e19725c8c21f04692b3e26485688f0b149c3ad457d8de61d3a02dc0cd00b5032e379867480db005c034405b80b612a40368bcb18fe35245c884b500862b3c626821f0afa111c02d80290196057c0408087016a0a440478c650dea0aec3a086cf050e03140a3838117fa14e40ad406d80b6032c0af802900da30a40bc8c85094e020405a8c65010e0a4463f8d491722321c37a874102c22ff42998043088e0aec71d8784990f016c065815f005201b46148179190a129c04080b51ccd1e16626821f050e1e143674c798bb21842567c05b0196057c71d46fd8dfa12323d1c1e10f452b363298dea959712a466d43938b0e1a1c2fb40d78cfa0e4a065cacf1596032c06b805b0f9e132469a81e5014a1a5c09c8d82898712cc26147c98a6e14d42c94675808612d404740cb819612a402d457d80da30a40de867517f9032e5c88ddb18f215f464280d701962ff456687c90dea1e7c02d80310322020405a8c65010e03440368c290a7236840ad81e30702328c23c85cd0ba6321c65f8139105e040407f84eb0a9607dc6ab884499471d041488cd8959b034402d8191096e12d46438c7f089614e465f8da102b617840f183908f9319d402d80310322020405a8cea8ceb016c0c881bb0f4515f602d80d71722376c63c80cb17fa064406885331946056c20887c8819701b461481bd088a2b245668d3b190a149c0668c7f008612d472e84eb011e348c37a80cb0e361dd43cf875b08aa05342a786750afa19046c84e5d81ae04e428f4d3b80b6035c2968d3a9bd7090c1984ddb80b6035c0188dda81af035c6a4c05b159e2b2c3f0c049005202940338065025e1a5c3e7c4c90e0b079c69a40d780b612a438280d68f7b0afc049470597221f3c3f08c850f7a31e45e584ed0086016c29c8e5d18ca37ac3e686f50e0a1d043ba8e6f1b4e03140028d49052201fc0ad83811cb70aec1434d498b0e1ef463c8bcb09da016c0148d49189a376464382931979352613c824704920c7400c8d4901dd37ae5e587bd18f2397463284ed0086016c014808305221f3437a87410eea1e7c7378da7000a161c72d8c870576176414485ef08f237aa3f0c7cf172212d4021805b0052066404080b518ca14cc6cf855d0fc21bd473780c51c83056c72081568fc3023c66187e09cdf016c0148bcb0f7a31e422287050eea1b3c0768455043639ca3e7cb91096a010c5e5806d18522ff406387cf1a4632123e7cbcb17fa031c3de8c79172212d402d802900da30a472e8c650f9e19743818773043639bc07684551ce70c741158587189a39c613c824a9cdf14b42758e6d8d3e155a1bfc4c5009e11a41bf8466998712dc6614e6b86ce195a734c2c1196d399e3e68c649cc70d7416a4e5b8522016c0148d8d1cb5397602d80291b1939566d38e3f8b0e172a715c41102b5388e0da8e118992078469a4dcf8f121a2a6c6c0b516a30ab4041453b8a7a14ec2c9483f8e1a12323decca100b51e16062838102b519762238043037a1b3c6e74583804e139612e8583044d016e5a8806d1852016c0af816302fa05d45fe8e3f19090b6602480ad0f7a09bc41f405b8cba13940158b5100b62e44024878500ee1bbc39a86d71c22034409c8d8d00d2028c13182b905b22d4463282a104520adc10f8287051208d41c085cd0b0e057424085f29c230b645a8806d0f0a319403b86e7195e1bbc36b82a1005608a402d8b9100922b2c5678bfd1c2232140db8527027201a42b78e2d018a033c0a586970376087c65e8e689c230b645a8878518ca01dc37786d70e6a0a8410f8cbd190e0b645a88c65054200ac02d8b9100922b2c56781391c2201a42b780cf04e20d8416881e71a6d3846015813909f601a40828dd584c60c74119493586c220fe09b8d8289cb139432e8e2316a20b64036878518ca01dc3768cc90dd61ddc1508451179608a402d8b9100e20adc3098c870bb2384464281b909da369c41f89350b0e38ac2f884810c9a37542814e118a660b645a8878518ca0a84114805b172201c45658acf056e184c64384a50bb217cc24b85f50b3616442268e108f0b0b6410f8b5105b2016c5c88049015a334414d807d19721e12711cacf1596016c5c884e50cba31e40388cb09b1b016c0f08b909a93046c0344cb1805e11242508d5508b2165c6588e5509f91a5e1388d8c82830504097836089cb2f2c5a8806d18522ff40d880c70cba139463c8697190a149c2768d4900fa) (q (ReplayFast.packedGroup 6 0x4c47648d988f4300ac01d8b090f42343452d47a1995e00ec5848b03157a0c4c1878149037606f454280bb034235e201dc7a1077a275c6b483bd13ae00ec5718721146611145818abd06260c4474286cd0dce01dc0af8af69d0b00f41398e508e430c4c1868e8309da1c822d4c0371d890c1e2b18e8280770ef44eb8313061a16a4551830714663a0c0c186eb0e0e03b4275803a8b531e841de829b13ad0c1e18383bd13ae2c0c55e85a90f4135a614d8aa28b5309cc14e8ad3065616a41234af782e2061c0be8a5b15a62a14068832b02623a323d0c3bd13ae0c3c18887a10b9a1e9e6dd828c8f430c1c3d08d69077a275c75f87a715ed35a637787350be6161c6698de31545334e188830d046d32a62c38311061a08dc2cf8aa296070ef44eb8b030dde1b5c2afc2970abd2c0e1de89d7052e1e861de807913ad1c860c184a39ad21baa23bc14f14b50ef618383bd146600c477e83bd1466363455e830f061a057c0ce81a9032206ac5428ad314b62c2420e8ed10e421d9c14a83ba877b32a458184b106260c3c742815f1d760ef45848199034a296c54281bd1ba205221decebb1d0a057c6548b03060e002423b8ae280130c4c1888445077a1c24004447786260c4418684a319a63c0c05984eb150a03b42b887030e0e1b343d084770a953aee0218f1c9d0b0c1c6d9c0291df932a61838ca8877b0c4c18684ed01d90c1e78f8abd060e0aa455143079e3e2af46c689d705223a1478f8abd060e2c242528d8d13ae3aec5698291061e0c4418687350dae1d9c11b828d050e161c2e682b9061e0c342f78687077a0f0420d817b1b662a1275dcf1f05562af26ddc6d71d090c1e78f8abd1b1a275c4db830b05522a8c183815f030e05f40c1817115a62a145198a5b017610d4098802b01a2083c09b8155039209bc6dd43079e3e2af46c689d705220c3c188830d00fa1bbc39a86d70ece08dc119858704c60aac56983c107760a341438687083611e42e682b9060e17bc05f80bb09422c0c5428ae308a63aea75fc043088e0c4c1888ebe9e430c4418682329cb70c3c186817b1cb53c7e15d82910abe1b5c37d8cb71e3b033457b4e5b883a0eea2afc30f0622396a0c6c5330336157a0aac18d071207340aa412d9e3a019409680669e3b0134025813d04de01aa78dc1cf0a7206340ab4f19856a020a78bc5d90c1d35060158d409e2b05040344f139db60fdc7714f119986000c65e4f0f8982125a786c15709120272785c7330e853c2601e878a9e0f1b843f1868c9a8f11346a347e582c21f92709c5391c253c162508f028077128401d4f03805e11622acc4a70ab13c060ac815d01a206e273fc049015a39fa77fc2a100f937ce1e98df29dfb12a40434d7f81a20552597c50f0ad11f1e337868c8b5f35fc59740fb8caa03ec65d425584aa17fc2d7442186e2195a201c3711a250106201804086d7042c1b587c708413bee3e0861899d718fc6754ef98c72195a77bc64506493bd61ba864f06611f1636e87c4900f0aec4034345868a1b6c33d4d8f999a32bc145828708f2363a099c4b7026636c2779c0790f571eac11b4ebf989a01e274ac5271d2a3afa355c6a30ab9010633986aa807f00fc02086e49de301f41e087658eca1bb207ec65501fa33ca777c6a10be93bb635385f49bff0a5c6ff48179032205c0134ce18396062c6708081002e11f404e4ca9816e32a268bc02b1a2d3bae12f82da9dd31ae40ec856c9dcf149c1c187291b1239ea772c4fb0a3d3b8e0be807a9dc30bbc1b482f09af70a7c6bd42af835e0aba76fc199010d052e10f8cbc81930324085814a9dbb015401342af80660aba76dc57109a10abe15780869db310740ff4ed78226159a73dc5d31cf5349626481d71a490cbe1bc832e9b8313046e041bf807e06fc0474ed5827201aa73fc2cd1cfd35ce0058d728f7f18143a487be9da70a6c7128cb91b513b4629381bd02993b3e14d807889bb012426e4ca9805232a26a9c6f31aa533a621a8ce89d9b07341074ecb8dae0a32394c38302e6053a239c4a703323a9a046c1bd03fa1ca4393871b0de6024c04684730002052a764c0d50392055a763c377065d3b1619582448f47064c3d14ec3833e10e41fa4ec1819e04a40824ebf82e2052a75ec3291d0535262408d489d7705f42b885609d73126c26b45d18ba21e0a3f8c7f10d553ade2cf84a905663762042c4a9056a021226ac4b909a93ad629381670295095e6af870504ad3ace2cf85f089ab127405b84d49bcb15346f287a49d630ae41474eaf8d4217c22b0c56100f53ab62968e6d894a39b271bc2e503f9015e02b8e368ab306642ac4eab853a01e239cc02100220412133c2670e72195a754c16300ed3a9e01480809d4b12ec26a4ea38042092a750c2a500f9040e0d681029d3f18f432b497d894e06bc04348ef899e23ba4bbc97d12ee24bc1cd893292ef25f41cf83a512ed3a761548e6e9d37031c74a814e930b0154234497d926225d41d8897c9303286c1908a8a92f73a6c4c2897b0736260274dce9b12fa0e9c4bb4e9b87420ecc4ba4e998962024274bc5910a613a5638f86ed00f93a4e25880929cd718fc7354e918ebe1f8a747c6610cbe1832746c03701fd3a2e6cb80689d1300a405980649997060c74185619996152a2adc55b09021582743c41505a9095e032806704ae) (ReplayFast.packedGroup 6 0x122c54fc5f5015a0c3c186827d19c20c0c18482c914161eb447f49b7839200246da48e98b3e2a7a0e4c8eb11d226dc004872113b6111413e81c913c605f455e803d1ca126de056830f062209f40e48da3060617d42f882b90b9a167c4db48e98012281c056827d11d2368c75948eb801211f44758db503b637864f8818700ee1bbc3b380091b8e27a4187830d0b3e17c4343829d0781371e03b86ef0ece0c3c18682a5042a0f042c386870be1076e3908ae3061e0c4402480ad03b6027466885d305720a3c36b86ef00f2321c14e8a67039629126dacad1140e39fc5848aeb053a36ea475c8eb1d5d0fde64383f71db5368e187830d06120f2c1ed88fe91d7161c004847d061e0c4413e859f039223a41838ae311d601240568cd10572076c2e989b7851e1b5c3778079190e0a6c52f41db815a012404e8e7f061626dc51981db14b523ae188830d13d2278c14d87ab190d23a6187830d140e2a7c056829b11d20c241e288ea9b3b02b4668412d817604b25e5c4b51795348e0b38d228cbb12d432e436b83da0daa099c2c10265366614a8ee69af305c474a4d6f82d23a6a5fec4a517f9184e14b86129a1b02f426d47298a4e1ca2682c1671da133a631d8656826f00ac09b4ce18552378a36fc3130dbd336e2548f18999f00ac7604cb9814e3382626c4bb1ccd13a629a84e8960705b46d14a958992079c20b80a289bb129c66d42af894e0aba1ecc0af09b903f61ec80fc94170f6c77a478d8c9e1e3201dc03b14151f0e24585f481171d0c36b87770dde115403b815f1add0026222831306220024045829100f21bbc37386d70d9a010c58184650076157e1878311086b174c146408b801210d4045855f08d71a9c2f844358b0e167c3ae846b1511002604582ab086a120c24980090d4e04242f885870f42010c3ae80cd15291d76188830d0eb91e86222831306221b3455e877302be35bc22a443581160aac107800980120c4418684350b0e167c54f875d85363bca21ac08b05563aba107c4a51dd9072605d84350611022e23581c90f421d7458184a5041e022c52080730a660a7469987c2960711ac5564aeb8ba61dba564ccb90519285637785d31d9507263ae81c905220aa43d08079041e285410a85870dde1b5c252830f06220a342e68de68f431d743d041c982120722562c59f0b9507263ae87a1041e072450aca95053a11943e1c07900761bbc2e986d70edd0726252820f054a085403c85870dde1b5c0e44215854a085403c47a180120334578476f861e0c4414e828c8ebb083c22283130622010c36686e71d55083e2358aa5041e033456241c9861e0c442f98dd90b9a072401d420f88de016c05fc0bf09b5022e004808b02de2b4425281690ede083a045c44506260c3c1888abd00ee1bbc37386d7195e05240a7808b08f20a3a3acc4a50f41157e004846b15711446299818f0ab9128e189830d094601da235c55f19723852107c20f088a0c4c18880430da21d0c37b86cd0dce002451784a508d6285403c855f053a39a450c8a1d00761a9c74e446b85361114189831100f21bbc37386d70d9a38940218ce9007508ee10882a1042b1bbc39a8cd2841f0334512415584f201aa004c155027200240158445019a083c643817d0dde2af436b803d0086019405f8d0c841f03340048155088a0c4c18882150da21bdc1074215807a010c581420f8eba386401d41558e4200243ae803b096e11141898311019a289402186d1157a1bdc0af818702fa330c04781bb042900260aa80cd001211bc3908a24801328a45758183008600220e4c2c1051d05560e4875d007612dc222808906260c4409c815515d6010c3688abd0dee057c0c3817d1986023c5648a7b156606ec21a80bb041d055609c8ae314a600ac03a830b009e055462641c9805601d4044846f027207240f58d05189907262378ae30eba00ec0e48a731c2629320e4c04f1ca2098c09c802b00ca01d4044830b0eb202ec0aa8a4104f20afc30a8ccf147905560278e51089604e401580d1031238d411d80ff0ade0cc40aa846b0a22072408c446b809e15bc3e18ca50cc611aa6b4c6d10ded08565088a19143a030421a82148973126c25c84d296072c0c539475d8eba12f625e8e669a370a8c72d4d0d8abe2ab2581c0bd1a811d765718b0308de1d742328a4c8ebb2c0c23787210eba33a62328a248ebb2c0c237875d19d23416222803d009e2af40be8a7299d300ac03a808902723136728875900c91d7658181310eba00f40218d41017633a4666855f189933a601580690dce3134108879904f22a52626c79915591d76258844506260c4436686d10dce1bdc03c8091011e06ec6da852105061d72581cae30e4228a452980d11606061c0be8ac91e3629ea581c445157a00f4021879915d52b8e0b88e811a362b8a096c02b1a8204c40c4812d1b3a3b32571c313061e378255ec3130622313403b442d9a0a18320e6c1cd085a08524ebc6a71ab91e8629986aa877b0a946f68cd2807700ec5428b031b362af201dc3bd13ae1e84519803b16120c4c18881d50dce30ac57184451d761b323d0c03b16122c0c55e83bd13ae1e84373819514b6366c7548a84832b06546e347a180762c245818abd077a275c3d08d0d14b6058c0b78a8515a602ec0988ce89a1b057c6e34af781a2056c6d084110056)))) (q (q (ReplayFast.packedGroup 6 0x6ec71b4129808e0a4403c86ef0dae022c188812915c60634529846f197a29342328a5a831b1c8402382b1052201e437786d70e6a0c3c188830d031a29ec5148a9902fa064c1438f2105c20b8c4a08949078a25320c6c7a3142104a603c86ef0dae0c4457e8cbd161211942378af08117022c0948e19088a0c441898047052201e437386cd007a32bc37786d7061e0aa40588d81136e06340e1876f15d611e423b418d888a0c4418980790dce1b3401e86ef0dae0c3c0e58a0b013504a622283110626011c14880790dce1b3401e86ef0dae0c3c1558de11432072c7078287091236b2045c047052200241a08313067e0cf41878311088a01e437786e70dae1b340458de105560aa4094818d15c62bac1438a53058611bc371874c8117011c148807901160bdc5598aa508de111418883130dce1b3437786d7008e0a440048341067e0cf418786e30e9a2bac161828685ef011c1488079088a0c4418986e70d9a00f426481e1013a0bdc051418d9cfe26da094c7670dae0a4430f833f067a18741878311061a2b44540817b07822bac14382c30d121e243a5408b808e0aac50e8ab8808f0024023818d13e2022c6dd81291356281a0c6c0470eb904a6571872113be384c4ed408b8012011c4f1808b13da071c4f88129031a281a094c009008e022c4f689e3038e27c41868ae30e4205f44ef89db03260a5c094892f065627a411d85870be10636252808b0012011c4f68313061e1a9c0c689df02c601dc3738caf0ef506360c684eb09f628944ed4017802e02720e1c1c315c6061c52241c395a205bc52c40478246011a0d3c1870f42299a083c0d1032600dc195810682530c3c186892f079e24c2091c0af0251011e04587a70b0e28bc0d3812303d61e9c2c3808b0012188c1a0833906260cfc19e861d06220c342228a89047611bc1dc82a300f21b9c37586cd0e0e1ddc371804708aa1c943878797024a070c47487650a7e05bc07484ee838707ac0a181cb0386255c4928653026a32ea0d3c1231362069c5314a33809202ac6a049b18f4e161c4d8823b024623a40e58a41146523a63b28ae311d126c609187a701160c2c4d88a5f034e3832531c6a7094a083c249855c94bf022c0918de11432072c520ce0f091234c2091c7a70246161c0458a8904760ee415180790dde1d9c52f43b98b3e2a32091c1230f4e161c04583b9145f2acc11d859f15310ee635384a50a7e161c04580090c460d04189833f0c3a0c3c1888445061208ec1dc8e150dce1bac65786cd0eee115423780470eca1e5c27781690ef7053c23c8ac88ecb167c51e43b98b0e1a9c252818d09d611543bd86f11c290c262228a63061229040b18abd007a11bc5564309831a13ac27d8a2e82471e9c045830903f61d940fd85870012378c1dc86ef0dd61d9c3bb84550a922a2411d812314bf346c2cf8a5e8247048c5334a898b0e2a9410a859f15110c263d3808b1952378439e830902462bf45718a528247161c03b86eb0eee11542228abd047600241a0833f08de011c3cb81230e4223a2091c6230c3a048c2774ca98f4e161c0458313061e0c442228ded1c2a1bbc37387350dae1b3401e8297197a0a1c65482b91c6b132c6f7c1e1014537b655c8a631432321c06881930dd61ddc22a84eb1c99367e1878311197a0a1c6f78ad289471294189830f154a128c520816f00ee1bbc37386d7195e053c23c876e8947050c0c785331bda06046cf84a2955b1e2c5564e2989d639b270ccde11c2628623b2cab300b629ec64387651a350ee603c8077190e0ee45334a33811628640e58313061e0c4422282971c2a2b2437786e70ba61b5c3668a33050e00f46f7c2b90c8d286650c8721157137865208ae315712b261878311052e2b2470a4a2f9432298c512c175094528463908445142205f455e803d08de1e2c5124a1d8e421e8c50c47a7811600246a485f10d0e3abc3d38a1d03f6378c5598de100b528765178ae30e4237b46f08a1d1c1e29126f0c30f061a37826f6ca411c1e28626f1c30f061a07ec0918a6314ce378615181871de11e9e045830f062212942f985cd0f4e0a5c14e8aa4945f0c3c1868ad115720a8c03c86ef0ece0f040c0816f145e383c52c41fb95a22ae454081c78546346c3b2807882471c84571834106720cfc19e8445190e05f42b886ed157a1cb423786e3008e1c9438781c7024607ea6ddc5cd053a36ec3b7475d80123abc2c3859f0eba27a2050c4c903ae02826e3c4c9014536d6068815c9b4711f424585f695ef101c3d64a9f8ca60cc20e8c1d11bdd28ce5848721146528de33085c294170ae414349b7861e0c445698a8d0ba60a6c3d349ab894a38a2475c59f1d5d1e860bd817d15a11cf651b8ae315010c260be816314b10c0e25286a703b7069c6ae41c982d20522094c4bf1d7102b60948d828117002405688eb001202b44d5808b13e20c4c1858311088a0a9410a8dc700f2161c0af816f030205ec3738d4913be276c4f186cd007a2bda056c08b039202b425282df06720cfc187830d021209f454f830306121774164839111ca23fc1348a0b0e7a243c48887dd1df1022e0e486a7094a00242fa8e6f0be2124c2c3808b0f4200f40ed803b0abe0a6c475c10913d1076e35384a50bea1734245830f062202b47588cd0839326dc0e480091bc226dc0e488eb03b6) (q (ReplayFast.packedGroup 6 0xca403c49b1897e15fa162c27d097e39fc162857e935f29840be8aa0829b05240a6800508f20a324d6c1bd0fde3ad24cdc3c902b9261634f8d5c92cb0a7402d495793f627f431a494d84fa1ed23bdc5d30ef525260c480fe8b87097c2e1414f894a053a4a0c139067924c609c80fe924b1a4431a48e98d4e12942fb482b886e1f9e35086ca89eb086c27a47d7897e01342bf47c3881a18423dac04f1ca11cee18d873a8f4f161c3d0c27d0b951b8e0c98da0848b0c5418c82448ad713240f0809c897f19842e44499886e187221dc4bf09310b2618a86e283a310dc18040b1830e05bc60640a18d0e0fb2029c0b101420b240eb856b1852014c26481d084cf0dc413341d1827a074421d8d568ac7158c6d440198032004403245a983760522274c32b09d216a23ccc65f0d911e5e2c383068ef712dc160876f8fae01e222ec38302de363c22e44d9890e11fc26c476989f2342219ec32b067910ae21587658d721b223aec3831b1d1d6618e82468e9b04e423b43cb87961eb23a5c4fb0342156a39ec44f044a009a39dc31502091cde287851c8e432a6c54e8696864f0c9c1b047198a660572186c5ab061a3852081c13902051c3e09c8ee4861b0c3437746e386ea0d82369c2790b951b160168cb4898b149c38c405580aa1314234830f9cee097c18741cb839632e2344c3831cf519a60cf805a83bf188c0ef8dd28ccf06ec3f341cb8016003c05381cb03163c32311c52709da05b42a5456b8cc6197c2b54621857a174c10f8dbc8c3f00a470445d18d2e380a2e7c5cf0ba1187635186ca8b2b102416a44f5819e009a274c0211d19034e27a80d2820713ec08140d381a613a22c7c21f064208ca2afc41d057a0a5417844ef8322393a251c4c51309124e05283e38092345a125c3e3049511de016882a88eb0d64731446d88160f74221441784f2356a1f2c029014a012403243df9b1605221ecc19302b50c362d0830c87a7103c16a430d8ba60c32081c32b02050f3e20b84090d8907ee26281fa802f13240f0801702b90ef629383bc878b093c13443c1800a03b21dec1670a950ee62538ede85a30b440f38646820300ac09c80d1032604021a0c2710b721722127c26d049d0cfe20e838313150cf606881931d190ce629c8db4861f1f9c7438e76861b0af430243098816110a12bc049014a00a412b42f78a66394a170c071009200b440842c38cce0b0c0ba818317d10b0e3338ba5175909a60078e1c848701246ce423b82f6061c61e42158a4e05c42a6420f8902124c2fa41fb8cc2198c02a846c83b730b40c38c40839b05bc1c18a1500f904ae25784ad1875014602881e50a1e0466067812b0231071e155820e8387087c39b418d894a3882094c4a50bde124c2ab40c1894a38aa05ec47d0f85022e2ec8d4e808f0c5418b83f280770c6c18b815a8013002404580bd13e200ec4ff849b0182011c148830f06220c3403c8dbb0dde1b5c3b3812913d20a1c0c683c107761a1c17082e50bde090c11f8964831b126c0af818702de281c4ef814f8d3e3562094c047052201e43778735018208ec79085871a8902f6004808b008e0ac44f4803b13fe126c09489e301820a44187831100f22b2411d86ef0b9a161c39a86d71e420a1c2f782e107be0f4c05e89068077022c023829100120c4c188844500f21bbc37386d70d9a00f42af803b08de1e644fc41298182022c023829100120c3c188830d038e01e44f886ef05621cd436b89e91e42334c14682870abe0b8c2c385cd05c200ec23289f908de27fc24d85ef07be0f944cd40c18116011c00489ed055627c409489ff0936053c0af818702f605bc0c08a0713c6277c4ed80c10a6603440e68dcc829f022c00489ed025227fc24d8047055227a415589f105220c3c188830d00fa0ef437785870dae1d9c14683c10b9a37ea094c0090116011c4f682a913d20aac4f8829106820ce4189833f0c3a1884188830d088a01e410a86e70d9a114c0c6408b861e011c14880790622022c37786d7050e0ae41ec408b8252070c045869f05be011c14880790dce32bc37787670dae022c2528313061e01d4564855f056e11e40ed8d1b03f61444134816f029d09a618589ad0b2a296a0fdc30b135e165454241db861626d42ca8ad28387022c34f8047011604a40e184a3088a0c44189829100f21b9c366803d1b02129402382a9052201e437786d70e6a0c3c188828d0abe1734551866919a5070e023829100f20c4437787670dae04a404584a50a7e002419f833d061e0a1c2af82c30e9a1d2c3c481db0d3e070a0edc61f0c3a0c3c1868a7b00b605ec34483c083871da403c844506220c4c37386cd0a7e188c1a08339067e1874310830d00ea063427585570ab614cc0d880db09dd063603c86eb0eee1bbc39a845508de1b4c39d87b504d208cc2c741298252022c3538047056212941488313061e01e43738caf159211e42e6818d029e069c51e86690475069e0cd8758831b022c25286a702be3572094c08b0d4e12940ed804705562acc04586a7094a0c22045c1230fbe022c16f812903f62b8c0d3818d0e7a071c52241a794f6071c02d418d85be07ec0d3844506220c4c023829100f21b9c366803d0dd21e44376872d0dde1d9c36b830f159232f414384750572063468d8e35150906361878311050e299c6cf85711db6) (ReplayFast.packedGroup 6 0x129418b831b1376277450784b100e6251c299815f0336057450f81bb053a01ec37386f30cea024c51382c11a6628d2088c913022226ec5188a0f02fa121451084490942377c50b80770dde1b5c7128e43146912162378c87144e1bbc08484650dae285c7128a348223044424280391391121601c8a4b15be243403983ef190e2b5c065c0cb0dcd04462588317063611bc0158915090a1204411803d07de273c5798a4f02ba321c0dd8110922b11bc18a831b027203fc48a894d149d2456237807303260fbc56389cf053a09f43bd8e5115f2006c721491393ba00e44fa86310c5e18ac31989dd13c200ac039846f0a52255a486c317063606ec0de83231495216642c89039b1a005a47fc69f1cdd022e263808a91e710dc1f648598d1a005c42c8e0114d9216642c8a61138227942378a7508ca09f43da8a8714261dc403b86ef0dae389242cc9c113ca11bc53a824508ca0a443bd8a86848b09cc122477182be060c0b48a83128e28e23b6c4eb1e091dae2528d328d1b090c00b45ad86420e0c47f42cd859a132c78b452986320c6c2258dc287df112c18c831b0056370a1cfc4fb003d0d8e0248a06864714e40ae41c9929e0e9c4a240358336251a00fc02b02721cea00ec04f1a2d005e5328351068e0c541cf801d138a005c221801f0ae22aec351852d10b2286c0ba81d50dd61c1c01a88c90336290c0638e2901d900d6532801d138a0d441a3801708860e7c00f857115761a8c2968859143607543738caf02ea0e644d9863106a60c2c18b8035119624440cd8645148607246b381bb0a5214ac3b88d0b1e0e2afc55785bd0b5a243201aca65003a27141a88347002e110c1cf801f0ae22aec351852d10b2286c0ea86eb0e0e0e6401a87e9023e133c490411f8c8a1f1a01ac1750eae1f54735803507ba235201ac6a312460e64023819b148623cc06381750c8a0a6c1918e6d023e375a00fc351068e110c1cc89c514ca0c5c18a890b1206007c48f866f0c8a1a2c3f487d5062a240c735891c803f1a8c1f08abb02fa234200bca65003a0e7c00b8aa7006a007c55d857106c61a8448f4363862a240c1b1831712160fe44e28a65157605f446887b10c8a19bc3b6876b0eae1d7c1928d2f01b6050c0d9401f94ca0e7c00e89c5002e00d45538317062a14fc1f7890b12061a343378645003e1ec2346c6a3123d0fbe5538317062a07dc0fa86a30a5a0fbc1f6885903360a4450d8a4300f6031c37587071c5203aa01acaa7062e0c544838901122615c455d86a3122e19bc322868d0fd21f547358914802f299400e89c5073e0c5c18a817b0766005c483890112260e9c2b889170d3e2aea00bc01d138a29941cc839f062e00d42b881f1157614b44988a1b0362075400b86e713de1bcc33a894b819a2aba498ca65073e00d42b8870f157500d618b831512160e6c481401d873e299418b8035154e007466a8abb0ae22b2c0c88d851485007601a8aa706a20d1c221839f14ca0c5c18a801d157615c448589030736244a00ec39f06a20d1c01a8443154e299450d81770766007418c8355062e0c5418d8199126223fc4858907101e26040f8803311c2009c02481e892630e7c1a88347006a110c5538a65143605dc1d981990706290a1d9c317062a232c464839b119900d61cf8035035e129c7534035873e00d40d48aca806b299455d8571073e18ac3198a1b006a2aa428184ed123100d6532801d06320c6c2248db7006a009c0cb803d1486031c02489ef0962348a1cfca65073e0ecc498894a930706a40188969856a3bf2498c315063600a44b481a9126125a605289ef096200a455d8571003a286c4b4803d12f2290c4bfc0c71a4525e629c8197007525a650d8abb0c5618cc50388111552140c27688a292970ecc55d8a650ae20074266862b063218cc18a831b018627140248a07155211bc557844b05c2009c545802b00be286c28184ed060e26741178968928f14cc01d493f835e1a9c15a80468d5706bc25386aa873f29941cf857115760ece61580cd155211bc557439f954e0d441a3844314ca00742668317062a0e7c4cc89a111320e941d183a71296260c54289a6873f0c6418b831506360e7c4cb888d07620ecc1d78947134a25fc34f807f0372030c0158049004d0e7e18a839b07420e7c1ce8979127e21fc4cf8a8580fe1a7c06181b9009200ac40841cd853a01f40e686e7000a32bc3944a818b36063253dc0d107160f62533c6530c69298e0bc8b5894bf166c74b4a5b9b4a1722406c539101a0ce252cc7d30cc9294e0f0856c858b0b143754a4d8a0a1472522c5090a0510ce2198360948314e40f08ace947b1a7c7594a2f8ae23af2094c69f094a04a466c85ee945313dc7364a2587020572235c2ab0d4e11ac0e3820f0b3638bc2788e6c943b12a45a84a0b8532282a50cc53903c2055a50ac1bb0a49284606883d894170e0c21a48e99c5e23a2503c449005e20421f5c3ed07d61a9c0d947bf8ba61efc0e149b7836226da4ffc177064203a24fec2b9038510d610f843493f30a7414d8c4893e30c8411b47ab83020c843d5807c937f26fc4de8360848b00b412249ed8532271a162c77708a9090e2648243019a0b124f4c32f00d5278e0b48bfe93bf12cc0034935974e05bc0c38bac815b02b449a41c9818e07224edc17d17b126de66f8976936b))) (q (ReplayFast.packedGroup 6 0x5c16f8059056e028426689c701822b1c01d80710092281c08b403b93e637fc0af81630076291a060c02d05be0d4c1a8844b0a520b8406182d3100e27ca02cc08700b2271c2668017010e08bc02c82f700e201245038ac101820fbc19140c18142287c0ba80c105b90bde16f835306a2030c1698d5113e50b7603880490a52281c563811788de2b02060c017005e00b45608a8f0c262b54232832280b3133400b8087014208bc16f8351068e110c18c8317062a0c6c20e897712f6045c476886901860124013802b136e06e402c8533094a155404c84970bc60302117c087002e08bc140c297052a271a117c087002e0c541178293028e270a117c297002d0286043801713820a5c04389c100f21bbc36b80a1002e0c540a38a61043e32f454381a98d4235820a3c2b10b3e347a050c14714da12840508ddd1425028606d8a69002e021c4e080a1028e29b416f8351068e110c2668f0509ee06e41d980c30fee0d8a0a3c14714d2005c04389c10546021c4e0846f14ea14a42328071150e1dec4f24147810e270453480a10c5618cc18a802f005600b45368a1314c20c840a38a830372140c276893c828f021c4e0801714d20a8c16f802d06a20d1c2218317062a1a7c15b897a822f01c469640a1862e1dc40c3816f14262a0c17b8a38810f0284043822f14c1021e00b82df194202840a3801f005212a408b8979056a24fc04381a905022b5c4fa8a4b15be2884256804312fd045e00b82df06a232840508147068e110c08b8281803e08bc2378a96845f00a418c83150501045e16f835306a20b4c5488ac113ea0acc14a841d022d051e014806f068e0c5c18a8049014a208c4088ea70106121c407880b1a6a11b4409839b19ae336c54740a1803e00a4650806f002e0b7c1a88347062e0c540508147009202944088cdb101e202c221881307360c8a0a3c0171942028400f814708de29d20a3c01705be0d4c1a882d319420284149821f003e0d1c117844305ba0aec1f5814700fe0e7c4b7414785be0d441a3844306aa0c5c18a803b03d2051c20e898b130e0e9449b4147862e2b1c52381bd0cba25740a3892a87d723e41cfc41d064711bc56342dd802e3284050801f050b18c4317862b0c660a12117c01705be0d4c1a882d3003e18c4317862b0c660d544bc82b503d208bc142c46f12ad08be15d8955037a11bc52740a18526007c16f835306a20d545368ad7050a27d416982bb121a32dc37d8753014225e415a81e912a9028653682df06a20d1c18a8443158210741768987045e0282142ca6d005201bc16f8351068e0124052881119b6110c560841d10250a0e18b83150d420fca140c2b30b3e093210ac92b00fe237a0e4cdfd0a99045e15d896e82230c5c18a8901120e0e9c48b40a1862e0c5447c896f1316263c4c3807f0bd20e940e4401f80de007a047c46515ad02363c58a9680b30c5c18d8718808f087c4f8401f805214a200bc8590d1a005c1a88355062e0c544818111028607a400f89b9037a011c02c82ab0d4e23ca02cc143062e271c1c18165125a0e7c0d84047848a270c0de84b102860c6418b831b13aa15c40b38527008e02340478383138e0aac42a8857125206cc01583ef004e273c02c846f0e7613fc4e4408f92b224b415581b6811b149c0de831713da0234682885d0e3e1be423d828301250236148852702ce06f418b8315050a0a04003808d0f3a106c050854c808f0c5c3fe87fb11c223140d981b707de0aac4e788dd0cea0a1437e401f803e011c48e846f185627d2023c16306a20d540a181e9096206f40238291055601ec37386f3195e19d4047800102920e0c0668ac6808f06f4258816302860c5c18a80770dce1bb43798caf0e5a024c04782b9007a000408b81490502215c4948811005606c41f5841b03fa133c4ad401f803e12c40b18e4b00ee1b9c3798caf135a0334579401f82c628242b88527008e277410a84eb003d08562a587a50de2321a023ca090286036c06381d503661b9c3768caf19921ca410a89f30d0e0aac02341119206005c42c868d090a044416e8e01149611bc0668a4e85bb06ec18b831b0645044608882dc860b03344e742dd819a273c2378e011391044608881d50dce1bcc16e803b13c212c433a808f1e12293a01dc53900750b760ea86ed0e5a1b9c379817501b60d4c1a88319062e0c6c0d981b900e60aac3b5815d091e120449082dd07da12c4047803d004e0aac10783e10602017c1824921855624563508e6e8ed70aac039817503aa1bb439686e70de6054c3b585d9098e387c48a89f508de247606689fa922b131c0ea86e70de612c404982b91a9d1dae1f684b1012619d448a82c115f10fb618b8315141215c40fe841b0d420fb2242c0170d1a21644818111090a251c299819b0ed6247451489f513922b9456084b10582174c14e876e923b11bc0668912922b12c4784808e922718c4317862b0c66255c4e78ac715f21fbe14e877a8ed70c6c18b853302ba06ec4a3819b02be01cc25285d90ed6131c65f8e790036004c48986310c5e18ac319846f12ae273c563807704fa042425886e70dd601a454b86f30e0e046c3f789fe922727d44e48ad701960752242c11106a60d441a38355137e27840ea86ef0dae121452e8c2b149611bc2328a4e890b389451f824585520912088c111073e) (q (ReplayFast.packedGroup 6 0x1fde3fb80cd18c51fde3fb8c4d00b51fde700846f18c11ab625d8d3e8caf00a405280828c03353428e8341104d101630084050cae1fb4356418d895201bc260844b0a5a125c73685db09e213e40c6424d8caa09323e4c0710996331a3dec6b9082a15b23d2c63f1cd6373c3e947718ee238bc34d859b0be11dc62f985f50b361644492476b99560a1a2c0cc4907062fb2113c581044d1d8e1c18be2893b19cc354438d88921f241c640b7893a02dc7524035814a00d23abc4f91c351d260358067009a0502345c66f0d16109e7488d2e8847109c19d84228e77122424586848dcb18fc6778e6a86ff0294753411f874e047a01ac03506fd11b6101846c8987111c261414b8526052a362c0d11b210dae254836a8233012c08c42a985523aca347c3711df11a3600b8a7c8cbb12ec26943eb895a0fac3f9400782e212dc0de80070dce321a323c04f0d890556059813f02a90f663c883d90f1d18ce13e85ab0b9118c62c88a80885b10b4169462f82fa37fa316c48b0bdd188625b87bc887702a421d45ad801e37222c2c1871d41092e1258248842f102420a82168aff2d540218b0a858b0b1403e457d9bd21152294c4a90a51030615d80c10f9514f629e8a7a8ad7029466a454d814a11ca294c18b1c79142e717850b08cd0a0e2ee848b009e3c0c14184e308cd12161e881b888f714e4039844b1e1d0fbe655828e87db0ad44be43eb8c2a1bcc3c78eda87b31c6c37989ac876701242b5439f80e632c21c2c4450a4e1bfc3738e8086d70ad448a43638c2a12bc26843238092371a18cc3831b1e1d8c1dd430b837a19d2182c2930c410bde17b82a30542312217bcc61054a310a01bc03706560932179cb53162e05b459242858bb61612141c5931aa90a0625288fe833b067471e422f82de0a8c03e418f852e3b8a08bc7230e9235d2088c01715b50176015805c811f031c10f86d10e3a1ca202ec315063604c44a4400b9c02002c02e81111551017600b87df011e0b7c1a9835105a627d415d831711ee0c5447a84b100ba272414b818f15ae37fc3e683a50dea2b043748211022d063e2328ae50ba61dba047c05d011e0684548408f93920a5c00b821f04221bbc37386d70de632f457280ab13ea1f34047405d802e02cc254831519ae021466e8a911582288402e83211496063c0c58adf030a23220d0c02d045d062618a831b1a0d002e088800a814312a40538cdc810b068c042408d9e12024202cc2970ef500d603883190636112c76e400b8016028200fc4a50b0e379a005c00b005a007c0c48035034211bc02c80790dde1b5c04685d9098e0d4c1a882d31a9d0236066808d1c4a2be20c7c18f128d09962ec84a51b89068600f828083131f7c00b40a1803e005c050822f1c1200d64f789eb1372016410886ef0dae0a142328a0d006a070a050c01f014208bc00b81310e7613ac18d831501fe067c0c481a102be11bc4a5846f04ca270c54b805908ca0a0a132c46f0112099402c80770dda33241418465149e2bcc16dc5271ada153a141c08906a60d4416d82b70576244c431852884cb0d4c1a889c7139e0a7c2948465006a0b6c15b88628143007c0508265050311bc182426584ca0d4c044835105a60e64258801700b201e437786e70ea61b5c379846f05020aec0488093007a04fc034826305da0dac418883310210a065458aaf1c4a119455f4265862a051a050c0a1045f0c6418a859f1ce106b6275811d827e147a050c01f014201cc294846f06a602241a882d3056e0c545578a97158e289c140811c81430d4c044835105a6007c15b822f050206b423782bb062e0c544b5896d10c602842948ac6845f0adc18b831515162a9c52189c5053626041c18974835b0a045478a3f13860aec22e411d85760c844b5401f802e02cc01484a9003e335c66d8cdd0102062c2378ac7152e289c02e8a4e8223366c00b40a186420e0c507405f9a720bba02ec317062a16b202cc29705362a2a01dc07106c500d615e8058802f044402e803b045e028400b807b0422017c0af8163006a0a0c1588a3e8223005c11781110dde1d4c17b83530c5a047420d82f304c603342bf411d8fce00ea088c0170c2a0bdc0888e0115c9044623780cd15f1021e024864680bf017401d822f0646005a02ec087002e017430a82f713b101761cf803b010e26a40888399045e028400b82df099a0c2c18b83150d420ecc29f8035137a0f6449d8873131221d447e898d132a25cc0d6864501860e1434782b1137601243f489c3063e204402f805d12c6249c132811d0dc90f66043811107b2005a1d9c03b0d420e7c0438111045e005c16f84cd07660f6615d82bd137227642ec84cb1a9d0ece1cc862b0c660c5c18a893b10e6262443a88fd131a26544b980c30c8a19bc1ee80490d1626444088a070fd201740158757124e140c7398992873f00ec0af839f094a275a1cfc351068e0d5401d808706a6028418b831b13aa05e40b389bb137e14e41ec432380f608440af89af05620a0a17bc1a900750b76250859d0bdd045e18a81471521044600b82df06a600ec1a881a905a903062be82ec80b30aec506403b802e028401d841d010e0b7c02c82b706a20d1c22184cd06320c540168117018603040884117802e028420e8319062e0c5401682e110f622241d388a1018317a4738403b810e) (ReplayFast.packedGroup 6 0x7bc6e94461909a1184424425984b216f22fec81d0bfa20b2434c655066d0eae44d8896873b0eac1ce83a110dd0eae43483ab1141235646a8869074621ea46ac39d07362192467c8cf10ce0ed444a48cf87460e9c43748cb88fe004c04183dd010112ae2b884aa87b30f6476d48c5800a08ca43ac13f1d110de6250837888cf013c233487385823a4a431c1811d41217614b8bc485b30b646d3485998da0aec5cc483385961eca246c44509190396072883285f3102417c841f841a1cfa208cbb103022cc20a8c5390992294a06bc1510822035a1c7c3d1071d08f611e8ec685f7082439f425786f60bec22141e98366095c0f443fb87f6107a42bc37507ae110a212c36d084a33e4674483386ca3bda071c0e701c620d2418c2b505850d86330825f06c10c266948308904f183412f861088b3128422c44ab89620f64268436987f609441b484aa8ffb176430640879cbe021a3f8c66f0f491f8e331851c8f7f12243e4477b856223a2195c32b05621a84761463188721b2a2fbc4b113690ca619482108b4b13ac3f143d587aa0842179ccb3198505a60b4817500aa169403a80db05e6179e21c87e68b4b05a40c085a502be291c52485e39c1a2ff22d2c17502d20c0c02a45a381ce0c92297c543023d12562f185e7092d12262978495091218c201bc2b1006d142e1b386e4849b140c2d1824c87cf1a4434d8d4686bb0a4c3bd432f814e021207bc0f7065d07263cf81c90eb50cb629c815680ab31341ae8bdf00aa0a5c590829105262f7414a8be11c7612a451d8a390b3e09e40a385a51ae60cb41f38be50bee368c285477b857a1efa2d2c5a517c611bc5f3405580aa2f7426ac2791589015602a8c4d17cd015602a8beb08ca2f942378e0117c501561ae8bdf1c022f8c2fd814b0dae1bbc26a8b6d02462f9c237821117ca2c84052805489ab0d745ef814b0dae1bec26a87cd17c913561ae8bdf0ef6185426a8be68ef712dc1ae8bdf057a1efc2d58dc080bf017c0a544d589aa1dec59047ed8f221fae3a0814a87ab1bbc36b814a86bb38045f18d8d1642090c5b68c4d17ce11bc5f2846517d61dec6c68b21021233f209ac5370acd049e18a813507ae0d741af832f024e1cfa1c7c151071d035e1ea80d68ba30a5473d413d827a013402585d0827b0194033827102791f8e2c385488fab12cc1c242458ba612cc24640cb8c52091431487e30196090c3ea800b1402274454d87e985361dea3f1cd8d0c510c6e160829b0edd032e3148243062e0c6c00587d5160a28046c6824513a22a6c14d80cd15da366c3f1853902ba01e40dd80ca8fc71a343148243002e280452a8e4b08ca2bb23eac0bf0c511eb618b831b0a72395a3b0c2b9011518a662686288ebf16ac3df468582961b5c37d87f2807f00fc3f8463799563a62314c00b1569169e3a085b6871b0aec50043798b4e0e3209ac3790b3e04d22adc491070d152669084548a8b1134224847f0aba140a1bcc13506f204e419a44278d0a351a1d6c53914210e1e23f85f4867718f4332433398be0a6c5b2426f84de2cc45318b1885870b0c1998b2d163e058459b426b805a09aa199c333179a2c52199c17902ce2c4a137c26f17a205d4619426f82fa060c5d8409b8816102404d426d8b9632942e0426b84d618a20a2c9db176904d609a83db07ae17c209ac26f06f21ff41ab8443028a04d4136832e828b0de413787fd06ae110c0a2813519fd0816410880905c620020a2c37904de1ff41ab8443041a1eb4213814512220de413787fd06ae110c10687ad121e209c1bc826f0ffa0d5c221820d0f5a23941bc826f0ffa0d5c221820d0f5a242c13783790ffa0d5c22181eb0a9215d43f64145884e0de413787fd06ae110c4138205041a0ccc2a48643075a19bc3e387e90fc61f543af833b028a09bc1bc87fd06ae110c102820d11c50cee2008386828b1fb474f833b1a5e051446d433386f209bc3fe83570886083448f8827084e09bc1bc87fd06ae110c09a826f06f21ff41ab8443041a07ac19986370a8a20cc491442786f209bc3fe83570886083407d891b06f209bc3fe83570886082407d855b041a2464413837904de1ff41ab8443041208143d680fb0a8e109c4b089a3080205141d6866f1a5e2ffc3b08d7f0fd60ccc31b87c6884f209c2a3837904de1ff41ab8443040a1eb407d8639084e08342a3863908421f4c3c489090f8f0eb43e3442792a6259c2008145075a19bc21387c6904f0de413787fd06ae110c104820d01f6233c1bc826f0ffa0d5c2218209106208344688687104e07ac2a188d5106719942bacd650ae920c613787fd0f5a0de41ab8443041a082407d88d70d7e20cc41848559aca15da419c8cf0c7a23523fec7fd027233fa04dc049013520c646588d500822362413c63d0c8625423f6c3711d3d09a613c8268808319943f680408ffb1ff4360480780b606140b98baa8b1311f4240856c88bb0b4c2c482d481e70a7422e40d986f203cc06c462984460922217c13505e718a417989350306278a179c62905e5099e128826684df201c3298627062a172c217826e9047197c360480786f204e419947fd8cbe1034164471983721c640d846298c521ff45898173163d1ff60b58d028c53060449a40d9866618a406c47ad880e104c3d686c084cf18f413347fb837223423a4c6970e91))))) (q (q (q (ReplayFast.packedGroup 6 0xf741e3884110f2151c3e340fd8cbe113c22588bf1182221c12a80fd11421acc357836d04820e64129860b04b221dc43082e507f633e42014253873223041b688bf092211fc45d84830b92358c43b82e50bfe0fec3e28618848309042ad8acd06ee1722120c65f04aa1abc450867f112a22fc227844b0c1616f412c887706960b945668301073a1fda07ec65f04aa19fc44a8653117e2304227844b06ea094c1cc8331159a08a4120886f10c217241d482e70c16214c43b80fd04ce22aa129c8bf092211fc24388b309a6133c129805a85d719442a242c39116114c44741f78cbe1ac412a41f58c962362093c5c9089e112c1a581218d6a16f207dc061004903e64548453116d035e18a864f0c690096012869f024d010645c849d111d009607c80250046004c00d88170082049c26c879901f6010440980d7024e004c23f808301020fa4175839b058503ee40583150c9e07da06bc041102620941b681271cd61f7436e8c9f0f621ffc40780d70ff207d41d8842281f3010440980410f32136407d812702420fa407c82c380b6002c1f340f981f6048407c81eb05860bac093880f01ae17a43ff881b07fa109441242eb824e203c4108df305ca2022161c0410f32049c1cd83e7062a202a090c0410f32049c09080cb07cd08661c18bf681f303e44124121900a0ba441040f9843203e40908041024e07de46c86c881f3049c07d804103ee03e43c688191026049c1b681f1102a202c74f87ff0c7a1f4c06b8755101e0e6c19280db0d4206e210cc69b024d03ee093869b008203ec0fb82190242049c24784870ff233ec227844d0d2a0b0c31a412189b21a3207dc0fb0d42049a07dc127091e008c72080fb085e1fe207dc5af0ff1010602080250026006c011881505ea07ac1a7812101f61fd441283731042205c26788551a25048601280230026006c0938041102a048432682f50686205c29f880b03d615d4175434f85ea049c02088150c9a04841ed86a706871124009844d0046341c28142f5824e010440a864d02421fe423f801301020bd41a183db10160e64224844d0d462094281836701b61b921a1c44f089a0b0c1a18635068e09421a1c34f06b6110a17ac47f002604840408041024e123c227844d090e0b7c2208437019620543fc864d058633ec31a42c3891e008c33e869302b616ba090c2f50242049c1a180fd0c9a0b0c1b2882501b61fd4405880f100a0dcc1d186e486cb049c1f08af685eb049c02082f48243049c020812105eb205407cc0f9041104861b2804102420bd440a87f51042209440480fd06e6101431f880a8243049c1f0812106e2110c1a7834707cd0dc61ad835107cd0d9609386bf10590d0e02088148413193416142038c9a2362090c203041207ac0938041102a1fd43ff80fd0c9a0b0c085880b01b60d9409087170fba0bae73588248587112422685550a05038e071884a80830b0c09386bf104220b441283710c7a10140208809101e10241e542c390020b0c12c882109b2049c01280230026006c40b86bf0bfa133c5838b0507cd0b0e400837b09d61244247847f08920094009801b090e008c41087c3058618342df84d71146205c2678adb194a3b5c28f42c38d7e049a128c3510885049e365847f0922049c128825387ae17d2128c12706ea0816248847f0bde2b342fa412784a220a430d812705d6123c011880110422094405842105ce1f4c4028789040a142c06d8253119610e41ee83c70ff2056c40782c30a7e047a129c8251052202c10283b5082620b433687a4840b0944093880110420b9c40282eb040a1024405882904a6124400d848707320d0c1d3880f08260e3c04e845d104e0b5a128c829104a186c093880110521a3c3e88d2704a233d21a1c82910160edc3fc42eb90022084175881284ab113c226831514cd08fe1fc868a824f1b2c12a8253047e1024414849108fe004c00d85f5104a0194093880b06860e641e383b58f4a19bc40743438812004c00d8065076a0ada11fc829045218e411f8241104a20141a1880a8c73124423f85ee84ab1b0412a88288a870af41608b8884ab136432f801b004a004c01188091042205c41286390d12096440e86b10bfe19943e887db0f6e03d412a881b099e113c2268b050ae618d42a1884c8d1318e441085fb0cca1f6426787c10c2d0966227844b04b1186e322863911090ed623f80130102232c17d41f7804a004c00d80231026205c0fb87f486870ed4678425385be20a441286390cca1f643e088210c36133c40c4251889e112c1a1825104a61a24404881d105a09ec2fd8e748d13113c225825104a62024305881c884f10342134649852a1a222d1c6490b45120e1558eee848b0d9468a410f888e091206cc10f01b10a0e24182828e430a943d541cd84f21c82096c16f0399017602e812c9147206c2298814906f20dc45148a7804a004c00d80231096082c40b44278922123c1ad8407084d1c4645c8453115904963888124906f114c45740e7916a114c45340e390fe039c45140e181c621f4070883691c7229c0738882919f104c46747c38922121c20487c291c3104c44948df8026006c5db485990b20b0415e8b8491bb31ac15d8b9691b7002c56d48d98cbe19dc6a342f785ee2d345a1829f1679235e13e8e5091370e0c0a6484d8ca22052424c6230fca) (q (ReplayFast.packedGroup 6 0x335c60841f58bb2132c1668e8f0b6207d2120c29903e508c614c8046845b0adc6a4420d84ca308a104c01304c9081e6088205856628f2101c017098e044c24b41f7852207ca0fac0130bb2132c03884a50f7e1eea0f9c2c10c6e36c208fc1bb03c2374c02a41138a6a1ad408985b10ff9044e6b086911c0d017e149805e82230c4418986cc81f72e046278e6918a903d638383c081cf195467940e38a4e216a06bc28308f5010669b80c2804b004c12e8261004d008e31d84530b1a1e1c52c401b90b232da009c01308fe121c26980d700360f9c360844d0a321ac435c851f02261b2c1be8d0f04d9006e009804108920474088401388fe121c00984d30082112400d802311be0442011c5cb0ca2145c0fa80e31a8d006e07d801388fe121c26981f50082009424784490026113400d802300d211dc13f827d040a039c46d8d4703e60f9c3b8854504121b2c360846d00fe0f7433f871881cf010423f848709a607d4012848f089203d42e08d6101ce353435a856d0816081c0888ca481cf0094009802306aa0d6408f820303ee38b407386c8840b1934328863883e707d42808d4709f6004c00d806908fe11342b7827d0d221dc43658427041a07cc21c8204841b004c011844310ae0f7407f420b949a118a104c0250482082c36541f78892113432685030d26351a0fac7e30892113431381f50272140a0fac4490896010456c865f0cc2198c01284fb0f321b043f1820914461a8c1068461158605dc53841898d62343a093c34d1ad504861a380cb05be110a07cc00b1535038e24784870d62159a070c19712d1010607086c100822b1402085c9097e049c071812101c20094248848f08fe113c243802308960dc41f3831706a6032c00585bd0c220b4c04b815d09a62a6c02d8a5505260e0c433404181c21b040c48121008209fc54f802500c2049c325869f01f21f8c28f81f304a20f9a0f9c02504160d0a0c4c59f0081049e16f80cb08fe038c24885f507ce009425f80e105fe1b22071c0410bd2038a090c0e10d421b0208fc44f089a0d541af869481fb0afc71840418082038c224864d089a03f434f850281fb038c012801301f2172c2e080f505fe0dec33087c30d42110c105818907cd03e607086c881cf082c22140d78cc61462020c0e10e2203e4248848701ce038c07e83ab06da0ffc07a85fb1d1e1844020845319d21f443e98d270eaa1aa4335867301ae0b0c43e8df3046221aa020c3ff06da229419d87d11a4e1aa4020866b1be6035c436888105d20ebc67540fd81c603842438025092203d430886a105f2147a07ac5cb04b21702071c6c101c30384248847f01c617ba072c6970b95038e07180e10cbe11fc227844d090e134c07280f504061a540738837099e016c1cd8413058503d6070844f08960d4c09085c081cb038c32f867701ae0384227844b1102220c229887d0406032c17285c10c1621c2071c65f0cee035c07280e30d7e21ea06bc44f089a035a072c6bf113d038e07080e304061afc1d540e381c2113c22583530d7e39ac44c889d0fb2133c3e085c10b7a17ec30b40e181c2039407186bf1139038e07081f5062e0394448865f0cee0954441847f090e0e6c00584d301c5039607081f50196197c33b825508fe121c07282e909a6002c07a85e910c903d618b80e3073617a443340e581fa039407081f5062e197c33b82550c9611fc243887b111218fc1b38e6b0fa61f6c26988990eaa03d4267811f1456049c44b84ed0ae5049e224844d0a0608243518845074a016a08fc0db064a17a446a40fd8d7e0382072c0e103ea0c5c449865f0cee095444288bd08fe121c35f84d31162227c267839b01c71a8402d40e181fa123c23f84870046134c36580e3117e230445984cf0c7e0d9c73587d30eaa03941cc8439064a036c07083dd078e214c2ae815b10610386460863f1cd61f4c3aa836707320c94437822d10c203ec07040e5881a016c467831d004a004c01182fd083e039407f82410a3d039601282fd083e004c00d82e681c71b2c206848708fe134c07e80250026006c08f88b106ce39ac3e98755024e156c17e841f1072038c1db88a704cd038e1488645063a161c012844b00b60c94072846f01c6152403f8b4e824f39ac3e9875506ce191418e8399064a038c1e487f11119038e06d824101c5047e07e86450d960c7408f88bd06ce344c3e98755024e0e6419280db0ab60f74427824111c5049e08f88bd01fa0d9c68987db0db61b2c248847f0bea103401282fd083e20ec33d885f040e110c12b8126823f121c23f84d301fa133c08f81f300b60e9c47041f3899e1b2c247847f004610e42ad83dd078e15740ad88510a8e30f460681f302c220f409c8bd8823f133c365847f092207dc08f83c70be9047e07e86451cd61f4c3aa8367099e07dc1cc832501b61e24365855b07ba0904122888b108e151c08f424586ce168c297884281c31b2c1cc849101c20f741c340e181b60c7412080e1108e09144174241891e0baa0fbc6cb081a121c23f84d301fa0094009801b00b60edc1d388cf05fa107c0fb82e7108507de227844d19ce194428f40fd892211fc07e86cb081a07dc441861b10fe221426786650fa61f6c3c480f5048217d4012801300360bf420f883504a62104173c20b04cf095c03442538a8e07cc2bc42418ab6) (ReplayFast.packedGroup 6 0x4c17042218026204210ec0130cf1081e0098dc48407004c65f41f78026125a078c01301e1009e0098026838f05c402a412b85720c8a00fc1f70256007c00b82ab08de29c41018c3504fa071c60a802d0552051c2cf83db04d635cc18082cb1e29071e23781f7003e04ac1218b77040630d42ec81c704fa30cc1558017040e2ec474186e70de632dc15c81d0841b14e44cd832c840f09f41218b7714e23944025804d053601e437386f3196e0ae418084290865080e1218b771bb6090c5bb820302123052101c7411c4907de23781f71835080600986b7009201c401582011ca2161c34b85c1019e160a100c0130056012435b8e5104c61a5c27a823483ef007c0e08c15035230d41ea812b807e04aa0e0c2b111d504ae2378b30803f135400f410d8b0e1b4a043c2790046030c76a402380921d3200fc4ad007e021c00f846f1662305461284111762090c750832116ee1b9c37580430de61c1c7238cb7004612940958c350bb20704085810d01d1070675086eb0e0e1bbc3b3873506420a9416f81c10b0e1c8411c8005043a1c4c07441c194d629bc16f85ef0d0e087c1e18369046504ae15281f2804711bc01f8b31184a305404384111d421b9c37587070dde1cd45d88321054a111c0dc8023008d03de14c8db0803f021c01f8017099a11bc5988a711836305417b8c2508222ec410883210dde1b9c39a86f3025607042ec808b01862ddc65b80f705c6007c11c40f791a603dc48241c19662305461284110c2630d2095c46f183600fc5988c1504221bac38386e70efa1bbc39a8c25010e2ec4190841105ee12b422381b900461c8411c8003000a098c07680e90b9213ac2d5811b1b5e146a011c5870b96098c76382331286000c00282210046327205acec713d1022e00984a50f9212241164087802600fc043808b08de2cc460a8c25054a02d461a8265002a235a05ac24316ee010c0f9408b810e00fc2378b31182a30946198243054a061c5bb8ea100861b9c3798cb7057207cc0458c34810f1c3c01f84cd010e098405a846f1a02306c0c38dff07c62dda05acb37184209d41f18b7c810f00fc1368017099a030c024826104a211bc680856f14e2306c0c386131ca230d413880511cb2021a02fc4e50996176430787fd0e8e025c20982271a92057201fce01007e00a450e80b50256307415d8203007e307402f8c3b05ae185447e412b850604ac01f802919b602d412a8200825702d4021803f005212a4041812b048a07dc611412b807e00a466d82e9016b3804172403f816a00a409583ed007e017c5ba8c1d02561fdc1038013008601bc14c81f3041900fe095802907da04ac615812b04ba094c617803f025503de19b80f709f2147a01fc05f16f230ec15f8615096211146138a7714e60b5c01f8055033206542ac84f91766309c71d8c17066e0c844c4403f852a174c15f86490dae33343a086fb0e021d3c3dc8621198614ac7708607038200fa129c12b04a6099c2378eb7184a305414f8043088e0aec3e6821f0dea1d0414383810ec6066429982cd02b5099e02f812b04a6004c2ec89e7094e005c140869f1c0a01fc244855c84a7099c130802905761f3414a86f50e361d04129826d056638ec26e83b902be0154324838317720a2c23c8d6684a70a5402181f304a509b62378c1484cf017c136412b858604ac13342cd818a1b3a095ce0106d600a44b4819700aa057c15a89830952017c00b812b05ce149c16682eb14f230ec6178bb305f21bd431081bb0d421dc405e820f19ed0be627684450f3e1dd43ad854f1b4e17341c942eb805225a40cb805500be0b34293846f186a1fcc26186f484cf099c161ce010585099e133825505d50bd6276854a85d7380417282e705d230bc613844518760afc30a812b00be0b5c14a82eb06c625cc03f82b31276305c2a0830485d71e443c787410de63c42174c26108de30d43f986f50e8230d415f861500be0b5c14a8db112e60acc60a42e784a230e2172c05f059b09b45bc42679c02099c161cc1d050711bc60d426784ce017c1418203802629e42ec84a900de080a141c26d04031f3437a874105763adc141846f184a1d8c1008c1485070a4c14a8c1284db11bc5bb426780aa017c1368e0104cd09b60958c1d18462dd461084470ba639a429386fc84cf04ac1338c3b185e309c61c86490ba611142938db884cf0944130829502e60e0c08b8b7f05761f3437a871b0e821ca4002828684c311bc612409f9ba236aa02fc24300be027c12ec01300de099204fc029014a336c05283b3013d096600986d909521f240a98ea6813f017c05280170952132c38286d9013e3a9c0da85d91d1e02b413f8e5884ab004c2548e4280bf3804052805f094e335412c8c1d187630bc5d9802908e6195c7538cd719b60154148815f182e095461380c706421d0c383873301da114c023425999ae129c75381af02be195c148847300aa01240148cd504a609641228baf0fee031c1c184350e8a149438f85a884b30af430a82550e863334383874f08de0bbc60a8bb1184a098c19080c71aee018a12ac14b0c92304a129c46f1869017e052812b00be307461d8c2f1872335c2228c1704a60c1202fccd7009200a42378067183630d460a8263057a185402f42538a4e0ecc02a425188de30ca08bc5d30a4e0e0c08b810e848b))) (q (ReplayFast.packedGroup 6 0x117c166815505c601d422f846f059a020c6508c5317a200a40598e091b3636fc5cb8c6b04c60cc418a408380ea117c1668d9b00ea117c1668ca1010602cc042846f05de0b8c173818b088e00a47048875171a2dbc01e808e85df187c5c0418b8166072c0c58b8d170236fc0c283211d8e2322173c61f16cd020e650807508be0b3423782e3088e010c014808318862f0429481a305cd020e0598085016600a423782e30a5212a4041829106760c4c0598043088e36fc1318315018e0bba18ac529062a1cc43e64313895238f40af852917da0c4c2938d67195a1f3219dcbbd17922ea43e682bb043e0e0c3b5414d852a053217fc04305fe1b5423c8eca866f029c66b4331816600a46c681a319ae31ac63d8c53064a1f7c5cb4325888e010c093847905fd0c5e2b8801e862b00a40d18bfb053e163a189c0290b02068e0d1896886231f7c5c043019c022f02040c029014a12a466d81b501010bfe0b580c7043e0e0c368871d1acd0bf60ec8d4285df1f3410f8d6885d7384c00f414d837a0e0c0b2814c85d31a7c41185e285cf2fcc04787f68597131c16542e58a6e07da171c07508be0b34254819c822f05cc08b42e1899237ba166c4d500350b2e29b85e103ed0b26135822511850b0e0dd812a84c3174c3c241f58a4e2fca045c4cb094a17640fa82351d1e022a104c0710411022e0458a5f04c1049e09387cc850b1a7c4118284855304a452f8e6c850b04a4360859114be1abc3b48e6c8037087400d42838d3e208c094426f8a5a13240fb4265841e17d44118cd90aad090604d8256847b1a943ab421d802e083634f8ead10461b04278818902510466287811883532e041218c42824f0a4c15d85a70de9006e00d81270486363400f8e0108de2cf42bf81a908de15c425680171c02090c6c68b0b04fa08743938241163225fc593822d041a17ac2e5420d80e638046c6824104de131c4e5823d098e176413e8d8d18f2183c18086bd0b72106c0a081fd00da06ec1064251898e176413e8d8d0cea32dc0dd82b918f2183c18086bd0b7208340a0806c8483131c7008d8d139609f47288ce500960a0411ec2cb0025087626385d91c02090c6c68b0b139609f43798caf0efa26b433a8cb7164e06ec15c853918f2183c35e85ab0b72118c0a08505036e0944036c00f00d90836196820d037106de08c8280835336347008b5b04862c2c2bf827d0b9226c412f824103e62d3414881d0824f006c6c68e0108de2d6202fc4c7043a07fa01fc5b10509006e237801b0352007c700803f16b215c45a184ad099a2d3417b841d02fe017c0618b0b0afe1fec76a82630181017e7008b59169a05fc5a1841d05ee272c59e85d900be2c640dc83210d6e0d0415b8933125e049c164405f809201c470089cb0bb2005c015813907c639442b786b70d2e033c7168027036e0adc02f41ff898e3a3c66281f6807f176400b84c71d1e12a403785d9007d07262e084e5004d006e23784ad003e380400d8b3d16862d645ad85710c2a03763f684d08037380400f80170036099406e8c4318da07fc5c281c91782010c10f81f304822f2c14887f717e6065c6d941c98086260c12087f681bb12b42b88e0106c6315411e828317a605e45cc80430952111c42c8cb70526087c37a86f90d9e1e7c3a0872d0b6e11e40e4854b056a037476c8c7c85072ba4254898318fa05fc069877110b20b5c47d825d80fe24e211ece0115d200a425480a50092124c6ad865719b601945e98271047a097463e42659c02324c6358c5304ca1a145cb42678fd61bd2132ce0115c200a425480a50092124c6ad865719b601945e88271047a31ec12ec141083a0c8404d89008037380400b87910f1e1e54379872f04ba006c63681ff1cd22e120ffce0115561f8200dc5710de61d04700826503fe052c00d41ff805212a405280491d4e336c032815f023607fc20e814b18f909967008017152631541f587e11701006e00d8b9884bb1e443a08c9318d6052c62940418706095c483403f898e044c0fb401f8082007c132803f166629e400b8e01021230bc60b829b04b9099600f8c391c0230bc13382648503131c0698c790d761af4136cd0f01c9099e00f80410bb229e400b84c71a9a1ad44198b230025099600f804104fa09945d987d71ca1099600f8041007e2ccc11cc27d1c7e0c1a020c03f003e2ccc60e8297008230ac6178a79002e0972020c041003e38046174041803e099401f8b33183a38543768cc90dce1bcc0208b7909621334061826704da007c61c803f16662ecc0c184ed099e08e2136cd17007a1f2a133c2650bb200fc00f8b33183a010426680c3052e29e400b88f1103e131c6b081130bda07da132c01f007e2ccc60e8e150dde1d4c0208b79099a030c14b8c3b0c2a0afc17782630b9226c447e83571dd5098635385ee808301042ec84cb003e01c453c80170d6e004e1a081411ac2044c39b801301c9010601f801f166630747008c2f052e29e400b804118720976094858714be38a42a44041803e38046178c1d187600fc59986151c2a1bbc3a98049052e29e40208e510b961e5c5d940418992012400b84cd04c609fc13882ef1cb20ae4020809c84a70e2c39d401f9c02007a128c15702ba06e41e883c90601091613c8a36847335b42a840138026125211ac0130f9108b60098e42844f) (q (ReplayFast.packedGroup 6 0x8d474186ed19921bac38386e701be002418384d501660a840df816b0fbe13b46578183088e280c5b98527018e34743118b03193a03b4075810b0802011418f834482d706fc2768e830dda332437587070dce32bc06f816b03ea1a344248a5482d713b40b541bf81be068c3d68a008347176426381f282a717642638e8f045a078410e40b381f22a74009408f81be054c0478c7517b22d8c06f8eb718ba12a40378aff0bb2095460680b30b22166c09ec2cb03fd02ce25480df0be60ad4192805a811f054c128823501be00a40df81a300b6095475b8043088e02cc623808f17ed02ce01480b3034612a475b806f01be016c2ec84c705963a3c1ca813d064a131c74780df14aa062a09ec0f917e204f415d8383027e085c47b41bf81be00a412a82591c02010c25a81d1037e30044bf8c3084b3057c4b48806837f037c25a8eb7008606fc254806f0bb2037c26381f70a42096415a805b04da0c9402a426d8bb2131c7478043096a037c4bf8a55002509662768e6f1bb21a1c2c382d8846b037c5158a2d0025087626384810b121c542b48b2f0d7607f6284826c82a7037c0a98b6317420794146808082a707f426a80df1c02087412884a904b22e5411a8081065e054a12cc029095213b412c8e3d0346057c02d828d17062dcc19080c701da352c394428d8052068c2548153046909660408a01140a004a128c0df13a2274c009421d8bb22dac58e8071099612a401480a503ee336c0a941fd81be07f412a8b0e83fb037c0f289d103eb176426581f39d1e004a0f2c0a504b106fe0df8bbe813f06f404f41d1983e25fc5fb41bf983225fc5f841b782e22eaa0d4c07301a2009a0c9c42d0c1d054e2658d3506fe054c3ef81b482d72dec4248b72828312a432b4137858e075208ac13f0a39044e39e8111804a16f207dc17d02f6322206fc4d50021020e15188c6801f003c75140478bba0b9200dc4a11aa9005e063816b01d9004622f801101be006a008c46f008e00440f28e01152607ac00b82df035209f40888c5302fa392c5f6853901062ef472880d101f61bd43748ee313f2064c36281371b2d03ee13e8e5100960224549845f196e0ae414080fa8107314c02180891526005c04184ad08be036c7418e470dce06ec3798cb70572044c155825101f5044e0dc8e7d01f6104c2638c78822307ac10e40df9b360042023ce010022011c08a8141053601e437386f3196e0ae406f8d9b08be007c25681bf1e2605f42ec85fb0086111c3be82df18ca131c30785ab08c613842838efb0f35037e03c86e70de619d40dd8043095a111c22f8d9b003e05f42b88e4b037e01e437381110dde1b5c39a81f3043e31945738c05018a14e40ae8381051a11e42ea85d70ac2379432184df0c4a1b8436f87af01be044a0a0cecf08be366c00f8e4b180609f457082df0196010c04184ad0dde1b9c36b86f30efa32dc33a82b9037614e40e885d9098e183c30885ab0b721af423181410a0a01b40db832d02ba121412841d19c4a324a023ce01022a00440f28243008e0b7c0658b9913ee004a023c45f0bf6090c5cb8c8704fa1bbc39a85c90b9626c42c3804d04be39445b3829b008e2e3415581d083cb004422f8d9b003d053e0368a24822b087469d801080f7032c029401188de3804041807b1686310c0088c6d155618a422f814f18d607d400f8c8702fa15c4376872d022a0a4417b86a11d5e1b2c36080bd041e16442cd841b0d6207f431a81bb19ed045663680831686117c0fa801f18d6321c37786d7022a38945c24115990e1bbc36b8aab0c520124171832303ce079408a86971ca22f02171c9fd18d907d60418b4318d618a42568447027e3b3c37386f30efa1f7c5c2851f0e6e14740218cb705c6141428484630a06180c70981f50dfd0b8e09f87e3059b1a6c2cd86cb0d821034072407b859a01ec1ea8e0100220b8c572820c85c7004470082cd00f6084464982a10dde2ba4572875308be0b8c5cc80490fbe007c17385c91362394412f8bd3064606ec0f080e318090b9e024826304fe09c472c83230a4a0ae403082ed0e6e106c3b2869685c712b410886e70de6022402188590121055634886c280f70b340088e0118aa01ec6298a91041901ee30a84ad08be01ec0aa801e80f70b8c5de8139010628cc5c087f30dea1ba43cf8e130a3e2fb427581710a4e01ec2a782f70d0e18c2171c615095a117c7418a2f0dce007c37987f306210b36166845f00360044700808316b61f7c041868516150b360418e01167904560dd81e101c62fca089c58d046d00460898011022a132c3ef85d91d1e005c009420b818a31920aac2971e2504564fb89f5002502ae0558e3304fe36fa008c00b0021044e089800b0509044e0898155008602242568e0118d6314c10886e70de623740484113822a055470084c7155618a402184ad08be176408986e70de61df404882b90c22183c35e85ab0b72050410541139d063a04643830105d62fca009c4c70226353435a818b1646004a08ac11502a9004e2ec84c70f661ef4009411588be0454317801e831704fc300415588be006c08ac00b1a9a176409f84c70d6a10fc21887b30e6e0d843fe405f822a009a008c59d0942116c00685d90942167416e845708b61934008803f00bd053e314820c8107020c6ca821c810b06640a7408380ea) (ReplayFast.packedGroup 6 0x2adc314805b0162002463b8e13025a2fda006c01502be39842f3800c802b005403089d10419018600a8e0116c600245b287df161e12dc4e989d1027e03345ae8043026200ac709809f01a62cac293811d09d614040b886870d22153c68786350f3a170407285b50efa018417e41718d9608f434b8186826304fc4e989d1016304bc1668114802b00540af8e61002a0034066843902be1f7c05881cf042502c60048169016205c41508131065606dc5ec4171858e05c4167413198ba05c45f840b1993605c41654015816230ac3ef8303094a1a7c288805b1d5a0a8c2968009019a06fc27882c70d3e208c1518009045e1b9c379827f0032005471740b18bce02c402d80090fbe033407e802f1bbe006c2c3845909d604c4151807d0dce1bcc0d687f31706023c5b541ad97aa023c62b413198be023c5ed40fd827e04bc3f181150c560b32058c05b054600e404f80cd0262036c00487df051a1f8c0588df904fd02c606687df03d6111403e86e70dda332405881d7059e149c0d686ff0a9e0b142a585cd0d0e161c2bb85ef03a61ea42408ee90f0203f450080e481fb03f423842cf992a03f45d041d7896e12cc5cd40b18012075a006c00d1c2602c2165cc0f1c262f6a146c2c71c260a3213fcc9104fe322a163cc0f180e03f45b9428d97b62f5407e8b6a850b037c5b0428189da361a13fcc690fe62e52136c0df1689096618684a284ab14cc355425181be2c3200ac01515d908fe37a8092847b1b2c20686c0846f037c5aa423597ae0344605421d81360bea030c5c10b9616ac23180611499085e02d808f8302023a01ac029006908261ee86ca840f05f4309420398b62d841948c728403316c641832117ad02ae0558593003507fe14e889a83f707ec57d41f5854605bc03e86ef0dae19220f9c14b167d079606f8c6683bf161c6d341db8fd61d4208ac51f148a04520ecc2bd11f9075e64b8b6504ea2e8a0d0c1a119be01cc0fb41d388fa18b202fc16700bd047e0eb811e83a30e8411f40fb81f6076a097c12f0e6d072615e80ca837f129411e4011845200420d4c01f186d061e218843f027e3a2a058c0b100b505560aa8e070d850036006805a816302c45b18185163902c60c3818117b10036058800d16c5068e0d1839703460d24203833507e9068e1f983f106ea0cd20d0c683072100c601881911df9064e35086c683170de400d41739c02319a004c465001105ae15085f682a700ac0d440098012002c0d1414d8ae206f40ef413d95ea12ac5284121896231c41ec8bf482330d2c22140f5858a08dc2758d7c81d700a407040cf819e311414a8c4a819f0a6414987f68167369c3bc82f4802713b416c400980122bbc5768012815b0adc2f840658642060403240ab805e13cc22c40a1968e03cc5fb409f83a60462047c32110c61c8407a86ea811713b41908065918a03b2004c0090bb2131c74782df0196004a02fc4b50086027a01fc0c70706087c14c82fe801b05cc5954009801218a40d14009801a12a411680df007e0024006898300b612a40ce806f09260b2c1ca81a306a20d4c1c68a5502420b4c19f868c801b0034128403f801a129406f85d9040e01bc01f404b86a2048201fc9d10509006625285ef0b4a155a006c0df009600640068285002b09d4500400d8fbe006400680df09aa00fc25280751832022c5c18e4b045a2fc2006c04b054208a400c84a500ea176426382070412080c00a800d0186019440182b70d4e14b470d812f0a2e15a46768566809700640658284808328b451586348033037c00c8ab70c5201d40048041188e062c04340419d9e006406f804117122adc31486e70de632dc15c818b0032037c0208ab70c5201d400480c31a2e012c140404181be00640048023188e0a6c02f403f834203e200cc019011e002401f82971c4e037c5008a05031500fe03a80df010e09d45c140198012010404782110dce1bcc3e680df05421bbc39a8019140a28042ec8e1316e605c401f8e51009a012c14082b91a220b4c204875d0cd2084a01fc0d3098e04e413881930b62147c28e85010a1e18d434b853703b21c5200cc139140a280410f802b00ea1764061806b00ca16b400c8d1904c609fc138804b172208cc6cb8587063a00fc0828501027a131c14086bd090234442b6408f801217642658e8f011d017e10f8229005601c402485d909963a3c728856f04c6329c2c380a10c1e31e405184e50832017a050c0490ade00ac03882211cbe033c0e4408f805601c4024822105a20112020c00901be31d40478b6301be12a40ce8c3d00822e8402184b51306016c3e586f50e361d040a680aa8083037c4c1805b014230f420e8040815708b4606404193060284265805b09522c0457f81e50bf202943828657181a337c16780410159023e06f8c75011e09d45d0408f81be0024047802318b9023e06f8c750012037c15082110dde1cd45808aff0bb208a410040458092394402886968013037c0048b0115fe004a004c009011e037c0228bc51d061b9c3798761196d011604782750013023c2ec80df046a060c74186ed199200245c48071099602ac0228c688157037c0048b89156e18a404782351d061bb466486eb0e0e1b9c65784ed0156307c424815317ed011616e8e1f0d0e14843b6854e8013037c0048e0115b62b740094009811e)))) (q (q (ReplayFast.packedGroup 6 0x660128019009f004470080bb01be2e4c02784c108d216ac030804f098211a42dd80111c0227dc0aa40619c02004401280df172601d425784cd01862e14323861506ba2e02012c0cd099a01846c6800d0012084c01280f1099a3634006801f01be18542578011173a3b6c3c9875301422da44c180bc814312bc2668d8d001a007c30a8edb0f261d4c3c8879f062e380400880df172600a43118b7101c202f2012c213099a01846c6800d001203c40308d8d002200942378b8680c3033426680a105be003410980b101be048458d808700c1048600880a1099a0b7c006801f01be2c340248e0116aa111410980b1062e0d8c3c985a10f221dd43cf89cd0c2a12bc0bc84ed0c46369c17a85511652148c32082e10572074c114806081430334050824304d903762668243001a00240788b38817b157c5c740a180220942012c0111c022e146c68b0a8023135400840158b0e1d62008c089099a0a0c0f580df0142004400a802500ea030c05e857102fa0364066807501be13340048c5b054223bc46882b70d42082206cc4cd001209fa067c21512a9009600a80110506037c04484cd001202f42b880cd16c2316c63982d705760a4c47d897100fe0ad449c817f190500560668283017a00540678c870dce32bc25886f3135a1334004801101be302c039827d0a7e172c2c38024819f1334004801104c902f600880df0016133400480cd041a326200acd8d03be004605086150022037c2588015019a05c462240158142185400882130506037c044800b099a00240668c71168a2ac42b884a905ae0b0447d80151786260c06987f70ee205fc12e4015899a0024044801105ae0a0c06f8213014218546388571058223ec0b98179029a24e45fa819700fe033c4b84011802212c40b8801101be033441587ef189500466c680df099a0024066801504fa20ac2e589b10022161c02682311ca22c6a050c2130142062414180df0962133400480bd00ea03341018571193102f610980a103120a0c06f84b1099a00240668b6118b63264639802909563b6c605879301c21d4c64182bb1af5028606680a10426062414180df096202f40b583f718b102f625883f701b1028609080a10962037406682130506037c0f881b701d604f40148969056a260c09082bf031207ac044800b099a00242b88c09037a04bc350842b05ae02f40f4895e836f033409082bf05060284109818901be12c40ed81b709a1076e06680df0ae232040ed8d7a83e3084c0c480df00c202c2090c2830312084c05080df096203345a280d9024200a476d80e1036d028611a80cd014200a4109828301be12c462c84ab1db62fbc3c980e10ea6157c62540a18312037c050416b82d6084415086ef0dce1d4c37981f0836f1e443a0822e83130a0c06f84b1099a00240c4821d07ee06dc0668c98836f06dc00c821d831236340efc4cd001209620c4c4b1046e05c40668283036e06246c680df0962022405882411db609f43c887930f1e1d043ba85a10de614e410e85d3058221cc30281bb0b561b8c2e281df163508de0c4828301be12c411b83f7019a31620c4c1b7003208dc258818905220b0413e875f0b9108de6c68235819a00520dbc0df099a0024700825b096206dc0b880df1c020334627419b833639f20dbcd8d046d062600581ce82ab09f4027800b0982119c23485150a2616cc21e85cb0312055200cc4a504fa002c2e581b70bca0062074c32101de03a422980050e4107c615f862103e20bc2012c0df0962326418389ad0b9208d45eb89b1005600920f2c0cd1c020792059c4ed01650a0e05d80cd003d08de066823684ff033463942659c02037c12dc0cd191909660668284846f380411b40bb899a003405d84cd1b260032129c3cd02b9090625580df1651004659d8011169d087610e8b0c83b3030c0ec4231846203da030c4cd001a0c5c5a2806106c508c67858230843b08745a7422f8452033c6d841738c2a05ca10ec0f7167d085e055839f0d32094a0ecc2d703b1084e005820c80331a7c14189ab0b36164414888230a6200620f9c615095e09620ebc55f190102b634f80ac837f06fc25141d383a6173c3ad86070c0a19c42bd878283a7196432d8608839f12940db41ad83c206b407e41bf814e0c3a0dbc69f04c906b6209815083431e2c605419d8536087c6f8807882670a64099418787022d220b8c5d30635055e0de80e2827f0e4434081a082630a9c274412d80122e7a095c00916fd03560ac8157071203541e240b3818e149c0b380b31b4e13140f78ce2823b25bc49b807f11f1018e0248241043a018a08ac0491ca2011413181e702560bb2078c4c9009201c425480a51c221f3c6af837f01020b546b18d8304b603c207ec5391e01036606f8c708163037c5af40a1819a3112007c0d9001d027e2c3857c80c31e443a081f2802b037c59f400d801a002c00a84a1005e116c2cb8459027e1f8c27e86b10d221b0200ac00d0016005410680fc802b04fc006800b0056027c06987e302e21a4468780e50d7210c4364400d801a12a40ce8e01027e3654014811d025e1f8c08a862b0c9a05c2006c7df001a005418184a50d3e144402d800918ee150c0504015968e0054250802f156e18a40558ddf003637743588691188e161c22c8bc50d8e13ac21c8216802b179c09f8b4718ea) (q (ReplayFast.packedGroup 6 0xf400a816b031204e416085d3067a0b3c3b740ab815605f472e40ab8086001c04784b7007a00540f9805502720b0419e805b04760a746fc8090800f0074139803d0582174c05587b501ae03a429380070352130c6ed40e9803a00f425b808f058202ac06b82730f6a04f40ed80431c91035e09c827302620602055c5d3003a023c01e80150402001c6cd81f2811f1c3c02cc0cd007a005400e816b0086023c08480e4807b02fc00ec4d5003a00f413a82fd002a02ac5e3403d803a135400a803d00b202ae3f48bba807b00f400e82fd002a12e45eb403d8156007626a82ff05fa01d40448c4d0186007468b803d01ae05540b8812f05e6084206bcc4d09aa0bf413a825b0fd204aa055c2fd002a080c02c81f08037060c7054015989a006c02c8014811b0b940d4401b85fa005413a808c802b0bf418f80150542075437386f3003619d4046c0cd02e1006e17e801504b6006c0f4827d011a016c18f82a103aa08e40f286ef0ece05d40dd81bd036e14cc08480df054a0c8406b80e8811b0bf400a801b03d2096c11c849903c9005618f801503be0c7c04680cd0351023618f80ab08be0614153859f005a09f417e82c90491005600a81d50dce1bcc25b82c10119005609b81d50dce1bcc04487e9030a005409782dd196d005615581d50dce1bcc37786d702ea12dc16085d31cd2024c0488155037606f4001800104e6062414780150702066c09e413780360b0406681370469035e08d81ed029e0eea055c7e90241006e6ef8c2b0156010c00d80d71da6055e066813c81af03340aa40ab803612dc18f80ab024230ac08a8c871aa61b9a055c01b011f12dc1608cc11c49006e17e831f05420a3413f81750036377c0178c2b0156161c06f845903ca13ac0ab808f036e016c06b839f0a760e2c10b81710aca111c021820b02b90c7e6868d9b0019005603b86eb0e0e13b4183801501d90c6e101811702d50c5e293807d0de2043a125c29d053203820acc24b02b1059e0bc8166862b0ad40a043138c260552188c14b02410c3e30981a0861b0a84184c1f500a90c1614180e1029a149c22384b306090c0e0d081550603149c08742698b3e09a20b3c16703ad0bfe686800c838f05f40e342fd897a00220cfc50514b504c60cf813085f701cc29981f681af128406b42f78e0e1f9202fc38300bd0bd60dd81bd0dc60a0a178c21f01c90bbe16e809285cf059c0be828285cb1fcc172862083ff05d40a241858fde016a045c185011503c66c680f080cb0a94032416f82de07fa116c2e70459021e006808685d713b4424418181e6016a074c18110c638e407442e7893600220b2c41d053e0bb208cc4090231047625b85d30582087c1f78092819f0e640f581bd02ca033c184811c85cb06f40c442e38e8203da10cc2c1198203da005c00b04310106005804085bb002c2a142d9801635c2169c00b10b90516005814485a3002c19942cf801625920e6c00b039908ee005823a859b002c52b42cb80162c0202dc00b00b50b1e00589d0857f002c5b242a1801630fa148c00b14550a360058b04850b002c59a428380162caa13fc00b160d09b60058a7e84cb002c502425d801631a212dc00b18ed09660058c7484a3002c55b424180162d8a11bc00b15fd08d60058c8a845f002c647421d801630c210ac00b1729084e0058bce8413002c56e420380162f6a100c00b17b107f60058b1c83f7002c51641f380162ed20f8c00b178907a60058c9083cb002c64d41df8016307a0edc00b187907660058c0083af002c5d541d380162dca0dbc00b181d06860058bf0832f002c60641898016301a0b9c00b17ed05c60058c9682d7002c5ea41558016315a0a6c00b16b904f60058c94825f002c637412d80163142095c00b188d04860058c18822b002c62e40e580162efa070c00b1681037e0058c5e81bb002c54e40d980162d5a05ec00b168d02ee00589d2816b002c5b540b180162e8a050c00b16f5018e0058b8280c3002c5d0404f80162802026c00b173500960058b0e8033002c5c440118016003460f400b819a009402784cd0012004402680230506037c00c8c5b0542018464386ef0ea607ec0058045022a10742158c82809b03340128283009a018464386ed199215c40be8019099a002400880df03f601240058bd709da0c1c31185510b0e068434382e1025e0f3c07240618426006426680090022012406f878b1931013e06f80110486006406c404d803213340048264804b0334012804d01be004412181eb003213340048b61005212a420b80a50cae0dfc2498cdb00c602d41008c83083a2402026c011048600940f582130032133400480f11695004600c8011099a037c066812c804b084c00c8011099a002406e8b1102563634006401f87a6057200cc025009a00640f98025009a12bc30a801f07ee037c10985d3057a385c0ce875118b207040eb404d819a009400f80df009a084c00c8243009212bc0058c711562321c26486f1025e174c1c2848d17ea1484170815114821ef435881fc809b006412181e4803f133400c8243001a37dc00f4019850601840668025009e09f400c828301be12bc00884cd00122e7464385d302121bac1c2877716e2172c2e489b10b0e13940268da702a62da200cc28300320186066802501be07ac03a8011099a00245c3861503b1) (ReplayFast.packedGroup 6 0x1d441768263001d01860a681170505003e0168019052a090c006804900e23944034800f004e086c65e87430e8a1b5c383871f19921bbc03c80d9050a07f41758282801f0e64062800f1b32161c0ec8283060e075a02fc0e103ea068202ec39900b30064121800d0359015e75680190012090c00680f0809f124c00c4029803208240248071005208843f0404d849e09ac19382468087060c0a2403f8032090c0f08172807b07fc0bc81fc806f0064121800d04fe09b412880bb040e0372019c0490486105404b8d6300cd0096012828502d207ca012c01d050605840fe401d82d2058c0eb4019800200fc00680a100320024058803d00b6107400e8025054605ec16e861300c6385c3a882ed04c62b1200ec001003a380410a401d8002002401f82d700320034050803d00b600cc0308d3d016a007404281d2803b00040bb800901620af42e9829509521074324838306321d740638745003a0c84381871f0d0e018c70d8149056613ac732897080670004004803f05ae006405882bd007a016c14a8029001a028420e817f006604e401b81d3022e010a01bc19101a238ec49b80ff06ea38b2019c00108a200f402d803f00320a5405a803700661d0c38387330eee11542c385cb04c609e404580628067000401f8019001202c415e85d302960a240198062807b000400480b1007e00340508e01042a11142e9803d0052260c1f680eb016a01840e98527019a0134259810f0dfe1c34391879d05d500f6000800905ae006405882bd0ba6009401e8297033a239c1588062807f380413e8e3f000209f4004803f016a235c3da87d6807f00046c68025042a00fc132804f02ea015c162856309d60aa40304057800204240318d8d05360092021c0cd009900fe0008d9b0141005600a81e480732a542b64037800202d427682148063059c0cb81610401005600a803100022e2c09182588063000412180bf00c1005600a81230bf60b7c00680f10246135408a83d5048100560008c4d00c1001e0cf851880033134018800705fa005415f8001017a099c02b4001800e00dc14280bb05fa0afc163800104821a7c094846b0e96161c02d823103f900de0038039050606f4066814d00860bf415f84b70452087c2e982c1012a092c01b805a807300040038241034e001c066814d00860bf415f84b70432016a01bc001000e090405d82c708d500560188d8d0002005412c8039002a000412c82fd04ce079200ac0150952261200ac03f035e016c0cc81ab02be016417e8037036e05cc2e98127002900de17e81bd006e04cc0638202807f06bc02d81990356069434681f304da01540c681a9088e00fa02cc2ad05be032c0e7403d85fe030a01cc7cd02ad00ce10d8032806f06f404482fd05ae0e0c0a4871f0df200e412d841d057600da01cc089096e0bba019c2b30066167c13b403189aa31340184037852a033a018c00101f2083408a4001989a000200ec3bf051500560668188800300dc02c84d5019a00742e982c1096e005418f800104ba077c095812f088a39a401e86f502e61d0407580388003033400e82c1096e005418f80310dea02443f98093011a000411a81a902aa06ec29c80eb0296328c02d874302d605fc38382808063174c16084b70e821dd40a5812d024205542228043007a1d6c0d0852101d6016c14a85d1083a0e0406084ef04c63954072401d85fa07a406682fd04b60aec222831f054200540b884b5008632dc37a86f70e821dd401880df043e0a4c09386d1050e11e4062838100ba06dc00e897f00b6260c101405d805209fc14684a90a7213bc0ae815b0406078c0ee815f05f201fc3a4403185fa0acc0188203021a369a018c0311306007402d40599b1a005201ec1bd0f0a08fa01cc0f700b500de6508014803b0a840b8805f036d005600380151c02036200ac0150dea007200ac007006e038400a84ed0eea043422a4037802a13b400e86f50eea11542c3874105fa001c15f87a1029602f200ec007007a001c17e8e69057d005617e8007057e12dc0fe801d006e00540a680430272147428280390dea1dfc02b863308c500e600380e105fa0afc171805a802b034c00380bb058e005201bc109010d007600381fd01a602ec17e82bf058e0c7c142801d050614e429e83ad00b20bd41c08501023a18d401b859901c1007600381fd063e00e406c844505fa0afc25b8285003a001c185803c80b3001c29c8107075a0bd407083810239015e17e8007057e02f43f9803c806f001c05d82c70a7214f41d682f50c6a0e0408e80e1044a00da01ec0cd0299007613086f4802b143426080571b8216cc28c851d0a0204ec31a86b90269001e01e801505fa001c101801d129a00f400a82fd000e080c02c803903d1016617e803d000e05c400a8203027200ac00e807500b2037c168821f1b360a847258079036e1bbc0ca80d10e6a07940be87a701e9016601e82fd000e007402c8d9b0541016617e803d000e05c402184b5002a080c09c801d03d6392c0db8195067a03ec72381bb0672104c406858909163382003c03d011e001c02c87e9022a321c37386f3019a39a40aa4059811e00f40558059000e12dc00e85d30fd2037408a812d02420e1402e81a0815700e402c4007803a366c003808f007a00540558201032e04e419e8184815703340558007096e))) (q (q (ReplayFast.packedGroup 6 0x90c434800900560d441a980cb051a0a440e4804b083a0c8416a898680570834003c00700120052003c0070056006412182290732013c15b402b8032050401e80190092090c05e8009057e394405d80710056088411484c9019a15bc13880451cb22a542b68539060900f600c8141001201242c286ef0ea6394401e800502fe184a01ec26300320024024807100560884121825b04fe059426480510d2e0ae40344007803207ac02680a5000e016401b84eb0b0a1bbc36b839903d606e400c8243007a05fc11482c500120adc1cc8229006e21a400c8243125e0c8411581f1197a080a02cc39903d606e400c8243007a05fc01b8229017a07f420e832100b224bc073893280b300641218399056d01360f5804d03d60164003ce01000d01660f58451095200c202bc4a91d4d013600c8243007a00fc1148399009a06e415b88c6809b0f8c00c403f82f605fc120403d85360a7c05e4031803200c47088029006200fc121803d0a7e17ec03984c90a7207dc02b80590ee6369c2c38049009901662fd8df70bb601cc666805903aa02f40a580e10b3e0ac4016826900bb0444722405980521bac3bb81e10a72016405e814b00ce038202cc6eb0eee369c2c385fb03c237dc2e68323057206742ed81e1064609ec23a8049099214e42b685c7152a073202bc1e1099203f409f840f064500f629f803d03fa07c403b86ef0dae078416986131cf603941c081c101f900fe02e80310052002401f853f00ae03c415f4057807e090c12d853f009205e4039807500ee0c1c37785870dae132429c81e105c207dc15c85cd052e0674145828901be0e0410d802d04f2056402c40318052015c00c803100bb0024101403189da017429f80310012020402f82be80bb00240db405780ba00a40eb80570a7e00c4121817301020a0c18385870da60c3a02ec53f00320204293803100ba07f403b80cd0de2043c0b5405d8a7e00c42fd800309d6017402fc52700ee216c66586eb03de0bda02ec0290a7e006404085fb000613ac0248243088a02f4066814d09660c142e984770236149c41f87e4804f009c273824c8053001c26a812c800f08a410e806104ba001c109802901b205d403c400780ba260c030825d05260174114803709d6087406c805f03b2058c003807d0dda332403282db045d019627d803680c320ac02ec05d00c200dc032821300fe13ec117407f80fe14fc02e800901e101fe02d8229043a03640bd80798012001a032c05b053e087420e8229006e13ac10488db00ba036c0bb832100f2046c03f80d900fa1bbc37587350ece1c1c1dd8065002e03b41c0826303b203140358089045e14cc64284f109f205742a9809905f6177c003408980ba14fc0dc8a1880ff0f9402e407980b60c840bb80ef0e161c2438386d70dda1cac02e829f083a01f40fc80d903761b640a581e880d3079c05140639b122c0a030c24304b9017e3d1805c800300040e2405d8002085202bc00103a500fe00080b0806f0024001cead0005001e096861303d1000e02b8f050032090c02480150006087c0028293000e036415f814b0e861ccc3bb8037007e07f46d38587009b172c1708d63152a054201bc2291bee0c12003c0031e0a015c00c8243002a00141498229006e087c0068049000e184c77f82a1051a07a437786e70dd61bb439a86d7195e1c1c664804d036e0174175805b040600ac09c8e5104c609c4119831d199e041434b80c51af206ec54a83230b2a064a026cf0500ae006400a8003000a001c309821f03d23bfc3768cc90dde1b5c39a8753052601240a1803f040613b42b185870b160b8415c85b7050e11e42a781d11a8a0bb201fc153027239446ea8738800f0064121800d038e08ec021810100b5001600c80490486004405e825b02fa0a6c2e9807d0dde1b9c36b81c30572132406680a3025e06ec4ef803e8007005400c824300ae3c14001825d017a096c00281730ba6006412180cd0faa04ba002c0190486000c12d85d300ae02f400a801102fa00340248143000a016c14e807d007e1bbc17080fd0dae061a002c14300323c14121800304ba04ac02b80bd04a2032c00a80490562041c0f8803f05c214e423a83070b0e0134134840f02b9000e00a80571e0a003c02d805f00c2018c14b8f050032078406687a30a7201e470b86ef0dd61dfc36b8707197a39ec001838102ba00140968235096609e40034005852e32f4002806905e234ac00d4069856209a2031c05700320b1c05d80e10562078429c859f00c5019e15880bb058e369c2c38063828e09a412980d480c3017c2e98f0500ae005400c8243001a018406c828501c20a0c2228527019a0534259810f0dfe1c34391879d05d6021c0fe406180be3c1402b800f00b6005400c8243001a071c14b80cd00c2015418b81a880c303340c786f10606006414b818f0dde1b5c65e821b009201c401682b104d2009a02fcf0500ae003c02d80150032090c00682a103d2037c15f818f052e1b9c37586ed195e1c1c664805f036e0bac043820280bf006478281e90562015c15f8243002a012408382030ac6161c0f082e10a7209ac1e9826902b9003e00c8243002a00341cc800f05420afc0c786ef0dce1b5c657805d00b206da02ec01902de0b0c079400f80ba017c15e8295002a0064121800d019a01841868e17083a) (ReplayFast.packedGroup 6 0x1c000831f000a076c00a8035004601d400b807d0dd61c1c136868d007e0314004c01b001a00a2003c00f063e00140ed8015006a008c03a801700fa00ac3738caf0076001c019826d0d1a06cc29c822d006e00e401885090d62343c00540018012003c08d8075063e001400b802b03b6008c00a803500fa1b9c657803b0dde1d4c008800700660ae4176826300020154036803e800300240078075063e001400b802b03b6008c00a803500fa1b9c657803b0dde1d4c008800700660ae4176836f0a4e35bc5fc80c908020004092872480130024626800480130c7c20d87e70042003c012802d03b6007400b8003004636a437786d7002a06e400480190542004c2e88381003d00960128c4d000e003c0ed8297004636a43738caf005600ec013402589b6000e00a800305090066626805a801b00bc22c84a108b613cc00685928027004400282a10612016a007c6ad001e187400784390d4e129400983dd1ab9004e00783990026069c01286a71046129410785f50be2155c00c85dd0bb6161c27580290ed215f4163400f8d5a1a7c6fa801500060024252831f1aba003c0d8802b007900d629f80428063001c3de4017802e0042012c0150049007e00f8e7c804700540f94021989a00460028010802f0a5c1424015863e001400482a1006200d400e82851c2a1bbc36b80230621003e00b800e8017005c005400d801a008400a403f94320052008c017002100f617080148047008c00a403b823e005201cc151002900de5208014806b0f8c00a403381460052018c01703bd00b605780148057012400a4027813a005200fc1e1002900760528014803313dc24f8556802f090c00a400d80e20052000c10b0001002e00f82d4800f132425d80188007004c00a8003066e009c1cc8e3b040a06d2001c0270012004c003802b00160a8402a812114160c843a18707002e13ac001400b8056009c0048013002a002c07c80df0342031c6ca81151b32014c095400b802a349401580270012004c00a800d005a00c40b9800b003a0962018c015001a01ea016c00d0196014c12d400d85be0032015c007004e002400981f30406075c0728299005605ac0168117040100b614881a505d100ae00982990012080c01381d714161d1438f802b037e0052015c02703ae004c1c18015014e002405c8c7f02be080418d86671b55001e0038012804f00240428015039603c2009cca1002612a400a806f0043132402340138026008402d82b5035e0abc4c1825500b61a9c2f8805b0d4e068a010c01308760052009c015004202a4009848b1d71008600a831500b5004e05b805b002a260c19782b5095201bc0758eaf099207dc6f585910b36161c29085350082004c11b82cb1a1d004e01480310025007e6b185c28027004c02a401d80c6282a00acc4d0031004e0b68012800b001c02d8019062a002400c8049048600dc003805b000a1e8c0f0853905c2005400e801f05aa358c12f8021034e372c2e3402189c6290200fc53903c213240248038803b090c26480490d3a15b454a8d62802b145c52040058012001400a801903d6129401b84fb004a007403884c9005614b402385db19f61da4065828d01f2184c1634005803a002400c8243000a0afc05e80cd0609001600282e7003a002401b84eb003207ac00f802900ee1b9c37586ed0de232bc3838cc90042149c175854f0d0e009c146827f040608f40224027819a0c04189402180120c3c0db401f803213241738071006e00ec27980770dd61bb43838cc9003e0b340c5401f806e13cc27f8019007613242758071077a00cc0fd818a800b00641218009003a0014095401d819a07ac6ef8029003e002400e801502fa00dc275857d0b0e001c02d82b1005a0064038804904d2044c722401d83d6377c014801f006e13ac003805b0206069c00e80210afa161c1224021800e016c08181a7003a00dc27c84f103d6377c0148019044e13ac04f877a803f00641138009006e001c02d80bb003e005427884f90b3e1dea00fc1eb1bbe001c02d82b1003200d4004802d00e2012412180370a7e250401380310042088c24081e1003e0b8201ac0190176089c0048037006a005427884f9094a38bc0154035819a00641218087001214fc003805b003207ac6ef802905620a0c0168071009200dc0fe802701660084112858700b900ce07181ef0fc9003e08c8594800f001c00784d500320124121812b052a00cc2b5854d014a03940d082d90706031c00480df057a174c50a83de80670064121812b052a00dc1cc81eb01c205ec01984f7005100ce0708019048600dc27582c50b0e02b2007c007006600f400c8243025600dc01a84ff001d00d600c824302560a5408a80a500ae06440d080350012055408b80de807b00cc01180188067001c01e803f005a006402481eb1bbe002400a803108fa02740198cd0807f006412180a5007e0a7414a80bc807f00640528007048600fc05e8e01001d00fe0f58019014a00fc003803d00963804014404b806e13ac08682c4807b00dc00c807101ba03e401e80a50992012c279818a80970064121812b001f0024007403d8032090c095841d022a03940bc839903d600f40dc80e1119a020c00c824301361cfc12b806a807b00641cc81eb1c46015a015c07104dd001e003806504520e640f58019006e)) (q (ReplayFast.packedGroup 1 0x19740004003893600060028001063e000a000c00f063e005403a800503b6008c346826d002e00d403e86eb0e0e001c000800b00aa031c004400b801e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24665 : (runProg 6 (evenMask 217) (s24665,get4 s24665 0) p24665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h47 h52 h54 h68 h85 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24665 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3988 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z805,Z6138,Z805,Z805⟩,⟨(R u27 Z1565 27),Z7354,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2815⟩,⟨⟨Z295,Z4448,Z295,Z295⟩,⟨(R u21 Z1044 21),Z6325,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1891 101),Z7699,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z507,(R Z4827 u8 8),Z507,Z507⟩,⟨(R Z1249 u120 120),Z6608,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2159 108),Z3410⟩,⟨⟨Z688,Z5452,Z688,Z688⟩,⟨Z1447,Z7085,Z1447,Z1447⟩,(R u121 Z2523 121),Z3654⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u8 8) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z840 1),Z6194,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1629 u64 64),Z7428,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2927 57)⟩,⟨⟨Z350,Z4548,Z350,Z350⟩,⟨Z1107,Z6378,Z1107,Z1107⟩,(R u118 (R u101 Z1937 101) 118),(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R Z588 u44 44),(R (R Z4899 u8 8) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1324,Z6917,Z1324,Z1324⟩,Z2276,Z3447⟩,⟨⟨Z710,(R Z5656 u112 112),Z710,Z710⟩,⟨Z1504,Z7146,Z1504,Z1504⟩,(R u116 Z2581 116),Z3745⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4140,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,Z6245,Z924,Z924⟩,⟨(R u128 Z1652 128),Z7477,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2951 57)⟩,⟨⟨Z399,(R Z4724 u124 124),Z399,Z399⟩,⟨(R u21 Z1164 21),Z6494,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u111 (R u101 Z1995 101) 111),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z5123 u120 120),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1369 27),Z6951,(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2333,Z3519⟩,⟨⟨Z738,Z6042,Z738,Z738⟩,⟨Z1525,Z7228,Z1525,Z1525⟩,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z3829⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4308,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u91 Z982 91),Z6294,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1773 36),Z7633,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z471,(R Z4772 u8 8),Z471,Z471⟩,⟨Z1206,Z6548,Z1206,Z1206⟩,(R u57 Z2080 57),Z3341⟩,⟨⟨Z672,(R Z5282 u124 124),Z672,Z672⟩,⟨(R u91 Z1393 91),Z7007,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2381 u112 112),Z3596⟩,⟨⟨(R u111 Z765 111),Z6106,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1542,Z7296,Z1542,Z1542⟩,(R u101 Z2740 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3996 u8 8),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z815,Z6146,Z815,Z815⟩,⟨(R u91 Z1584 91),Z7364,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2831⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6353,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z7721,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z511,(R Z4840 u8 8),Z511,Z511⟩,⟨(R Z1253 u120 120),Z6665,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u111 (R u108 Z2197 108) 111),Z3417⟩,⟨⟨Z698,(R Z5517 u120 120),Z698,Z698⟩,⟨Z1476,Z7110,Z1476,Z1476⟩,Z2551,Z3666⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4044 u8 8),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z883,Z6201,Z883,Z883⟩,⟨Z1634,Z7436,Z1634,Z1634⟩,(R u121 Z2933 121)⟩,⟨⟨Z383,(R Z4612 u124 124),Z383,Z383⟩,⟨(R u118 Z1134 118),Z6454,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u118 (R u101 Z1941 101) 118),(R Z3233 u64 64)⟩,⟨⟨(R u68 Z593 68),Z5058,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1345,Z6923,Z1345,Z1345⟩,(R u37 Z2294 37),Z3470⟩,⟨⟨Z714,Z5879,Z714,Z714⟩,⟨Z1508,Z7178,Z1508,Z1508⟩,(R u118 Z2586 118),Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4160,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z932,Z6252,Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7512,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z417 1),(R Z4755 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1182,Z6501,Z1182,Z1182⟩,(R u111 (R u101 Z1999 101) 111),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R Z639 u5 5),(R Z5134 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),Z6976,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2348,Z3525⟩,⟨⟨Z751,Z6062,Z751,Z751⟩,⟨Z1529,Z7238,Z1529,Z1529⟩,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),Z3839⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z4328,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R (R Z1014 u4 4) u52 52),Z6306,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R Z1814 u100 100),Z7644,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z480 u2 2),(R Z4800 u8 8),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1216,Z6564,Z1216,Z1216⟩,Z2112,Z3373⟩,⟨⟨Z676,(R Z5383 u112 112),Z676,Z676⟩,⟨(R u27 Z1399 27),Z7044,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R u111 Z2430 111) u112 112),Z3613⟩,⟨⟨Z771,Z6113,Z771,Z771⟩,⟨Z1546,Z7301,Z1546,Z1546⟩,(R u118 Z2797 118),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u112 112),Z6173,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1591 91),Z7399,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4500 u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1095,Z6362,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z7746,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R u91 Z544 91),(R Z4847 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6899,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2205 108),Z3434⟩,⟨⟨Z702,(R Z5538 u120 120),Z702,Z702⟩,⟨(R Z1495 u85 85),Z7120,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u118 (R u116 Z2568 116) 118),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,Z6210,Z901,Z901⟩,⟨(R u128 Z1642 128),Z7445,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2943 121)⟩,⟨⟨Z387,(R (R Z4664 u112 112) u124 124),Z387,Z387⟩,⟨(R u118 Z1139 118),Z6460,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u37 Z1962 37),(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u68 Z602 68),Z5090,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1355,Z6936,Z1355,Z1355⟩,(R u101 Z2310 101),Z3488⟩,⟨⟨Z718,Z5906,Z718,Z718⟩,⟨Z1512,Z7192,Z1512,Z1512⟩,(R u116 Z2621 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4180 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),Z6260,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z7523,Z1712,Z1712⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4761 u8 8) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,Z6509,Z1194,Z1194⟩,(R (R Z2035 u8 8) u38 38),Z3321⟩,⟨⟨Z647,(R Z5190 u124 124),Z647,Z647⟩,⟨(R u91 Z1383 91),Z6984,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2355 u38 38),Z3546⟩,⟨⟨Z755,Z6070,Z755,Z755⟩,⟨Z1534,Z7251,Z1534,Z1534⟩,(R u37 Z2714 37),Z3858⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4372,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z6312,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),Z7654,(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52)⟩,(R u57 Z3117 57)⟩,⟨⟨Z486,(R (R Z4809 u8 8) u120 120),Z486,Z486⟩,⟨(R Z1225 u8 8),Z6577,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2144 108),Z3380⟩,⟨⟨Z680,(R Z5424 u112 112),Z680,Z680⟩,⟨(R u27 Z1403 27),Z7059,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2450,Z3620⟩,⟨⟨Z787,Z6125,Z787,Z787⟩,⟨Z1550,Z7312,Z1550,Z1550⟩,(R (R u118 Z2801 118) u120 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u8 8) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u112 112),Z6185,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u91 Z1598 91),Z7403,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z335,(R Z4528 u112 112),Z335,Z335⟩,⟨(R u21 Z1100 21),Z6369,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1933 101),Z7785,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u118 Z3193 118)⟩,⟨⟨Z560,(R (R Z4869 u8 8) u112 112),Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6907,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z3441⟩,⟨⟨Z706,(R Z5601 u112 112),Z706,Z706⟩,⟨Z1500,Z7135,Z1500,Z1500⟩,(R u118 Z2574 118),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4096 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z909 u2 2),Z6234,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u128 Z1648 128),Z7455,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z2947 57)⟩,⟨⟨Z393,Z4692,Z393,Z393⟩,⟨Z1148,Z6469,Z1148,Z1148⟩,(R u101 Z1985 101),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z5108 u112 112),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1362 27),Z6944,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u111 (R u101 Z2317 101) 111),Z3512⟩,⟨⟨Z723,Z6030,Z723,Z723⟩,⟨Z1520,Z7200,Z1520,Z1520⟩,(R u116 Z2627 116),Z3820⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4198,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 Z971 91),Z6269,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u100 100),Z7533,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z455,(R Z4767 u8 8),Z455,Z455⟩,⟨(R Z1198 u85 85),Z6536,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2061 u112 112) u120 120),Z3327⟩,⟨⟨Z668,Z5210,Z668,Z668⟩,⟨(R u91 Z1388 91),Z6995,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2377 u112 112),Z3572⟩,⟨⟨(R u111 Z760 111),Z6094,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1538,Z7266,Z1538,Z1538⟩,(R u118 (R u101 Z2729 101) 118),Z3862⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4424,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z6316,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 Z1885 37),Z7689,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z498,(R Z4815 u8 8),Z498,Z498⟩,⟨Z1235,Z6594,Z1235,Z1235⟩,(R u108 Z2155 108),Z3386⟩,⟨⟨Z684,(R Z5436 u112 112),Z684,Z684⟩,⟨(R u91 Z1423 91),Z7073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2461 u44 44) u64 64),Z3637⟩,⟨⟨(R Z798 u8 8),Z6133,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z7337,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R u118 Z2805 118) u120 120),(R Z3980 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3990 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z806,Z6139,Z806,Z806⟩,⟨(R u27 Z1566 27),Z7356,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2819⟩,⟨⟨Z296,(R Z4456 u120 120),Z296,Z296⟩,⟨(R u21 Z1046 21),Z6326,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1892 101),Z7703,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z508,(R (R Z4831 u8 8) u112 112),Z508,Z508⟩,⟨(R Z1250 u120 120),Z6621,(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2168,Z3412⟩,⟨⟨Z689,(R Z5457 u112 112),Z689,Z689⟩,⟨(R u21 Z1455 21),Z7087,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2529 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4038 u8 8) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),Z6196,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1630 u64 64),Z7432,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2928 57)⟩,⟨⟨Z352,(R Z4596 u112 112),Z352,Z352⟩,⟨Z1109,Z6393,Z1109,Z1109⟩,(R u101 Z1938 101),(R u128 Z3200 128)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4901 u8 8) u124 124),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1329,Z6920,Z1329,Z1329⟩,(R u37 Z2281 37),Z3449⟩,⟨⟨Z711,(R Z5677 u124 124),Z711,Z711⟩,⟨Z1505,Z7150,Z1505,Z1505⟩,(R u116 Z2582 116),Z3746⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4144,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z6246,Z927,Z927⟩,⟨Z1653,Z7502,Z1653,Z1653⟩,(R u57 Z2952 57)⟩,⟨⟨Z403,(R Z4742 u8 8),Z403,Z403⟩,⟨Z1173,Z6496,Z1173,Z1173⟩,(R u101 Z1996 101),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z618,(R Z5124 u124 124),Z618,Z618⟩,⟨(R u27 Z1371 27),Z6972,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2341,Z3521⟩,⟨⟨Z745,Z6046,Z745,Z745⟩,⟨Z1526,Z7229,Z1526,Z1526⟩,(R (R (R u116 Z2695 116) u120 120) u124 124),Z3830⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4314,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z989,Z6301,Z989,Z989⟩,⟨Z1791,Z7634,Z1791,Z1791⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z472,(R (R Z4781 u8 8) u124 124),Z472,Z472⟩,⟨Z1208,Z6561,Z1208,Z1208⟩,(R u121 Z2093 121),Z3343⟩,⟨⟨Z673,(R Z5336 u120 120),Z673,Z673⟩,⟨(R u27 Z1395 27),Z7010,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u111 Z2427 111),Z3598⟩,⟨⟨(R u111 Z766 111),Z6109,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1543,Z7297,Z1543,Z1543⟩,(R u118 Z2784 118),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z817,Z6161,Z817,Z817⟩,⟨(R u91 Z1585 91),Z7368,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2850⟩,⟨⟨Z317,Z4480,Z317,Z317⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6354,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z7733,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u27 Z518 27),(R (R Z4842 u8 8) u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1254,Z6891,Z1254,Z1254⟩,(R u108 Z2198 108),Z3418⟩,⟨⟨Z699,Z5521,Z699,Z699⟩,⟨Z1483,Z7112,Z1483,Z1483⟩,Z2561,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4046 u8 8),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z892,Z6202,Z892,Z892⟩,⟨(R u128 Z1636 128),Z7438,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z384 68),Z4616,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R u118 Z1136 118),Z6456,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1958,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u108 Z595 108),Z5059,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1350,Z6924,Z1350,Z1350⟩,(R u37 Z2296 37),Z3471⟩,⟨⟨Z715,Z5882,Z715,Z715⟩,⟨Z1509,Z7180,Z1509,Z1509⟩,Z2594,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4164 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z933,Z6254,Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7513,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z424 1),(R Z4756 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1183,Z6502,Z1183,Z1183⟩,(R u101 Z2000 101),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨(R Z640 u5 5),(R Z5141 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),Z6980,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2351 u38 38),Z3538⟩,⟨⟨Z752,Z6064,Z752,Z752⟩,⟨Z1530,Z7240,Z1530,Z1530⟩,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),Z3840⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z4336,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u68 Z1018 68),Z6309,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1815 u100 100),Z7646,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3105⟩,⟨⟨(R Z481 u2 2),(R Z4801 u8 8),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1219,Z6569,Z1219,Z1219⟩,Z2117,Z3375⟩,⟨⟨Z677,Z5418,Z677,Z677⟩,⟨(R u27 Z1400 27),Z7045,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R u111 Z2431 111) u112 112),Z3614⟩,⟨⟨Z777,Z6114,Z777,Z777⟩,⟨Z1547,Z7305,Z1547,Z1547⟩,(R u118 Z2798 118),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4008 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u112 112),Z6174,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1592 91),Z7400,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2857 u120 120)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4504 u124 124),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1096 21),Z6364,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),Z7757,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u91 Z548 91),(R (R Z4852 u8 8) u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6901,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u111 Z2207 111),Z3436⟩,⟨⟨Z703,(R Z5555 u120 120),Z703,Z703⟩,⟨Z1496,Z7128,Z1496,Z1496⟩,(R u116 Z2570 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u2 2),Z6225,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1643,Z7447,Z1643,Z1643⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z390 68),(R Z4668 u112 112),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u118 Z1140 118),Z6461,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u37 Z1970 37),(R u128 Z3241 128)⟩,⟨⟨Z603,Z5091,Z603,Z603⟩,⟨Z1356,Z6937,Z1356,Z1356⟩,(R u101 Z2311 101),Z3491⟩,⟨⟨Z719,Z5907,Z719,Z719⟩,⟨Z1513,Z7193,Z1513,Z1513⟩,(R u116 Z2623 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),Z6261,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1726 36),Z7525,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4764 u8 8) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z6525,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3323⟩,⟨⟨Z648,Z5199,Z648,Z648⟩,⟨(R u91 Z1384 91),Z6986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2373,Z3550⟩,⟨⟨(R u111 Z757 111),Z6072,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1535,Z7255,Z1535,Z1535⟩,(R u37 (R u21 Z2716 21) 37),Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4406 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1027 68),Z6313,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1879 37),Z7658,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z488,(R (R Z4810 u8 8) u124 124),Z488,Z488⟩,⟨(R Z1227 u8 8),Z6578,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2145 108),Z3382⟩,⟨⟨Z681,(R Z5427 u120 120),Z681,Z681⟩,⟨(R u27 Z1404 27),Z7060,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3632⟩,⟨⟨Z790,Z6126,Z790,Z790⟩,⟨Z1551,Z7333,Z1551,Z1551⟩,(R (R u118 Z2802 118) u120 120),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,Z6186,Z830,Z830⟩,⟨Z1606,Z7424,Z1606,Z1606⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z347,Z4532,Z347,Z347⟩,⟨(R u21 Z1101 21),Z6370,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z7806,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨Z565,(R Z4874 u8 8),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6908,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3443⟩,⟨⟨Z707,(R Z5604 u120 120),Z707,Z707⟩,⟨Z1501,Z7137,Z1501,Z1501⟩,(R u118 (R u116 Z2578 116) 118),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z911,Z6236,Z911,Z911⟩,⟨Z1649,Z7459,Z1649,Z1649⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z396 68),Z4704,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u21 Z1151 21),Z6470,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u111 (R u101 Z1986 101) 111),(R u111 Z3251 111)⟩,⟨⟨(R u108 Z607 108),(R Z5111 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1363 27),Z6948,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u101 Z2320 101),Z3514⟩,⟨⟨Z724,Z6034,Z724,Z724⟩,⟨Z1521,Z7203,Z1521,Z1521⟩,(R u116 Z2630 116),Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4206,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z973 91),Z6285,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1761 u100 100),Z7537,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z459,(R Z4768 u8 8),Z459,Z459⟩,⟨Z1199,Z6538,Z1199,Z1199⟩,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3337⟩,⟨⟨Z669,(R Z5218 u120 120),Z669,Z669⟩,⟨(R u91 Z1389 91),Z6999,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2378 u112 112),Z3575⟩,⟨⟨Z761,Z6101,Z761,Z761⟩,⟨Z1539,Z7270,Z1539,Z1539⟩,(R u118 (R u101 Z2732 101) 118),Z3863⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4428,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1033 116),Z6317,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7691,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z501,(R (R Z4819 u8 8) u112 112),Z501,Z501⟩,⟨Z1238,Z6596,Z1238,Z1238⟩,(R u108 Z2156 108),Z3388⟩,⟨⟨Z685,Z5441,Z685,Z685⟩,⟨(R u91 Z1425 91),Z7074,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2490 57),Z3641⟩,⟨⟨(R Z799 u8 8),Z6134,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z7343,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2806,(R Z3982 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3992 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,Z6140,Z809,Z809⟩,⟨(R u27 Z1571 27),Z7360,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2829⟩,⟨⟨Z297,(R Z4460 u124 124),Z297,Z297⟩,⟨(R u21 Z1051 21),Z6341,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1893 101),Z7706,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z3155⟩,⟨⟨Z509,(R (R Z4834 u8 8) u120 120),Z509,Z509⟩,⟨(R Z1251 u120 120),Z6622,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2170,Z3413⟩,⟨⟨Z690,Z5462,Z690,Z690⟩,⟨(R u21 Z1461 21),Z7108,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2537,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u8 8) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z866 65),Z6197,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1631 u64 64),Z7434,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z380 68),Z4600,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1112,Z6449,Z1112,Z1112⟩,(R u118 (R u101 Z1939 101) 118),(R u118 Z3201 118)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4922,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1330,Z6921,Z1330,Z1330⟩,(R u37 Z2284 37),Z3463⟩,⟨⟨Z712,(R Z5691 u112 112),Z712,Z712⟩,⟨Z1506,Z7173,Z1506,Z1506⟩,(R u116 Z2583 116),Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,Z6249,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7503,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z406,(R Z4751 u8 8),Z406,Z406⟩,⟨Z1180,Z6497,Z1180,Z1180⟩,(R u101 Z1997 101),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z621,Z5127,Z621,Z621⟩,⟨(R u27 Z1377 27),Z6973,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2342,Z3522⟩,⟨⟨(R Z749 u47 47),Z6054,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1527,Z7230,Z1527,Z1527⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3832⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z4320,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z990,Z6302,Z990,Z990⟩,⟨(R Z1812 u100 100),Z7635,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z475,(R Z4787 u8 8),Z475,Z475⟩,⟨Z1210,Z6562,Z1210,Z1210⟩,(R u121 Z2096 121),Z3347⟩,⟨⟨Z674,(R Z5348 u120 120),Z674,Z674⟩,⟨(R u27 Z1397 27),Z7014,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u111 Z2428 111),Z3602⟩,⟨⟨(R u111 Z768 111),Z6110,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1544,Z7298,Z1544,Z1544⟩,(R u118 Z2786 118),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z820,Z6162,Z820,Z820⟩,⟨(R u91 Z1586 91),Z7371,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4488 u112 112),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6357,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z7739,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u27 Z524 27),(R Z4844 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6892,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u111 (R u108 Z2201 108) 111),Z3420⟩,⟨⟨Z700,(R Z5528 u120 120),Z700,Z700⟩,⟨Z1489,Z7118,Z1489,Z1489⟩,(R (R Z2562 u52 52) u54 54),Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4048 u8 8),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z894,Z6204,Z894,Z894⟩,⟨Z1640,Z7442,Z1640,Z1640⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z385 68),Z4620,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u118 Z1137 118),Z6457,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u37 Z1959 37),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u68 Z596 68),Z5061,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1351,Z6926,Z1351,Z1351⟩,(R u111 (R u101 Z2304 101) 111),Z3472⟩,⟨⟨Z716,Z5890,Z716,Z716⟩,⟨Z1510,Z7182,Z1510,Z1510⟩,Z2606,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4172,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z934,Z6257,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7514,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z429,(R Z4757 u8 8),Z429,Z429⟩,⟨Z1184,Z6503,Z1184,Z1184⟩,Z2011,Z3317⟩,⟨⟨(R Z642 u5 5),(R Z5144 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1381 91),Z6982,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2353 u38 38),Z3539⟩,⟨⟨Z753,Z6065,Z753,Z753⟩,⟨Z1532,Z7242,Z1532,Z1532⟩,Z2700,Z3841⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z4348,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u116 Z1019 116),Z6310,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1817,Z7650,Z1817,Z1817⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z484 u2 2),(R Z4802 u8 8),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1222 u8 8),Z6570,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2135,Z3376⟩,⟨⟨Z678,Z5419,Z678,Z678⟩,⟨(R u27 Z1401 27),Z7053,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R u111 Z2432 111) u112 112),Z3616⟩,⟨⟨Z783,Z6121,Z783,Z783⟩,⟨Z1548,Z7310,Z1548,Z1548⟩,(R u118 Z2799 118),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u112 112),Z6177,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u91 Z1596 91),Z7401,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2869⟩,⟨⟨(R Z326 u5 5),Z4508,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1097 21),Z6365,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1902 101),Z7770,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z4856 u8 8) u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6902,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u111 Z2214 111),Z3437⟩,⟨⟨Z704,(R Z5582 u120 120),Z704,Z704⟩,⟨(R Z1498 u85 85),Z7129,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2571 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u2 2),Z6226,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1646,Z7451,Z1646,Z1646⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z391 68),(R Z4680 u120 120),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u118 Z1141 118),Z6462,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u37 Z1971 37),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u108 Z604 108),Z5093,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1357,Z6938,Z1357,Z1357⟩,(R u111 (R u101 Z2313 101) 111),Z3495⟩,⟨⟨Z720,Z5910,Z720,Z720⟩,⟨Z1518,Z7194,Z1518,Z1518⟩,(R u116 Z2624 116),Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z954 27),Z6262,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1737 u2 2) u38 38),Z7529,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4765 u8 8) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z6526,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R (R Z2059 u100 100) u112 112),Z3325⟩,⟨⟨Z665,Z5208,Z665,Z665⟩,⟨(R u91 Z1385 91),Z6992,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2374,Z3564⟩,⟨⟨Z758,Z6078,Z758,Z758⟩,⟨Z1536,Z7257,Z1536,Z1536⟩,(R u37 (R u21 Z2719 21) 37),Z3860⟩⟩,⟨⟨⟨Z247,(R Z4408 u120 120),Z247,Z247⟩,⟨(R u116 Z1028 116),Z6314,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1880 37),Z7661,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z496,(R Z4813 u8 8),Z496,Z496⟩,⟨Z1229,Z6580,Z1229,Z1229⟩,(R u108 Z2147 108),Z3384⟩,⟨⟨Z682,Z5431,Z682,Z682⟩,⟨(R u91 Z1421 91),Z7070,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3633⟩,⟨⟨Z793,Z6130,Z793,Z793⟩,⟨Z1552,Z7334,Z1552,Z1552⟩,(R (R u118 Z2803 118) u120 120),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4032 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z833 1),Z6189,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,Z7425,Z1620,Z1620⟩,(R u57 Z2918 57)⟩,⟨⟨Z348,(R Z4540 u120 120),Z348,Z348⟩,⟨(R u21 Z1103 21),Z6372,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z1935 101),(R u128 Z3197 128)⟩,⟨⟨Z566,(R (R (R Z4886 u8 8) u112 112) u124 124),Z566,Z566⟩,⟨Z1307,Z6909,Z1307,Z1307⟩,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z3445⟩,⟨⟨Z708,(R Z5618 u112 112),Z708,Z708⟩,⟨Z1502,Z7139,Z1502,Z1502⟩,(R u118 (R u116 Z2579 116) 118),Z3742⟩⟩,⟨⟨⟨Z88,(R Z4112 u124 124),Z88,Z88⟩,⟨Z920,Z6237,Z920,Z920⟩,⟨(R u128 Z1650 128),Z7462,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z397 68),(R (R Z4712 u120 120) u124 124),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u21 Z1152 21),Z6485,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u101 Z1987 101),(R u111 Z3257 111)⟩,⟨⟨(R u68 Z608 68),Z5118,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1367 27),Z6949,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u101 Z2322 101),Z3515⟩,⟨⟨Z726,Z6038,Z726,Z726⟩,⟨Z1522,Z7205,Z1522,Z1522⟩,Z2646,Z3824⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4207,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u91 Z977 91),Z6286,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1763,Z7540,Z1763,Z1763⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z463,(R Z4769 u8 8),Z463,Z463⟩,⟨(R Z1200 u85 85),Z6540,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3339⟩,⟨⟨Z670,Z5223,Z670,Z670⟩,⟨(R u91 Z1390 91),Z7001,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2379 u112 112),Z3578⟩,⟨⟨(R u111 Z763 111),Z6102,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1540,Z7293,Z1540,Z1540⟩,(R u118 (R u101 Z2734 101) 118),Z3864⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4436,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z6318,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z1889 101),Z7695,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z504,(R (R Z4822 u8 8) u120 120),Z504,Z504⟩,⟨Z1241,Z6605,Z1241,Z1241⟩,(R u108 Z2157 108),Z3390⟩,⟨⟨Z686,Z5443,Z686,Z686⟩,⟨(R u91 Z1426 91),Z7076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2493 57),Z3642⟩,⟨⟨(R Z801 u8 8),Z6136,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z7345,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2811,(R Z3983 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3994 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z6145,Z811,Z811⟩,⟨(R u91 Z1580 91),Z7362,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2830⟩,⟨⟨Z298,Z4464,Z298,Z298⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6342,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z7710,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3158⟩,⟨⟨Z510,(R Z4838 u8 8),Z510,Z510⟩,⟨(R Z1252 u120 120),Z6624,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R (R Z2193 u44 44) u47 47),Z3415⟩,⟨⟨Z691,Z5510,Z691,Z691⟩,⟨Z1470,Z7109,Z1470,Z1470⟩,Z2541,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z878 u85 85),Z6198,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1632 u64 64),Z7435,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2930 121)⟩,⟨⟨Z381,(R Z4608 u120 120),Z381,Z381⟩,⟨Z1132,Z6450,Z1132,Z1132⟩,(R u101 Z1940 101),(R u118 Z3204 118)⟩,⟨⟨Z592,(R Z4975 u120 120),Z592,Z592⟩,⟨Z1344,Z6922,Z1344,Z1344⟩,(R u37 Z2285 37),Z3469⟩,⟨⟨Z713,(R Z5736 u112 112),Z713,Z713⟩,⟨Z1507,Z7177,Z1507,Z1507⟩,(R u118 Z2584 118),Z3756⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4156,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z931,Z6250,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7504,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z411 1),(R Z4753 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1181,Z6498,Z1181,Z1181⟩,(R u111 (R u101 Z1998 101) 111),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z624,(R Z5131 u112 112),Z624,Z624⟩,⟨(R u91 Z1378 91),Z6974,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2345,Z3524⟩,⟨⟨(R Z750 u47 47),Z6058,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1528,Z7236,Z1528,Z1528⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3833⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4324,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1011 u52 52),Z6305,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1813 u100 100),Z7643,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z478,(R Z4799 u8 8),Z478,Z478⟩,⟨Z1214,Z6563,Z1214,Z1214⟩,(R u121 Z2100 121),Z3372⟩,⟨⟨Z675,Z5354,Z675,Z675⟩,⟨(R u27 Z1398 27),Z7043,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u111 Z2429 111) u112 112),Z3603⟩,⟨⟨(R u111 Z770 111),Z6112,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1545,Z7299,Z1545,Z1545⟩,(R u118 Z2796 118),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z824,Z6170,Z824,Z824⟩,⟨(R u91 Z1590 91),Z7375,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2855 u120 120)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4492,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6358,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z7742,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u91 Z541 91),(R (R Z4846 u8 8) u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6893,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u111 (R u108 Z2203 108) 111),Z3432⟩,⟨⟨Z701,Z5536,Z701,Z701⟩,⟨(R Z1494 u85 85),Z7119,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2563 u52 52) u54 54),Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4052,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z898,Z6209,Z898,Z898⟩,⟨(R u128 Z1641 128),Z7444,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z386 68),(R Z4652 u112 112),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1138,Z6458,Z1138,Z1138⟩,(R u37 Z1961 37),(R u128 Z3239 128)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5089,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1354,Z6935,Z1354,Z1354⟩,(R u101 Z2307 101),Z3475⟩,⟨⟨Z717,Z5894,Z717,Z717⟩,⟨Z1511,Z7190,Z1511,Z1511⟩,(R Z2616 u52 52),Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4176 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,Z6258,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7522,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z434 65),(R Z4759 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z6504,Z1193,Z1193⟩,(R u36 Z2028 36),Z3319⟩,⟨⟨(R Z643 u5 5),Z5146,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1382 91),Z6983,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2354 u38 38),Z3545⟩,⟨⟨(R u111 Z754 111),Z6066,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1533,Z7249,Z1533,Z1533⟩,(R u37 Z2712 37),Z3854⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4364,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1022 116),Z6311,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u36 Z1819 36),Z7652,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z485 u2 2),(R (R Z4806 u8 8) u112 112),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1224 u8 8),Z6572,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2140 u44 44),Z3378⟩,⟨⟨Z679,Z5420,Z679,Z679⟩,⟨(R u27 Z1402 27),Z7058,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R u111 Z2433 111) u112 112),Z3619⟩,⟨⟨Z784,Z6122,Z784,Z784⟩,⟨Z1549,Z7311,Z1549,Z1549⟩,(R (R u118 Z2800 118) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4022 u8 8) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z828 u112 112),Z6178,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u91 Z1597 91),Z7402,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z334,Z4520,Z334,Z334⟩,⟨(R u21 Z1098 21),Z6366,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1904 101),Z7774,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u118 Z3192 118)⟩,⟨⟨(R u91 Z557 91),(R Z4857 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6906,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2253 108),Z3439⟩,⟨⟨Z705,(R Z5591 u112 112),Z705,Z705⟩,⟨(R Z1499 u85 85),Z7131,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u118 Z2573 118),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z908 u2 2),Z6233,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u128 Z1647 128),Z7453,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2946⟩,⟨⟨(R u68 Z392 68),(R Z4684 u124 124),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1142 u85 85),Z6464,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u37 Z1974 37),(R u128 Z3246 128)⟩,⟨⟨(R u68 Z605 68),Z5104,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1358,Z6940,Z1358,Z1358⟩,(R u111 (R u101 Z2316 101) 111),Z3508⟩,⟨⟨Z721,Z5946,Z721,Z721⟩,⟨Z1519,Z7196,Z1519,Z1519⟩,(R u116 Z2626 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),Z6264,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1759 u100 100),Z7531,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z450 65),(R Z4766 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1197 u85 85),Z6534,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2060 u100 100) u120 120),Z3326⟩,⟨⟨Z666,Z5209,Z666,Z666⟩,⟨(R u91 Z1387 91),Z6993,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2376 u112 112),Z3566⟩,⟨⟨(R u111 Z759 111),Z6093,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1537,Z7263,Z1537,Z1537⟩,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4416,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1030 116),Z6315,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1882 37),Z7665,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z497,(R Z4814 u8 8),Z497,Z497⟩,⟨Z1230,Z6593,Z1230,Z1230⟩,(R u108 Z2154 108),Z3385⟩,⟨⟨Z683,Z5432,Z683,Z683⟩,⟨(R u91 Z1422 91),Z7072,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3635⟩,⟨⟨Z796,Z6132,Z796,Z796⟩,⟨Z1553,Z7335,Z1553,Z1553⟩,(R u118 Z2804 118),(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u8 8) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z6190,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1628 u64 64),Z7426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2925 57)⟩,⟨⟨Z349,(R Z4544 u124 124),Z349,Z349⟩,⟨Z1106,Z6377,Z1106,Z1106⟩,(R u101 Z1936 101),(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨Z577,(R (R Z4887 u8 8) u112 112),Z577,Z577⟩,⟨Z1321,Z6911,Z1321,Z1321⟩,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z3446⟩,⟨⟨Z709,(R Z5636 u112 112),Z709,Z709⟩,⟨Z1503,Z7143,Z1503,Z1503⟩,(R u118 (R u116 Z2580 116) 118),Z3743⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z922,Z6238,Z922,Z922⟩,⟨(R u128 Z1651 128),Z7466,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z398 68),(R Z4716 u120 120),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1158,Z6486,Z1158,Z1158⟩,(R u101 Z1988 101),(R u128 Z3294 128)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z5120 u112 112),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1368 27),Z6950,(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2329,Z3517⟩,⟨⟨Z729,Z6040,Z729,Z729⟩,⟨Z1524,Z7207,Z1524,Z1524⟩,(R u116 Z2677 116),Z3825⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4240 u120 120),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u91 Z980 91),Z6293,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z7544,Z1765,Z1765⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z469,(R Z4770 u8 8),Z469,Z469⟩,⟨Z1201,Z6546,Z1201,Z1201⟩,(R u57 Z2074 57),Z3340⟩,⟨⟨Z671,(R Z5231 u120 120),Z671,Z671⟩,⟨(R u91 Z1392 91),Z7003,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2380,Z3589⟩,⟨⟨Z764,Z6105,Z764,Z764⟩,⟨Z1541,Z7295,Z1541,Z1541⟩,(R u101 Z2738 101),Z3866⟩⟩,⟨⟨⟨Z287,(R Z4444 u112 112),Z287,Z287⟩,⟨(R u116 (R u68 Z1035 68) 116),Z6320,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z1890 101),Z7697,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z506,(R Z4826 u8 8),Z506,Z506⟩,⟨Z1244,Z6606,Z1244,Z1244⟩,(R u108 Z2158 108),Z3408⟩,⟨⟨Z687,(R Z5447 u112 112),Z687,Z687⟩,⟨(R u91 Z1428 91),Z7080,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3644⟩,⟨⟨(R Z803 u8 8),Z6137,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z7347,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2813,(R Z3984 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24665 ok24665)
