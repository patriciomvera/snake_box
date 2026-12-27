import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s17110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107764153155652) (lf 57349) (lf 57349)) (lf 11216124826914795126824) (lf 1843409) (lf 3449251)) (node (node (lf 774698310208405636) (lf 1071933686255829000) (lf 774698310208405636) (lf 774698310208405636)) (lf 12953526425) (lf 69826438291503) (lf 92368305782824)) (node (node (lf 12416393365) (lf 1071971069919608912) (lf 12416393365) (lf 12416393365)) (lf 56630687899719) (lf 16846250171) (lf 1135023663659057236)) (node (node (lf 26940786647049) (lf 1071960077219250224) (lf 26940786647049) (lf 26940786647049)) (lf 5302181903) (lf 3359035) (lf 1026943871886327852))) (node (node (node (lf 2483101701) (lf 1071934784022142990) (lf 2483101701) (lf 2483101701)) (lf 434227) (lf 1876133) (lf 86871083409438)) (node (node (lf 79724190736521) (lf 7231916385199915925512) (lf 79724190736521) (lf 79724190736521)) (lf 1135012671898730668) (lf 2056437) (lf 963877534318641198)) (node (node (lf 87421510402190) (lf 7305703364793423233038) (lf 87421510402190) (lf 87421510402190)) (lf 1477224663142137864) (lf 1148555360443678910) (lf 126456924405862)) (node (lf 11879653513) (lf 1008921229322191048) (lf 3211591) (lf 9298194943326812946490))) (node (node (node (lf 4764852231) (lf 1112496871106445348) (lf 4764852231) (lf 4764852231)) (lf 9002839869819446395028) (lf 15369576617) (lf 13087408248)) (node (node (lf 1234031381231878163) (lf 891790800940744718) (lf 1234031381231878163) (lf 1234031381231878163)) (lf 12819325087) (lf 8389566549) (lf 107214464286772)) (node (node (lf 55528894308389) (lf 1071946881200668708) (lf 55528894308389) (lf 55528894308389)) (lf 14027399305) (lf 3211529) (lf 123159530569812)) (node (lf 11611185293) (lf 14295802005) (lf 3391829) (lf 1144052852273938544))) (node (node (node (lf 9740205152083657170948) (lf 1112503470323793988) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1368215) (lf 16846282987) (lf 878294296917508126)) (node (node (lf 5838659603) (lf 936838891842437156) (lf 5838659603) (lf 5838659603)) (lf 581699) (lf 2023655) (lf 107215269593152)) (node (node (lf 1368103) (lf 882802294323183664) (lf 1368103) (lf 1368103)) (lf 1925339) (lf 3309861) (lf 9297942731852075089960)) (node (lf 855780697969049742) (lf 15101239449) (lf 3408231) (lf 936847137911209992)))) (node (node (node (node (lf 1106053) (lf 108861047365702) (lf 1106053) (lf 1106053)) (lf 97318524493969) (lf 15369789603) (lf 3187075)) (node (node (lf 918828891447050372) (lf 792714907404861448) (lf 918828891447050372) (lf 918828891447050372)) (lf 1414197357364863026) (lf 1144045712696983758) (lf 1144021519011135528)) (node (node (lf 837756402512576650) (lf 882786900355088398) (lf 837756402512576650) (lf 837756402512576650)) (lf 127007083520135) (lf 2072827) (lf 117660831318102)) (node (node (lf 10920724719606218145800) (lf 8781541988576371720240) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14027448519) (lf 3375425) (lf 900815590502498350))) (node (node (node (lf 10000343173) (lf 98418103058480) (lf 10000343173) (lf 10000343173)) (lf 1482931) (lf 13208400242012121219110) (lf 95667175841838)) (node (node (lf 114910844559503) (lf 891816089439748104) (lf 114910844559503) (lf 114910844559503)) (lf 4362592315) (lf 2023651) (lf 107214061568046)) (node (node (lf 253977) (lf 936852086116188174) (lf 253977) (lf 253977)) (lf 114912455614601) (lf 16980385985) (lf 138551552344176)) (node (lf 1342104577880981538) (lf 1008921229187940496) (lf 3490121) (lf 123158725001288))) (node (node (node (lf 13355786375) (lf 1112496871911751728) (lf 13355786375) (lf 13355786375)) (lf 93696104730989123072213014) (lf 126459139653800) (lf 878294296514854936)) (node (node (lf 99516071190675) (lf 96766956503088) (lf 99516071190675) (lf 99516071190675)) (lf 17114325151) (lf 7852433461) (lf 954870335869190202)) (node (node (lf 88255274414894044026257412) (lf 1071953478270435376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 181426532761666) (lf 3211535) (lf 6346436649659320827928)) (node (lf 3288719399) (lf 5839151175) (lf 3277149) (lf 98415687041032))) (node (node (node (lf 110511187435657) (lf 1071965574978715718) (lf 110511187435657) (lf 110511187435657)) (lf 3825639449) (lf 138554170441900) (lf 107212987891742)) (node (node (lf 14429659287) (lf 891809492638416944) (lf 14429659287) (lf 14429659287)) (lf 1859779) (lf 206716307161144) (lf 123158725681224)) (node (node (lf 11745435815) (lf 114361827016784) (lf 11745435815) (lf 11745435815)) (lf 1712333) (lf 3162411) (lf 954855488033030184)) (node (lf 8781505959783715618958) (lf 117661972889752) (lf 3342703) (lf 98415821291534)))) (node (node (node (node (lf 1204359) (lf 114358605504592) (lf 1204359) (lf 1204359)) (lf 106114751766673) (lf 55531981545509) (lf 3416479)) (node (node (lf 1216014783430770703) (lf 936830095480979464) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 106115557187765) (lf 1144045712428351662) (lf 900827139401121836)) (node (node (lf 8043618172539877081226) (lf 792718206342397966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8486466154191170060422) (lf 16980549821) (lf 125359359549540)) (node (node (lf 11879653543) (lf 936857586761334854) (lf 11879653543) (lf 11879653543)) (lf 13893165199) (lf 3547567) (lf 9298194936729743179822))) (node (node (node (lf 11074117765) (lf 135802840580164) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 16040911047) (lf 107215269789760)) (node (node (lf 114910844559497) (lf 7674728314962298044424) (lf 114910844559497) (lf 114910844559497)) (lf 8523341883) (lf 1859763) (lf 878304193998700596)) (node (node (lf 303139) (lf 8781532962685419290638) (lf 303139) (lf 303139)) (lf 14027399365) (lf 16913268928) (lf 1144052856904466556)) (node (lf 103915728511141) (lf 1744981) (lf 3260747) (lf 1144030862041284692))) (node (node (node (lf 13355901063) (lf 108864268189747) (lf 13355901063) (lf 13355901063)) (lf 1515671) (lf 7449960547) (lf 954870333587488792)) (node (node (lf 954846693886673028) (lf 114359142547536) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953575601) (lf 16443547861) (lf 1135009370007896122)) (node (node (lf 125906229469349) (lf 130854501384302) (lf 125906229469349) (lf 125906229469349)) (lf 1925325) (lf 3326223) (lf 8486285987109820284958)) (node (lf 7449468943) (lf 14430036119) (lf 3293535) (lf 98416223911944))) (node (node (node (lf 7379454313395251101828) (lf 639588122027474952) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8120705081) (lf 1957999) (lf 878297596123529256)) (node (node (lf 1253401) (lf 108864268763206) (lf 1253401) (lf 1253401)) (lf 11953868501719538221060) (lf 8523833451) (lf 109964249989192)) (node (node (lf 15503515811) (lf 882808892064038948) (lf 15503515811) (lf 15503515811)) (lf 1679501) (lf 3326251) (lf 9372080988917983051816)) (node (lf 62125695688749) (lf 16846119067) (lf 3359091) (lf 16577151116)))) (node (node (node (node (lf 1597587) (lf 130851279921262) (lf 1597587) (lf 1597587)) (lf 864788446912544912) (lf 1876195) (lf 3408255)) (node (node (lf 6420178585566483398790) (lf 846766899026231304) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 139101174472885) (lf 202317723467824) (lf 878300895061114926)) (node (node (lf 4228112399) (lf 7231862345302922264590) (lf 4228112399) (lf 4228112399)) (lf 40136939708425) (lf 14093884496544902529086) (lf 125357412778084)) (node (node (lf 101716168319113) (lf 8781587035567761784900) (lf 101716168319113) (lf 101716168319113)) (lf 1513271052884099144) (lf 3260741) (lf 9298059835337991585850))) (node (node (node (lf 13221798021) (lf 130851816718387) (lf 13221798021) (lf 13221798021)) (lf 103915996881045) (lf 9076870067985174806694) (lf 15033983120)) (node (node (lf 936845489248256140) (lf 738668413609869326) (lf 936845489248256140) (lf 936845489248256140)) (lf 12953575599) (lf 8121131109) (lf 123158390014004)) (node (node (lf 1017911383462019235) (lf 103365100077092) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 13490495625) (lf 3514795) (lf 123156577779752)) (node (lf 12685025453) (lf 14295916741) (lf 3244369) (lf 1035945570093285462))) (node (node (node (lf 40134926082057) (lf 135803646214224) (lf 40134926082057) (lf 40134926082057)) (lf 1466519) (lf 1007723) (lf 107212585173016)) (node (node (lf 954862087250813060) (lf 108861987061830) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953526449) (lf 1040503) (lf 963877535526600768)) (node (node (lf 8412490009117514285188) (lf 936857584076980294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1925327) (lf 3522841) (lf 7084324435803647606824)) (node (lf 131404458762415) (lf 15101255881) (lf 3375461) (lf 882803942382665736))) (node (node (node (lf 1155211) (lf 103363489366024) (lf 1155211) (lf 1155211)) (lf 12953526453) (lf 69826572574823) (lf 900827139132686376)) (node (node (lf 10268893333) (lf 936856484028481604) (lf 10268893333) (lf 10268893333)) (lf 7822338331541218279556) (lf 16980599003) (lf 1026937276360065108)) (node (node (lf 1384489) (lf 8781532974780047196196) (lf 1384489) (lf 1384489)) (lf 7449747535) (lf 3391797) (lf 1008916279237083180)) (node (lf 35737416605737) (lf 8523538463) (lf 3252619) (lf 135800693030948))))) (node (node (node (node (node (lf 286727) (lf 135802840514628) (lf 286727) (lf 286727)) (lf 97318524526761) (lf 6913040483) (lf 3473785)) (node (node (lf 918813498284261508) (lf 666610819303325704) (lf 918813498284261508) (lf 918813498284261508)) (lf 12416524441) (lf 110620845065368920025317422) (lf 107213658914856)) (node (node (lf 12416393353) (lf 738671712278970382) (lf 12416393353) (lf 12416393353)) (lf 98531217821735768226848834) (lf 9372081034554964132026) (lf 1135023667417153620)) (node (node (lf 31338833158153) (lf 7305793455477668479024) (lf 31338833158153) (lf 31338833158153)) (lf 909391) (lf 3391803) (lf 9372080991117006307372))) (node (node (node (lf 4630585349) (lf 12013748372) (lf 4630585349) (lf 4630585349)) (lf 483379) (lf 15369543845) (lf 86871082819614)) (node (node (lf 97316511015053) (lf 7305703361494888349704) (lf 97316511015053) (lf 97316511015053)) (lf 1135011022429913260) (lf 2007267) (lf 123156979802158)) (node (node (lf 104464276209814) (lf 7674638246268285353998) (lf 104464276209814) (lf 104464276209814)) (lf 13490512069) (lf 17114833121) (lf 1135033563021803622)) (node (lf 12416524425) (lf 941365585509941392) (lf 3227975) (lf 1135009369001164858))) (node (node (node (lf 9597689991) (lf 936847139790258212) (lf 9597689991) (lf 9597689991)) (lf 9002857884217955877012) (lf 15436906696) (lf 138551552508028)) (node (node (lf 10134659219) (lf 936826797214531598) (lf 10134659219) (lf 10134659219)) (lf 17114325179) (lf 8389566517) (lf 1135014320561684532)) (node (node (lf 55528894341157) (lf 103365905383472) (lf 55528894341157) (lf 55528894341157)) (lf 1646729) (lf 3227913) (lf 138553498665084)) (node (lf 12684992653) (lf 16443416725) (lf 3408215) (lf 1144052852273938552))) (node (node (node (lf 84122371432583) (lf 1112519962998456388) (lf 84122371432583) (lf 84122371432583)) (lf 2023591) (lf 16980418733) (lf 900827138461597726)) (node (node (lf 5838725143) (lf 1071946880663797796) (lf 5838725143) (lf 5838725143)) (lf 1614019) (lf 2023639) (lf 1135014321366990912)) (node (node (lf 6912548903) (lf 1071953478673088560) (lf 6912548903) (lf 6912548903)) (lf 1925259) (lf 3408169) (lf 7822257249148155150376)) (node (lf 1071961176731410598) (lf 14295834777) (lf 3424615) (lf 1112503466297262088)))) (node (node (node (node (lf 1204357) (lf 135802974732358) (lf 1204357) (lf 1204357)) (lf 106114751783057) (lf 15504007331) (lf 3219847)) (node (node (lf 1171471) (lf 103364026236936) (lf 1171471) (lf 1171471)) (lf 138001394393243) (lf 1144045712696983726) (lf 783720902490964012)) (node (node (lf 981871590588432522) (lf 891794099609845774) (lf 981871590588432522) (lf 981871590588432522)) (lf 8486466157489772093634) (lf 16980598973) (lf 117660831383638)) (node (node (lf 97318121824421) (lf 891820490975920196) (lf 97318121824421) (lf 97318121824421)) (lf 16040730831) (lf 3440961) (lf 9371846805035894243374))) (node (node (node (lf 11074084997) (lf 135801498402864) (lf 11074084997) (lf 11074084997)) (lf 1532083) (lf 13208400242012120989734) (lf 107214061830190)) (node (node (lf 97316510998665) (lf 936852085713534984) (lf 97316510998665) (lf 97316510998665)) (lf 4362592303) (lf 2056419) (lf 107214061633582)) (node (node (lf 532511) (lf 1071960074937548814) (lf 532511) (lf 532511)) (lf 1646791) (lf 17047716064) (lf 139651063988336)) (node (lf 1342130966160048162) (lf 5839167571) (lf 3539273) (lf 1035944470581657684))) (node (node (node (lf 10134610055) (lf 1071953475719815216) (lf 10134610055) (lf 10134610055)) (lf 1515699) (lf 15436677288) (lf 878304192119652376)) (node (node (lf 99516071190661) (lf 12617678988) (lf 99516071190661) (lf 99516071190661)) (lf 1581121) (lf 16980549861) (lf 1026927929907249210)) (node (node (lf 125906229436579) (lf 107764757200964) (lf 125906229436579) (lf 125906229436579)) (lf 1695949) (lf 3244303) (lf 6641584554839210524696)) (node (lf 3288719375) (lf 5839052823) (lf 3162463) (lf 76974941724680))) (node (node (node (lf 110512261177481) (lf 1112519963132674118) (lf 110512261177481) (lf 110512261177481)) (lf 8120639541) (lf 128658162942124) (lf 774711504212951080)) (node (node (lf 10671546515) (lf 936845488912203824) (lf 10671546515) (lf 10671546515)) (lf 1613893) (lf 2056315) (lf 1026930679290298440)) (node (node (lf 11342766215) (lf 130854501433454) (lf 11342766215) (lf 11342766215)) (lf 14027432077) (lf 3195179) (lf 9298113868637915480104)) (node (lf 1071961176664227982) (lf 123159665246360) (lf 3457393) (lf 135799216635918)))) (node (node (node (node (lf 1335431) (lf 135803645821008) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 64328208785445) (lf 3441021)) (node (node (lf 9961593105864873598982) (lf 1071938084302340104) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106115557187757) (lf 62129856716849) (lf 954870334929666092)) (node (node (lf 1302559) (lf 103364428939278) (lf 1302559) (lf 1302559)) (lf 8486466157489704943750) (lf 2072765) (lf 15033983096)) (node (node (lf 11342766217) (lf 1071965575582695494) (lf 11342766217) (lf 11342766217)) (lf 16040714383) (lf 3178821) (lf 1135002771931463726))) (node (node (node (lf 13221601413) (lf 108863664848966) (lf 13221601413) (lf 13221601413)) (lf 11363716797751741530148) (lf 16040911015) (lf 109964250185800)) (node (node (lf 792713258540826760) (lf 8781532959386884407304) (lf 792713258540826760) (lf 792713258540826760)) (lf 8523341871) (lf 9224480056518695862450) (lf 878307492533633076)) (node (node (lf 11208532131) (lf 8781587005880947834894) (lf 11208532131) (lf 11208532131)) (lf 14027399365) (lf 3162371) (lf 783713206245113886)) (node (lf 97318390243469) (lf 5704933445) (lf 3342667) (lf 1135023662652391508))) (node (node (node (lf 13356032135) (lf 108864269082694) (lf 13356032135) (lf 13356032135)) (lf 2023609) (lf 8255299691) (lf 963877532842246168)) (node (node (lf 954862087250813074) (lf 130851816964206) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115557171377) (lf 16443547829) (lf 1135014320964337722)) (node (node (lf 125906229502117) (lf 891820488291565636) (lf 125906229502117) (lf 125906229502117)) (lf 1679499) (lf 3391763) (lf 783713204097630238)) (node (lf 97318524477583) (lf 118211661586583) (lf 3318163) (lf 738665109102297096))) (node (node (node (lf 7379454317793297612932) (lf 81373256810504) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3825541145) (lf 62129856929895) (lf 878300894658461736)) (node (node (lf 3825410057) (lf 114361826902096) (lf 3825410057) (lf 3825410057)) (lf 11953940559313576148996) (lf 8523833403) (lf 1135017070347386952)) (node (node (lf 11745419399) (lf 891816091318796324) (lf 11745419399) (lf 11745419399)) (lf 1695823) (lf 3178801) (lf 1008905284120641580)) (node (lf 35737416622121) (lf 137453652033690) (lf 3391859) (lf 90169349136420)))) (node (node (node (node (lf 1597603) (lf 98416223961102) (lf 1597603) (lf 1597603)) (lf 864788446912512144) (lf 15369789605) (lf 3441023)) (node (node (lf 7600770206283894702214) (lf 7231862342004387381256) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 139100905971885) (lf 811091) (lf 878304193596047406)) (node (node (lf 87421577519247) (lf 8781388847497343172622) (lf 87421577519247) (lf 87421577519247)) (lf 44535120453641) (lf 17114816751) (lf 1135032463510175844)) (node (node (lf 12416524453) (lf 8781587036667273412678) (lf 12416524453) (lf 12416524453)) (lf 184725470322766) (lf 3293509) (lf 954865383100809274))) (node (node (node (lf 1105927) (lf 135801498452016) (lf 1105927) (lf 1105927)) (lf 6936804533563976614036) (lf 15504023753) (lf 125357412974692)) (node (node (lf 936845489248256136) (lf 792711609138413582) (lf 936845489248256136) (lf 936845489248256136)) (lf 12953575583) (lf 8121131093) (lf 1026927929504596020)) (node (node (lf 1351717) (lf 882795696850763812) (lf 1351717) (lf 1351717)) (lf 13490495625) (lf 3547567) (lf 123156980432942)) (node (lf 11879686285) (lf 14295916693) (lf 3260753) (lf 1135033558257041510))) (node (node (node (lf 9740205143286557491204) (lf 891820490371940420) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1564839) (lf 1958123) (lf 107212585238552)) (node (node (lf 1237015) (lf 114359545200720) (lf 1237015) (lf 1237015)) (lf 869299194305118384) (lf 974951) (lf 1026927930309902400)) (node (node (lf 8412526037914533249156) (lf 1071965572898340934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695883) (lf 3178789) (lf 7822194198753371848744)) (node (lf 131403519221903) (lf 15101255833) (lf 3391845) (lf 1112496869227397128))) (node (node (node (lf 1171595) (lf 882782501905924104) (lf 1171595) (lf 1171595)) (lf 12416622761) (lf 62129856897071) (lf 954870334661230632)) (node (node (lf 10268893321) (lf 1071964472849842244) (lf 10268893321) (lf 10268893321)) (lf 8412634141899923931268) (lf 16980598971) (lf 1035944475614822484)) (node (node (lf 22542605918217) (lf 882808892869345328) (lf 22542605918217) (lf 22542605918217)) (lf 5436465167) (lf 3359031) (lf 8486457131592242069548)) (node (lf 62125695672361) (lf 192422991282254) (lf 3375481) (lf 98418102992944))))) (node (node (node (node (node (lf 548871) (lf 108861046964275) (lf 548871) (lf 548871)) (lf 97318524526737) (lf 7181475939) (lf 3506553)) (node (node (lf 7527046280383705464964) (lf 7231763262812585050120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 864792845361676440) (lf 110621361574202983892762670) (lf 107213658980392)) (node (node (lf 828746454143238280) (lf 792714907807514638) (lf 828746454143238280) (lf 828746454143238280)) (lf 98530627489893313900199942) (lf 2072701) (lf 1144030866671910996)) (node (node (lf 89462576903014139050622984) (lf 7674728336952530599984) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 647183) (lf 3522875) (lf 9297996778346138517550))) (node (node (node (lf 4630814725) (lf 98417297752100) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 15369543845) (lf 107213659177000)) (node (node (lf 114908697059469) (lf 8781442887394336833544) (lf 114908697059469) (lf 114908697059469)) (lf 1135012671898681516) (lf 2007251) (lf 1035935128356700206)) (node (node (lf 104464276209806) (lf 882808890587643918) (lf 104464276209806) (lf 104464276209806)) (lf 13490512069) (lf 17114833089) (lf 1144040762276560998)) (node (lf 6789194545579406164104) (lf 1008921229322190992) (lf 3260743) (lf 1135009369001230394))) (node (node (node (lf 10134560903) (lf 103365904588848) (lf 10134560903) (lf 10134560903)) (lf 516153) (lf 15436906664) (lf 139651064135806)) (node (node (lf 10403094675) (lf 1071934786035892238) (lf 10403094675) (lf 10403094675)) (lf 12819226783) (lf 7852564565) (lf 878307492936286266)) (node (node (lf 88253503491431971867082756) (lf 882802293920530480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876623) (lf 3326217) (lf 1135033559599251558)) (node (lf 846773498580074636) (lf 1098995421161226388) (lf 3178845) (lf 114361222750288))) (node (node (node (lf 92919001325703) (lf 936857586157355078) (lf 92919001325703) (lf 92919001325703)) (lf 9076653869361316282518) (lf 15369609389) (lf 954870333990141982)) (node (node (lf 10671562903) (lf 103365905317936) (lf 10671562903) (lf 10671562903)) (lf 1630403) (lf 206716307161204) (lf 954873085252239432)) (node (node (lf 6912598055) (lf 107764757250116) (lf 6912598055) (lf 6912598055)) (lf 8634058124478226382986) (lf 3424553) (lf 9297996775047603634216)) (node (lf 1071953480082833550) (lf 15101141145) (lf 3285391) (lf 1071931485487259656)))) (node (node (node (node (lf 1335429) (lf 114358605185075) (lf 1335429) (lf 1335429)) (lf 106114751766697) (lf 8634112179769926238370) (lf 3375485)) (node (node (lf 1216014782356905990) (lf 882786899952435208) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 855787295844221082) (lf 1076488969238724782) (lf 878297596391964716)) (node (node (lf 981886983952621706) (lf 936830095883632654) (lf 981886983952621706) (lf 981886983952621706)) (lf 7896134315035445444742) (lf 16980598973) (lf 1135024766928781398)) (node (node (lf 92919941079177) (lf 936856487249707076) (lf 92919941079177) (lf 92919941079177)) (lf 14027448463) (lf 3473729) (lf 954858786567913518))) (node (node (node (lf 13221568645) (lf 12617932948) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 16040911075) (lf 107214464483380)) (node (node (lf 114908697043081) (lf 1071960074534895624) (lf 114908697043081) (lf 114908697043081)) (lf 8523358271) (lf 2056403) (lf 1135014320159031342)) (node (node (lf 532505) (lf 7305793436785970806798) (lf 532505) (lf 532505)) (lf 13490512009) (lf 17047716032) (lf 138551552344184)) (node (lf 1417261) (lf 14698602707) (lf 3162443) (lf 116556286525524))) (node (node (node (lf 11208351879) (lf 107764757454916) (lf 11208351879) (lf 11208351879)) (lf 1564857) (lf 15302459560) (lf 878307490654584856)) (node (node (lf 117110136316053) (lf 107762072780868) (lf 117110136316053) (lf 117110136316053)) (lf 1441187619047669808) (lf 16980549845) (lf 1035935129162006586)) (node (node (lf 99517413531813) (lf 108864268828742) (lf 99517413531813) (lf 99517413531813)) (lf 1679555) (lf 3260687) (lf 6420241643651337650206)) (node (lf 7449485359) (lf 12618104419007622332438) (lf 3211615) (lf 135799082385416))) (node (node (node (lf 6198790635083801870468) (lf 1071971067906097203) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4362543145) (lf 138554170245292) (lf 878296496611885096)) (node (node (lf 14429708439) (lf 1071953477733564464) (lf 14429708439) (lf 14429708439)) (lf 55531042054213) (lf 8523849851) (lf 1035937878545055816)) (node (node (lf 15503532199) (lf 891820488694218820) (lf 15503532199) (lf 15503532199)) (lf 1679557) (lf 3244331) (lf 9371900844932887904296)) (node (lf 1450033) (lf 123159531028632) (lf 3482023) (lf 12013699212)))) (node (node (node (node (lf 1597575) (lf 130851279847475) (lf 1597575) (lf 1597575)) (lf 864788446912544936) (lf 1603345245797105732) (lf 3359103)) (node (node (lf 87420906365063) (lf 103364428890120) (lf 87420906365063) (lf 87420906365063)) (lf 139100906021037) (lf 202317723713584) (lf 1026927928967725100)) (node (node (lf 253967) (lf 6493992582353198022670) (lf 253967) (lf 253967)) (lf 1646665) (lf 16980549821) (lf 138553499082876)) (node (node (lf 101716705222821) (lf 1071971073140834384) (lf 101716705222821) (lf 101716705222821)) (lf 1712209) (lf 3195205) (lf 9372080992216517935150))) (node (node (node (lf 11074183301) (lf 114361222987856) (lf 11074183301) (lf 11074183301)) (lf 1387172460663054386) (lf 15503777959) (lf 116561319952468)) (node (node (lf 936828446616682632) (lf 8781541966586139164680) (lf 936828446616682632) (lf 936828446616682632)) (lf 8523341855) (lf 2007157) (lf 900827139937992756)) (node (node (lf 15235063971) (lf 114359545266256) (lf 15235063971) (lf 15235063971)) (lf 114912455598217) (lf 3195139) (lf 900806796556959774)) (node (lf 11879686309) (lf 7852433477) (lf 3178833) (lf 1144030862041350228))) (node (node (node (lf 7305658333200028598407) (lf 108864268591174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564851) (lf 909419) (lf 1026927927625547800)) (node (node (lf 7822230218758660702340) (lf 12617728140) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953559225) (lf 16443416757) (lf 900827140743299136)) (node (node (lf 125906229436549) (lf 936856484565352516) (lf 125906229436549) (lf 125906229436549)) (lf 1695939) (lf 3490067) (lf 9371729702649489375262)) (node (lf 131403519221927) (lf 1108003719927611542) (lf 3342687) (lf 738665113665699848))) (node (node (node (lf 7379454317793767399558) (lf 738667313829806088) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8120639529) (lf 69826572574827) (lf 878304193193394216)) (node (node (lf 1261038683667218440) (lf 130854501318766) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 11953940565910645915652) (lf 17114833147) (lf 1144024269602144328)) (node (node (lf 15503581351) (lf 936852087592583204) (lf 15503581351) (lf 15503581351)) (lf 5436465223) (lf 3309873) (lf 7822257251347178405932)) (node (lf 62125695688745) (lf 1024085) (lf 3473779) (lf 98417297686564)))) (node (node (node (node (lf 7158066364012550996100) (lf 98416626614286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 864788446778294416) (lf 2007269) (lf 3539327)) (node (node (lf 7600842263877932630150) (lf 8781388844198808289288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 9298023808194401697964) (lf 111830139851395718072385586) (lf 878307492130979886)) (node (node (lf 105014032031887) (lf 846773496498749454) (lf 105014032031887) (lf 105014032031887)) (lf 44535120437257) (lf 17114816703) (lf 1144039662764933220)) (node (lf 11342749833) (lf 184725470322760) (lf 3342661) (lf 954865383637680186))) (node (node (node (lf 1006706695) (lf 12617932954) (lf 1006706695) (lf 1006706695)) (lf 9002857885867424759972) (lf 15504023721) (lf 126456924602470)) (node (node (lf 936845489248239752) (lf 103363623616526) (lf 936845489248239752) (lf 936845489248239752)) (lf 17114341567) (lf 8121131061) (lf 1035935128759353396)) (node (node (lf 55528088969251) (lf 891802896105521188) (lf 55528088969251) (lf 55528088969251)) (lf 1712329) (lf 3383707) (lf 95667176210478)) (node (lf 103915460010125) (lf 117112149942421) (lf 3293521) (lf 9372081023002843512934))) (node (node (node (lf 9740205152082650513412) (lf 1112497972765573188) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1564823) (lf 1925347) (lf 1135014318682636312)) (node (node (lf 2080579607) (lf 882795696313892900) (lf 2080579607) (lf 2080579607)) (lf 1597507) (lf 974935) (lf 1035935129564659776)) (node (node (lf 8412526040113556504708) (lf 1071971070456479824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794243) (lf 3195173) (lf 1008900885805629480)) (node (lf 131403384938639) (lf 14430052505) (lf 3457381) (lf 891811141637423112))) (node (node (node (lf 1269899) (lf 891789701160681480) (lf 1269899) (lf 1269899)) (lf 12416622745) (lf 69826572574767) (lf 963877533915988008)) (node (node (lf 101715094446217) (lf 936857583540109382) (lf 101715094446217) (lf 101715094446217)) (lf 8412670172895966150788) (lf 17114816731) (lf 116561319690324)) (node (node (lf 26940786663433) (lf 891816092124102704) (lf 26940786663433) (lf 26940786663433)) (lf 647239) (lf 3408183) (lf 954857687056285740)) (node (lf 62126769446957) (lf 192420306862110) (lf 3408249) (lf 12617932940))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 108863664783430) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783081) (lf 15504023779) (lf 3539321)) (node (node (lf 918828891648401546) (lf 738671711876317192) (lf 918828891648401546) (lf 918828891648401546)) (lf 1531963) (lf 140203773452463) (lf 1135014319756378152)) (node (node (lf 102815008776339) (lf 103364026286094) (lf 102815008776339) (lf 102815008776339)) (lf 98531217785703672605851654) (lf 208915598884980) (lf 1035945575126450262)) (node (node (lf 10920724719606218145828) (lf 8781532981377116962864) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7449731087) (lf 3350935) (lf 8486403089496225153070))) (node (node (node (lf 9463472261) (lf 135800693096484) (lf 9463472261) (lf 9463472261)) (lf 417811) (lf 1892455) (lf 107213927612460)) (node (node (lf 97316511015049) (lf 882808890184990728) (lf 97316511015049) (lf 97316511015049)) (lf 1564735) (lf 2056439) (lf 95666840666158)) (node (node (lf 104464276177038) (lf 891816089842401294) (lf 104464276177038) (lf 104464276177038)) (lf 110514274869385) (lf 17114603713) (lf 13087211632)) (node (lf 3959808045) (lf 1008921229322158224) (lf 3457353) (lf 9372080998813587701818))) (node (node (node (lf 11208302727) (lf 103366106939440) (lf 11208302727) (lf 11208302727)) (lf 516119) (lf 126459139653800) (lf 878288798956634136)) (node (node (lf 7748434236364146507923) (lf 90169886736420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 7852564533) (lf 900827140340645946)) (node (node (lf 88255274378863047984037892) (lf 936845489449074736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 876611) (lf 3162383) (lf 138548129792120)) (node (lf 1433647) (lf 1761367) (lf 3195229) (lf 76974941167624))) (node (node (node (lf 92919001391241) (lf 1112503470458011718) (lf 92919001391241) (lf 92919001391241)) (lf 4362543157) (lf 138554170441932) (lf 963877533244899358)) (node (node (lf 10268893319) (lf 882802293383659568) (lf 10268893319) (lf 10268893319)) (lf 1728707) (lf 1693419988264583224) (lf 963880284506996808)) (node (node (lf 11342766243) (lf 108864268877894) (lf 11342766243) (lf 11342766243)) (lf 14027432133) (lf 3457321) (lf 8486457129393218813992)) (node (lf 1071961176731410574) (lf 123159665344712) (lf 3309935) (lf 1071955126732570632)))) (node (node (node (node (lf 1597573) (lf 114361222922320) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 1876069) (lf 3391869)) (node (node (lf 1216014783430647814) (lf 891794099207192584) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1126004373065261234) (lf 1144045712696787118) (lf 878307491996762156)) (node (node (lf 981886983751221386) (lf 1071938084704993294) (lf 981886983751221386) (lf 981886983751221386)) (lf 8486430125394151096454) (lf 2072821) (lf 1144031966183538774)) (node (node (lf 11342766245) (lf 1071964476071067716) (lf 11342766245) (lf 11342766245)) (lf 16040714439) (lf 3522881) (lf 123156980170798))) (node (node (node (lf 10000375941) (lf 107764153221188) (lf 10000375941) (lf 10000375941)) (lf 1466515) (lf 15504007367) (lf 107214867136570)) (node (node (lf 114910844559501) (lf 7305793433487435923464) (lf 114910844559501) (lf 114910844559501)) (lf 4228341807) (lf 2056371) (lf 1144021519413788718)) (node (node (lf 1335331) (lf 7674728318260832927758) (lf 1335331) (lf 1335331)) (lf 13490512009) (lf 17047486656) (lf 1144052853146370172)) (node (lf 3288703013) (lf 8043744303020015894674) (lf 3195211) (lf 1135023662652325972))) (node (node (node (lf 13355835527) (lf 135802840907844) (lf 13355835527) (lf 13355835527)) (lf 1515687) (lf 1925227) (lf 900827138058944536)) (node (node (lf 810731505810817156) (lf 108861584408646) (lf 810731505810817156) (lf 810731505810817156)) (lf 12953575613) (lf 16980549813) (lf 107214866939962)) (node (node (lf 125905692598437) (lf 114361826967632) (lf 125905692598437) (lf 125905692598437)) (lf 1794253) (lf 3293455) (lf 7379481342685233922078)) (node (lf 61026184060943) (lf 14430134471) (lf 3277151) (lf 806222407751811080))) (node (node (node (lf 7379382255801213173892) (lf 1112519963803762768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362543129) (lf 138553767592108) (lf 783718703467708456)) (node (node (lf 7895918115861830975622) (lf 107764757135428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11953940565910847266882) (lf 8389615675) (lf 109964249923656)) (node (node (lf 11745419427) (lf 8781442902787499622436) (lf 11745419427) (lf 11745419427)) (lf 13758931085) (lf 3309867) (lf 9298194933431208296488)) (node (lf 26941189365801) (lf 14698569883) (lf 3539313) (lf 12013748364)))) (node (node (node (node (lf 1335443) (lf 130853897338990) (lf 1335443) (lf 1335443)) (lf 797232803100295312) (lf 1603345245797105700) (lf 3383707)) (node (node (lf 96217938927759) (lf 882790198487318536) (lf 96217938927759) (lf 96217938927759)) (lf 106115557138605) (lf 1657386792661942320) (lf 94567329038380)) (node (node (lf 2080563215) (lf 846766899428884494) (lf 2080563215) (lf 2080563215)) (lf 44535120453701) (lf 2089087) (lf 125357412712548)) (node (node (lf 11879653541) (lf 8781541999571487998020) (lf 11879653541) (lf 11879653541)) (lf 184723389923400) (lf 3227973) (lf 1008916279773954100))) (node (node (node (lf 13221666949) (lf 135803645886544) (lf 13221666949) (lf 13221666949)) (lf 103916265447573) (lf 131407143526599) (lf 15033565323)) (node (node (lf 7674638247921714299016) (lf 81373391061006) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953575611) (lf 8389599349) (lf 954870335466537012)) (node (node (lf 15235080355) (lf 792723704303190052) (lf 15235080355) (lf 15235080355)) (lf 1646789) (lf 3318163) (lf 900812294115098664)) (node (lf 103915728511117) (lf 1531287650685304900) (lf 3211601) (lf 9372081013107238862932))) (node (node (node (lf 1122313) (lf 114361827221584) (lf 1122313) (lf 1122313)) (lf 1466535) (lf 876643) (lf 1035935126880305176)) (node (node (lf 954862087049461892) (lf 107762475434052) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953559217) (lf 991351) (lf 954870336271843392)) (node (node (lf 8412526040113757855906) (lf 1071964473386713156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1794255) (lf 3490073) (lf 7379508364282998194206)) (node (lf 105015240155279) (lf 15101255893) (lf 3514795) (lf 103366106611720))) (node (node (node (lf 7379454317793767399556) (lf 792710509358350344) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8120639513) (lf 62129856929839) (lf 878307491728326696)) (node (node (lf 84122774184073) (lf 891820487754694724) (lf 84122774184073) (lf 84122774184073)) (lf 8412670172896167502018) (lf 16980599019) (lf 123159530987604)) (node (node (lf 15503515783) (lf 7305793448880598712356) (lf 15503515783) (lf 15503515783)) (lf 663631) (lf 3375413) (lf 9297996777246626889772)) (node (lf 62126769446959) (lf 23354900564) (lf 3506547) (lf 90169349693476)))) (node (node (node (node (lf 1089541) (lf 882803942785318926) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 1876165) (lf 107212585435160)) (node (node (lf 7600842271574514024582) (lf 846773496096096264) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1135012671898730676) (lf 2023669) (lf 900827139535339566)) (node (node (lf 855771350710796430) (lf 7231916388498450808846) (lf 855771350710796430) (lf 855771350710796430)) (lf 1477220814650114056) (lf 17114718399) (lf 126456924340326)) (node (lf 12416589993) (lf 123709085524113) (lf 3162439) (lf 9298113878533520130106))) (node (node (node (lf 4764803079) (lf 103366106841124) (lf 4764803079) (lf 4764803079)) (lf 9002857885867424759956) (lf 15503794345) (lf 13087408240)) (node (node (lf 1204243) (lf 882783601685987342) (lf 1204243) (lf 1204243)) (lf 12819325103) (lf 8389566565) (lf 107214464221236)) (node (node (lf 55528357437477) (lf 936838892379308068) (lf 55528357437477) (lf 55528357437477)) (lf 14027399305) (lf 3178761) (lf 109960827371592)) (node (lf 12684992677) (lf 16443416773) (lf 3342673) (lf 138546787582064))) (node (node (node (lf 9740205152083657170950) (lf 936856486645727300) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 2023615) (lf 2056427) (lf 1144021517937393688)) (node (node (lf 5838675991) (lf 891802895568650276) (lf 5838675991) (lf 5838675991)) (lf 565315) (lf 2089207) (lf 107215269527616)) (node (node (lf 8412526040113757855876) (lf 103365905432624) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1925315) (lf 3227941) (lf 7822203205952626606120)) (node (lf 131404458745999) (lf 15101239497) (lf 3359079) (lf 1112497968739041288))) (node (node (node (lf 95117487743109) (lf 936825697434468360) (lf 95117487743109) (lf 95117487743109)) (lf 12953526441) (lf 69826438324327) (lf 1035935127954047016)) (node (node (lf 10268876937) (lf 1071965572361470022) (lf 10268876937) (lf 10268876937)) (lf 1630279) (lf 17114816699) (lf 116561319755860)) (node (node (lf 31339370061861) (lf 936852088397889584) (lf 31339370061861) (lf 31339370061861)) (lf 7449731143) (lf 3522871) (lf 9371900847131911159852)) (node (lf 62126769446953) (lf 192422991216670) (lf 3424633) (lf 16577429644))))))
set_option maxRecDepth 524288 in
private def p17110 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15f2308c3870c2128f61a58a3b86b211aa51cc037146f107c51ac3c105f928ce01c836d084a0cdc17d49b9870e26e2518c40f08d528be514845f08ba28b61dc83bf096528ae210846a867300b41e0833894530db420f846a944f00c40d98080944b151c0464a238862110a510c1310355287e11883b100c10c2e218830a86730ce417c4a1d8092007250bca1705e5286e0988a198356280e2b885b293ef0b7c2d949b9807a26e24fac5cb0bc118760e881aa8b0b161430e49f3806e0bf24f8c0c50215182e305897e93870e3c28849a1807a0232308c03d03a2023a307c391009e027a305c1cb012118260ce80728bf313fc161828e8bef073c4d645f586560c3a2f9c431061d17b61c8804f013517760e589ac8baf072c047456f808615ba2b9c4e3134101de1ba807683bf0e4c0ef4233880208ca230c4610ae5137601489f4879b13741e6451989b627ca273c079138510a626d84288857136c21542f185be0bc217ac2df05e90bbe16f82ee85e70b7c17944d789ae139a26cc4d90a310c0e1708302860f0b84183430585c20c122c8c22b1405161e1c789f68b0b16442c245598b2215622b8c5870ae115462c385508aab182c2aa40078c16001a2aec60b0ab903062eb80c08b53175c2d445db8bda17722d3c5ed0b4d172e30885f28a6b184429a45b18c22183a2d7c6110bb5160e30885828b4717e42d145538c12154a299c6090a6516b630485ca893b17dc24e457d8bea12721a4c5b1069115562d783488aa716b41a442498afa0922060c555018114d62a980c0800f14d400345338a66001a4d6c3811359269e01682fa86df01e41b749a3856627c2086c07d0219042603e8108821f01f4087411180fa0442189c2e506250c2e172830a813301ec04c409f80f6027a290c4df0a41042e03e810a875f0b9c1d7408780f2021a044c0790111020603c808085f30b8c17c40c7845e031a11fc229047d131e27089a28873138421c4267898e099a188c2e506210c36172830c881b0ba420642f785c60bda17ec2e305f90bee17182fa827308b409c409b80f6026a042c0790109020e03c808287ab138c1ea409d872602723dcc4d70f71179617189a68b9f17942e74a178b2a150250ac38f06c9179e0e982648ba7174c2f34047808a011a509c427088d011e02382648a8b161c2a2407786360e6203ac075001201da0eec33d07d5057e0cd826482af057c0068156813b01ec02681dd0139284613c8281019d283e08d826493370df44cd4a0d868601ba347c1a304c915fe12485910afd1a3613f82da880f1134225840708711726171803905f516662e485e50b3101b6021802900d9077e28f81df091d1806336868f03e61a322f1c6010bc517ce2f9849c80c300bc06280d68027004c0ac405f80c2000402f4a0b84ba0b6a504c16903c50a3e115828e940f010c01380a100e1266e1bb83831335281600c8364940713ec1474a0185d212ca4ffc28105b515ce28d848e8ad315a430485728b8f182c2e349fd8aea16f2288c431091906660cc80728a17142c28884b2864f0124193830e93f70d341a989f9845e08b400e49f788620c9418745758ba615d24fac1a301fa01ca4f9c16308510dbe1b7808893e313b426c847d0a3127be27685068b6716cc1a449118b2a16da2a1c5f90a8518860f081750911185e310861706a601e41ad807b07420e9419f80b28513088c14446218802185e488807d00f6048431046158c2e1852310c07900f61882488c07d00f604544884621817218824f6c5490b2b182c2ca49eb85c20e040208307011a168c2fc854a93d303fc03745818c2e1602274c4d709d1279e16281e093cb0a6c06749e3883212ca1e6c0e307560f32092c125046908ce19e83a08443088425e84d704d608ca4f0c2c70919277e07f80d4846b088411a45c18c2217024ebc9d701e92776114829904f2133c11f45f184ea135c2f849db8b1e06222b3c5ed0acd27662c585ff8c0217fa4ebc5390c09090e1148242851b01f4115828c8be30624273858f8ace17b4301423389ce08cc092c5790bf90486090825d024914ee29d858e851b0adc146453d8a7a17c424e45798c2215e22b2c6010ac9177e30b85de8bd717b42f549d5895e09924e9c4d30481155e18b87dc8a7314e42ab49d18456137c27f84b2847b08a411e4241845209024e7c0ff00e5079e43f887b062e21f20f2c1e504b6079a4e6c22b051e129c132423b845208ea2c4c22b051915ee124857b0b11272e03c802f0105272616c82d104c9271e03c81c106e200c404245978bf2165a4d3c033134d0c3e172830e938b01e4019836f0109270e0d98084938301ec04e456f80f6026c04e807100de03b416282831351157e03c855e8a6f14dc2b7459b88b60d922b0c59b0ba615824dfc38b071a07aa4dec2c504c926ee22d846a8ad7182c2b549b9839e023a2adc5470ab526ae4d5856a936f0e341d149b5804a060418c89b3807e01724d8c455039a06aa4d7c1a100e1167e304859e8af7185c2bd49ad8082023a1a2c08f068a06aa2a3c6090a8d26ae30585488abf0dac04243a98bf2157a1d3c3a706960ea24d4c4e102da09924d3c36f05f5269626f8487134705d421c49a187aa03a41f6499f8806105a133c2670442050c119499d833e064413247b989b613743dc4429880610a2272c4d709c9) (q (ReplayFast.packedGroup 6 0xff22eac5510ba92c261418264960f115455a4b05826226c2581c04f003906f601881bd01112c0614181a480ef00fc18d807695ff0e4402785ed061a2bf608983c707f92bee13081a480ef2bec03b423b84fa08ea544c0ff00e917a60ed8a88802700240094571890615c42f4408d8baa15440464afb8a8a01722afc0270abd17ce02785f295f30ddc1cd4af786ee0e6257ac11511e5281603e83f105162812579c369074517261b385c888a7114c2be4af188420dc40e089ba95df0dc40e1808689cf0dac05784e695db008c18e82f095d700fc183459985e216641fb43a788020e9a574c42108d12b9e20083ec85a70b4c10a4ae58a2611a256bc36b15ad297e0298a5e94df01445374ae380ce0a0c0824ae1807a0dec02dc92900b52b7e2b983e695bb00fc18c805a95b7061c2c7c58f09ad2b66027839106190c2e1c7830a940b28140874ad7804e020a56ac31d072d2b4e1bc8493073115fe154857e95a30dec1cb4acf8976135a479c03d11e60172566c431091a0784565c04f0be92b261bd808e958f0dec048409380820e040494a99897a2a62562c5810c192b0e1ba839895830d841ab8abf89c2137c2444abd80422aee01e805c957301441874ab7806a033a55ac3770aa92ac616281e2955f01bc0388169150526f601389bc952300fc1824a8d92220bc2544c393138126f61b88a8c88df12e4272446988d20d44237416f803a27e40b7826489f312bc2538175137913de27b84f906c90ace15984d894b30c5c1cb4a3789e60a22512c04f07222702501c4ed09b11306260826f0469269e1b389a693eb116c236499586d20e824c6c12f00ed06ce0d98088875f0ebc52d44e78062139a4bfc9f50a3125d654889f08ac7061c2b1841692d3103c21381790889158e2d78562929f135c4ec82cc925315141cb48f3944a14fa455c46f08d613dc52c4859944a16d230ec37b0c3a0e5a2dfc5510b7d215e2a985b48c3b16d42a389a08a8b15142df4535800e092629a8248833304c40a3412f8b4616e207eca031156263402482e511e6009c03c885710b204bc18a861d06960d3c186830f129e25a44f880c501da0074087840b02e20b0409c826501fa066230ec12f062a280c455898d009223cc0138083011202ac05081ad12fe24a40e58a6112ea17cc4ca8387146e18723a7c385132104be50188ab131a012442b8859129e04bc1a5834f12d203144f8810f05820cbc26e830d061e03b4305c43504c904be4a78a031156263402482e511e6009c03c8083011202ac05081ad12fe24a43a780c5070a0cbc2f9801d0c16265409785490ad626c23a7c8f3140622ac0138083014224a408a80ab12fe072c4c68049065e17cc0f281210e9d28de29b854f13230454048498d91e60dc44a78a031156264451b8a89131a03fc494838100822ac44ba80250262045417088f3004e020c04480ab035a02344bf8549039615ac00381a9017e0a1c52b896902122aae128824d024d28de4798a031156287e01380a106e2020a501c8f306e228dc4c68a1f06322644557804f11e6253c4e580a312fe00bc0448a61140625d250fca1f156225d44798aaf129e272c051897f009e00bc0448a3715552ace22d848e956329844794a1f932223cc557894f1396028c4bf802f011206b451b898d004625a45308975030226d409885410aba16540a28a1f05e12abe02b88f3129e2a7e0178a9f139527b60118381063226844f682f2948b134c5224a3791e600cc51b894e9527151c5494aad86e2272a555c98d140704c40d682df065617cc4ca84550706280c4d84aa986fa154a553c45514a7294c1fe4a0d81fe28322f2c40f0bc901b607f806c8ac315840a34a5186fe2942552c54500b915fe2bf8606954701041c0808c95430f44186460b822a23cc01780830156182a54fc089037602ea522c15304790f0619d8a4485f30f0417c4a9d839e024254dc1cb035129a60878a69021515be196839100920c3c2b7830c950b01245424a9984d6135a54bc1d113592a5619585f29527044c4d04a918582043a547c5b10a0d2a360558a8b83760212544c9c511e50be619182f8950f05c42058138950b0cbc2f9468f83261a3a541c10301f60992540c3830aa5179e04d85e7138129fe13e823e8db70bb436d4303878e0c0a2f3c2c50bcd29f6062810e8a030d940878501051d052e0a5801c941f10e422241ab88aa06aa08ec11d141d29ee087811d0b2129e62a38a6c94e301bc538807294ef00dc53ac36d07820be2539c03d14cd29c60d080b88203040407c8264942b0b9450a49cf8052273a537c05304c9299e1c28a6694db01041c08a6694d707440484a6985821642533c1150119299652885488be70e3c2f94a63883e17921a2c1cb02620d12530c371038200c40444a1588b6285252fc435062129161b68a4494bb033c26a80d094b7117c52cc45d0965295e06780d109aa08f252ac50507ed187622a81310c39294e2aa85cc94a311542aa4a4d86da2932527c01702b1293621285c89497108406cc1970899034e06c800b01a529261f784b2857f0afc2c84a3f85c228fa523c50f096514461c7845b0a21291620f89a6938b107c19b85e4864b06ec4e242fd864a0bea01cc039084a0bf2521c5310a5e13d42904a41858613fc29049e3883a278a51fc45506fe16ca2bec4170bb6) (ReplayFast.packedGroup 6 0xc5c2db85b50b7216542cf854305e62ccc4b4805c9073150c41c47738ee6231a3c0ca2f0ae11dce46687730f0223423f8c337088d1e06010831b007e0cdc3c0805d02f2107c226478186360dfc4944773805a21ca3aec41f141917a61b6841f0ae20ee4455457186da0cdc2f4439d810e0afa1b9c02f065f0dc454542bf8356092407e8319004a0b84540859317310926016887e81c3038412441ab91f2021e05183710376021a0c3c275030d00b65c1802c832b115442b40a788aa15c40d5402d832a00b2036c7730eba05043c0402d814e010c016806d11990a160db8080832b06845ac4099881e28f203ac7f10fde0992036c1a100da029c59d89bd11a2068402180a70132026c0898b3703ae074c4de82df057e0ddc0ca8b53065e01d45ba8a83078e2a9c40b419581322cdc1a18194813302640538391057e06b40d08217147a10642638343089502665c180a701320c545958099062a0a1459b81d703a626f405381a1170201d43f68a82850b26f404c839111a20c5c4674099814e2cec0538b57137a231c4de82bf01322cdc0e388d311a20de41424099937a234415f88d306e602640e3828585be0a1204cc043014e026408982bf137a234c1c8837305be233c098845515522ad42da8a190b9a21b41ce421d8372087210cc1b904312e7e072812296570e3457949d5894e2752203cb81080d06560d08b81057e074c203418b832a062c132432980920ca45954b57836a065c2108b5715d107ae12781ea973b0da45cdc38904652b9e19e8ae683d709340f548ab837211a428a88aa97330bcc2078a0c9427103c5094b9781fe120a5cac32f06192e4e07f80ce9723004c5b94b8f884206c25c6c40f15c92e2e28484b29713065c2108156970f0b5c289853083ab09940ea821b170b0af42474a8986862a225bfc049067507560ea8b7e96db08bc5b64b83814e2d6a10ec2d7043901b6053806c970313842254b7f83b209925bec33d08992dee0548b6b867a0e9a59cc22916d52b6e16b8214951b09d456d448b89be122a0d8c1b11671147e1c7843116f22ae428f899c822329240884399951a0e625bcc4310895147e0ec851f09152dde2188444874b0d541a683a496eb013c18644838472120a5b9c0ff0c112dc6174813500392dbe1ea83e896db08a406a4b6b84f20992160ca2502ea0b025b4ca810b25121e243844494370ec457645f5809e17d45124453839a0a1622a8a1a846f08dc142445188a2114a5b3c32b15fd2d9616f8b63950216d25b0c11307fd2c1e16f8a8095a72b4c58385b696bf0b7c42b4acb9402237a4cfc391159517d61c882c102ea17d22ecc4c50853267c21485df0bb111261a1844896bb02845adc0431095182601583430c112d661a18a0693fb27f4100430387d2109c18147e385be215c2e4433b8686273a083c343067503de07b80c301dd03ae075810682ab16f42e981548c170cbc26e860b061d055622a81548fbf1f7c3f1831910cd1f7e18e83170fbd2d4e1c88b52956f064c219844a82bf063c0af4ab1818a0342241c0c5156d0b062f68ab1144905560e68482820f0b040838122829705540a54b5782ae277410e4a4f8016293a59bc043166d2d561a7836108d9179e02685e696a71384271804f06252d462708312835704c40d54a9b86962a6a53dc0c514f627c2540c45515012d3e117822b021d2d3604d811b0bcd0d061a0844c96970c5c1cc4ac3862e2b0a5a4c40107412d1e1b4846a968b031401a823901ad29261f88a489687134c11e4b4189c2111210cc2d704312cfe247852504292cf62108ae496770e341a08af28b2f165c1794b398472055a59bc0a7138115860128560868b06bc1a24af5870a2bd252cc37514b12cd625c84d6945706d451540c1844e0302598c371166128de1588a3685f300dc17c48218a9e208254dc35908d928360dc8ae492230e6448882f293c310844d3c34308992646072812690db11f41ff484b805228322cbc597107316e42e4481593c212222a7c8150a9e20e43f2c02f1641175e0138b2086df00cc1b7454f8a9e212c0dd8814866b0cd44d3454f839606b454d85370a9e26442eb803d0fca0dec4368ad71029175e0d68a9b0a6e153c1c285d69537088c1128a9a96670dd418d8aea9663070c0424b2f87720f52596c45b091926be1bd854714d50cee5418072805b00b419d89ae96570e241864ad7815a2b5a594c33d15e52c9e064801c964b267410e4a01809e2a522e4c377072d0e8e19e83a288470b9c50043338666108c2e44aa985c22aa251ac03714692c8e0198b2294eb00dc1988a7496470db4199841f05f52a961b683230bd3107c17b403986da00e22b0c56105e516760c081af007a00842ce408d822a0e14046459d80ba0d1629f85470a8215ac1a24491954a167215fc043014e17a214ac295057d122e248835909152c861b88088963f031408444bf897e2c6a53fc07d00f2235226ac4d5019a29fa0b2c16508f610a258ec27509ad2c6e2778506963309dc5674b1784ea13a2310c2c503d50d8e13884e886b70d8c1ad807b0c42079258ac4bd129d2c4e25b84d68987130c11a4b11899e08f22f7c53b0bdd2c3e30a8a02961b09ec269815104812c2e0ce80b28c73144c2364005800a023a31bc6390c6e0072557c2c5155d157e056855e93d300a44f4408d811a))) (q (q (ReplayFast.packedGroup 6 0x1d4423c8752881304e4543840908851a5e27984d88a03162414780c507e21402126c25b049a069214ec0210539050e05081428d1701043ee4681807e016a256c42f0be50a262778507158a0a22255c4ab095a0f5413084388cdf09ec5884125897a049454c466b8cd61a2c33781f10d011a2e0fd81ef0d4d19ae34b866b03ea1a2a4b4ca670b7e2be22b7c021030226ca0a1c1430add17960d78b048837106c2f24739818a25d207bc3710e71025616b8094808b011407b4859836a2ba22adc2751625140603e8500853b17742ad829c90af146c2444853863a211e16f8b630b9120fe01e883d83a22b22416c32d13d120a61bd803d10b22b52412c0af16d5182e024860a904700840c0805c903f00cc03f45e5826a10dc2f9429d853a06040d783150bca066240ec1811579147e195851e9037103c19584428b0f161c004807e80b70dd418d805a9003070423547fd902a07823f8c0a516511f6619f840113291f5e1c582328eb30e1c54e474d87aa0faa162c51707f507a616281e88b5316a4302457d91ee010445f437387e20dca202c4050af91d2e1d88a548e9317541fd47398386144c4fa473789260de41cd4453835e114a319c4db080625fa0aec03504720572073c0e501ce026a2f9c45d081915a64e082c5013506ce01881b28ac3007c42f4345931a2cca187c04f07220c3a14ec18105390bf618e8596854706d45c4429d807a0d1455d422f86562de2116ca0103c2270a0a1c07b045a08bc1728b02812b08ac11481b9053901fe1b6841f05f901d62b4820080db09641ea4037883e1fc200fc2550496096404a806d04ae00dc0a181bf0fea04c400f807f045608bc03a810f0fb204241ab836102260ddc28985610736172424982a3102d15862db85b50ad616b44d883ff102e145c247401f806e095c04a81ed04aa078c22d81e1072601b41bb85610b6e165428982f90be60a8c40088070fda007c1d888290f920bbe0118856803f0bbc57682f1081e1f2400f8467008627ea2f9c25704aa2b322b0c397006e095c04a81ed04aa078c0f0806d0a260a8e18a845b0be60be4151880685f30db420f846685470c5c400409580da1ff203fc06d0ffa06b40a1406d80da009c1b8809500da01fc41f8027045a08a440d407f80da0be401389c500f200dc03f82a3008602844fc8b3110a60c5c1a1863285470a8c3ec883c85470dc40368027012b070c044407f835e07b412b825504b201fc40f81e10396045442687d90386047c3a6407f804e0284598884c80db01fc0e1806c80ff00dc4e2881d00fe1f5c0f6824b04ae0694426883f063a060439b8739105a0f9401783df16d901fe1ca803703da02ec036807900fe02540e1883c812b08ac1178109169e02541ae89f880db2c8400f802f028601b43eb4143845608a428982a280db00dc40e806d03022092036c037138a2074417831d04b2092c082825703da0694412822b0452050c09881af0ac2103c096882d00da1d6429482a282871d243a5805f0286285a40dc1c1103520760e08031045a08a440dc42102b90be603c82f88c3b01e4171803313f10be60138968806f0be401b861c8fdf04543f447d984aa0964115822f0fa3049c084429d8a260a7230ec61d0fda1f4418a8a7710011f463e8831d00521f223e8c31d0f9208a41178b928c3b18743f487c90fde1fb403e8ad1108e16d453c88068c3b28743f442f9806e1fec0dd89bd05f21f643e8822b045e2c84017881b0c3a044c0848023103a208c5688ae1005e16dc078859514362db23ecc9bd05f20c740dd87d1964200bc3e842f985f20c540dd8a630fca20ba17cc9bd05f2207c3ec8a1d822a1872507c45b14510be612b8259137a00cc03c82e313f201541b88a0f05f2206a507c03300f20b8c4fc803b0fbb299c2a385b515a1155e2aa82f3089e28c2175c2eb0fb20c6c42d42eb863a155a01bc7fb006e021c3f640378ff600b401b82eb0f9100de3fd87dd0b9216d42cf803705d60e5440381571666205c213883383b60e4c59640378b9216d403d822d045e0b94027801d006e00bc40082df065617cc54088168fbb01ec116822f062a20cc3ee831b063a283c172804f003a00dc0178800941f29dc42d47dd90660c540168a0f0fba0c5c53b87d8941f01ec116822f05ca013c00e802f0f9120ce01687ed0fa20c6c18e883300f608b411782e5009e0074019882e8b7716ec2e44969845a08bc1728a1c908f0b94116822f00522872414c02901fe2db23fdc8470ff620a4494c02f073b070c5904373818a0a2c087424985ae14b20d5c4d30965055e1b981ab057e055a0d5c1ab005a21ec0d5819504910c96210845d02b204cc50742eb805e06c6051832e835725a40ab81b103560afe1b68a38850b0db451a41b182ae0e740d880a3005e0a120d8c325073a0bac0ab81b1057e23823f1c197171d06c6011831905c2065c0d8840f16d20bca1b9c0a306e6055a1cec0fd064b115418c837f0fc5055e1ce8157014600b44948969064a22324b4c37f06361dcc1cb4929832a0e72455c02311551e061cb845516bd1dce2db82e114a10e763b98157127e0e7405183248ee7055c05189c682af23440ab819586fe0b840ca8a5882af1dcc0cb81b50842055c5a08229119a06d43c04773918e1dcc175839d0ee600b4439802511570c5c2e48857807e) (ReplayFast.packedGroup 6 0x47e008829907c2018c148879f0a4e05da031c1a70a4e004414b82910532018c3bb87a50f4e047c0c68764823f004414c829100c61b4c36882d7029609f40a88b0d019603240b3818a80c7069c2938011059e0b5c14c827d00c61f0c25d811f167213843de8171047206140c5c0ff034906161f28b8082e3004414c87c3052e1e0c0a5827d13a62c34082813b0ee2015c0fd81630309047e00882990f860a5c3c1814b04fa058408f8b0d020a1dc402b81fb0be1047e131801105321cbc39882970f0609f406580c9023e062a031c1a700220b3c16b82b109e605c42fd806309b218642c18a3680c7004414c847d08f206cc0318793051a1eea0d9c14b00220a6413e81b30f221dbc0a88169034a019c3a241b384520a344d48760834f149c1f0801105220a640d981a70bf616040ea83f50f8228dc3d141d58f6228dc3cd41b38f7e0fd43d641a780220f8414c84e5097612dc3d7418d83f609d403185fb0c06177c2b385eb031a1e1414687a102c611e42158189092e0c6c1f28798831b07ec23e84948317069c3ca41778f6e1ecc0b885fb162d05c62c08a3682df12ec272411f8572047c0b7416b869a0eba08ec0bb02d602ca015c02b02390206013808082d70dac04441598532062a0a6c61706b619aa08ec18d023904e611c813902d5052e0088299052e11a2026c353069a059a008c27d009a0044086c25b05b503ae23e82b2818f0db44f9406384ea2b3a008c177057605c414780eb04fa06cc0318b1f0212043411f83db00220d5c1b084a309a60f94247830d0872110a031c0c711aa01e40ea835f06a2018c0448009001a052a031c1b3009a07541a8835f04fa235403c8177148a053411d89cb02b20f94031824d0899075613e81b30a5223540ea8a45042f0dc423341d586e211b20a6c27d148a06cc0a6889e836705dc15d80eb03662c7c0ea88d4826b04d425941d583aa0a3c29541d584fa298458841b3809a05dc15d817113ba09f411f810509a6129426a81b300d22b8c1f385730c1e07545be80b883ab298411d41b389aa062e0c5874282ef09f402682da82e3013413e82b905b5056613e823b047a05ac2518138829709f40b5801d047600ac08241338576048a08fc2b902e62ce2063c27d0192031a08ec13302b1013608e827d009a10845a1411d823e03ac13e82290426065c11d823d0196127c0408177133901362228b41023e29fc02680eb04fa0a3410b8069020a0cf419580cb023a0224051834b069a0d440b8828f00aa123c0b5840b08710476064827d0452235405a8b1f021e04741ae8170823f03ac08f834f0296043c06481b50475052e08f8351069a0d2c106821114fe013413e822911aa289c11d8b43047a2d04251844502e22a1c0ea816b061210e208fc211023e235451389cb0475047e026827d023e0d0c082411f81d609f411480c9139605dc3ff811f1671013653f804c823f2c7c08784e7023d013602684d3093e08a422682d11339013613e823d032e2e0413e823d0452272409982d1047e032406580eb0a0208442538159029601340d9834d094305c4225414b805a02ac250404d816a2354026810f06ba052a280ca2711aa043c3e884e786ae179a253c4e7015205dc250c7d111a90ebe2368b55075d047e15d811e851f137c15e8b38830b09d42c78184851b0ae427081751671047e3e8811e82ef0aec58f88d4818f08fc25280c682e305c40bb40eb84fa0adc07588450479061e1fa86f682ef05dc0b540eb856e0a3413e8501051e27540c3801501d5062e1fa8740830f21b4146827d056e0a3c4ea84a1047e058425385f90b2218cc0b5827d05b608a40c581ed027613540c387030d0e1cb425d8a8c830f239425b84e50bf6180c30a8567030e19c434189a30d1123961fa86fe913f0f94226486d84fa0adc14789d505b614040e981268a0321b415b850113e21622280c35706ba1402436c27d056e08fc422c4a1051d03ae15b8633024e03ac16d804d005a007401a81048c6704cc4e6414b82962d0a0b5c0cb164d059e0b5816688ff13bc1588a03151e18620f4c169012e07a2052c28315c6019c57d405b9286016c55688e480b7016c052897d065a029423f897c814b016c47280ad01fa028448e80a5138225ea23fc05b11ca009c024863300e606740d1847f1285173608a837b0a9216dc2e6809110da0e6a23fc05b11ca009c23f8a568c67016c07f894288ff03144af40a58782016e472889f13d225ec02d80fd1362029448e803d00460b7c42283810632299c0468af5022a15242a5854d079227b42ca85550b46173c1788aeb07fe0ed423f84f10c65016e44f89e912f6016c42989808f030c743c0405b93d225ec1ca805b12fa227c18e8023136617242db859505e6103c51149e994c626ce19e89b293830c5c34549b1936225f2280c34f0a0126ce195833712fa016c4bd49b197360dac47249ab807a0232239c55114e5039e2398aea80b703f444f8319004600fc4a18a5911ca16dc02d802f0b2a03c417883b11562257a042c0270142021204ec1150eb101c61c98043013a01bc038856901ce2c22337c14d0cdd059e0b3801c8b3701ec1c9859a931b28b44bfc42d088525d625e8a990eab2a3c2fe47538ea6296c287841d08d11d4e235846d083a10645c5433f867e0e9a3a8c093135606a2353c1d10eaa)) (q (ReplayFast.packedGroup 6 0x54600f80fc81530594037835f069a119c29682c708da12fc15e82031412146c05440cd85d20b9c11481aa8153070c17380cd13c501be0b2820302a2069c15c864306be0d34007801508ce11b4220864100de02a431681c5052625d4277862e838b11dc0e2415182760aac0a88641044218b225fc4df0a590aae1af834d08cd05961aa835f0556123c0b682030c861914315863f0c7a268c30d85e30bfe059431d852d0c822a64316822909a604e4032836085570aac293861882db0ba4172816c8557190c318862b0c7e07dc155864104e212dc4a7443f84ee135a137c27704de1b8210dc91f062e248a076c2e705ca03b2101c21b03da190c0c88641096e139430185eb087e12fc21e863d0c7e0d7c24a847b0c56080c03144bf8c7e0ba417284430872128e2388494887f086c3218641096e13942fe85b10c0617ac31f81ed088210fc31d849508e2128c25f8a410c5d086e321862503da0ba4172863f0c82156c2fd86030c2a17ac30c821b0c8a268c315849508e2131c251421b8c4a18fc320855b0c0e14ec2fe857905d20b9c17285270c62086c1c489a50c5e112c22289d107ca0f7c269861f0c6a130431646198036003c00a80190c6d185e23d87248be311e435245e78c0e14ec1c4c26d05520e221d2c2a905990af620083a480cb0af403245df80462b720aec45f02b90b4614182d08993132411a45d5837218e21c5c38b132916ee0178ab083d308240f44581809a158215bc5810ded01961af835d04be0adc032458f8e060bb438d45858dea1c7417687048b070b245cf458185da1c422b9c71705da1bf22b3c4e70789145617188d68a1b0c0438f450386be0d5415c8b848a030d34007808304220222273c00f0032033c1f080d689ab0d7c1ae82e704be0af415b84b18a06278a0adc01b001e10840ad43af875e07440e6891e895f0d7c1a68355091a10f423344a9835e19b2253c4df09ea108a252c00f002a29c21f3c35d07cd0566007801506aa025c0ac416d82da10e2251c63d08f21912250c343017911fe36d86d688ef0d34007808288d30d7c1a68421100110ae2498b4a884b037c13b89d709ad102e0248b9487e726bc2da43e78032042a17ec02305f90ef623a8554875f261c0e58930875b27641b343a38572082c4ff420784ee275c56741a7840e069a1c4c1ff059909fe14d866e841b09fc10682da86cf0aac166436184f20a5c16d435b94de0c4a1a9c3c5008a1a3c19d435184d2130a0bac4e102ea099219fc48902ea123a048c37b0b9a2ad423b8475012217541ff430988b61222099c0e5026505762848466826b138c1f5411386ee076c1c9813507fe044c04f803b060e04bc2e441358b9e16ea01cc50d0a2a00e421283bd026a0572076c0ed07a90b4607282c913510a361af834d03860a3423642b3869a0d54119415d837e057214cc26b02490a46284850f08450a3e28d852c851b143428a8422847f093434640a7835e029a11ec371153d08ee1ba831b072d07c60db836e83ab06ec59041b3807a0c743ee41b1875a0fca0d3c27f02d20692053c1cd014d06360ce89e0831702cc5b5407580ea17920c2c2df08a505de2db856b0bc905c61b387d682d700f42da854710790566557809a823b0eac1db40cb805201ba054c29713fd025618c8aea809b007c02687fb012a03f2026c7fb16f602a43fd80cb04aa0e2c1c4833d04ae26fc02688250fd1013625782550a42095c258843904b2049c0268319023a205c05781150e6904760e8878b0f1211e43c3404d895e09542908257096210e4026886881970cf405480cb0ff6095412c8229023a0a8c5798127015e008c11487e902b2201c3f787f507021d5c479814113d9047619e8af3015e1fa416f8a73070a15244d58555078e115408e40a9803e032c3fd825504b21f841b4833d01521f3c093811502d60e8c05787c882d712c4257825704aa0e241c589bf08721f9c29086a682b31f2418c8806823b0c2c40b40cd803e203a065c7fb003e02c44de880e816302c419f405580aa1fea064c3df0a6102a605489b680ab007c02a880f14ea1fb202ac0330362207c30e825704b226f402a404d822a1a9a008c27d00220a5c02680c9020a0334065811d125202f41c6814b86d208ca066c2d70021013600880c904fa0414066804d02b103260648421029504e61af8062823f0b9c17183c48193052c13e80ff13a50196281842280c70d34236404d87c2004414b829105ae149c0d3806307ea013403284e101921d6c3bf877d0eea1dec2ad82b108f22c3c2fd40c987ea0a5c148829902722d5441d8a7d10550196026806307ea069c2938011059e0f8414b8291167205840648057023e04e403287630f3a05362ad827513b501960a684b70f6a019451b87ab0b060a3430c89a30f19053627785070512184c15885ff0f6a156c3b6413983f607c43b4876d0ec61d7c25b828d08fe11e43b3411f8eb61dfc3be855b09da12dc3aa40c980220b3c59c8299052e149c16b804d029a0f840a584d304fa08a408283e507b603240b584a0809b004416b83e10296134c14b829904fa08a40a88b0d0196032408f81a507b6098c02683ae823f052c07f8b0c80cb0ac423c8a370b0a280a031c011059e0b5c1f0814b053209f403187010e06047c3b58151161a032c06481671672069425480650271) (ReplayFast.packedGroup 6 0x84408682bd00de0d7c1aa82e5080e123c28182db049609641af835d05ce1624258425980360d7400c836702150436127810c844301bc0a685130a5a14ac09c82d7059e0d8420e827b04422394396422185321adc1fa86c280df0d54037834d169101be0a682590a5e088403782ab099a053400d835f069a0b8c00782e706aa00641f083c5089a110c12284e1091e082405e846b0522070c578824b14ad096615585290556006c12c8281089a091410985030a260b6a12cc1350556096414842218442138422142218556088414842678dc21b6432684b90849088603782ab099a006c171800f05ce0064114844d00ce088212cc25905ce0b943a642158c0a037c29c80f480df05342c2806f01520d7c1aa8573042a0adc23f8271055a09142388abf091e0e941768b350bf617f430a857909b213ac279816106a21adc14a82670d250e9615682710df205bc2fd861509b2186c275829502c21a5435d81fd16290ade10a814d0a520d5400d835f048a123c28983a307d90916226816d08850856221806f0152163c25b814d0b0a13b4226816d08e2085437c85070c2618342ff8615166a091450142158b1e12dc276875502dd05360a6835f069a0854233429f8d1e113213dc2e305ce159a10ac523029a02a410a8293056d08561aa834d0742053417382e504b211341ea801f0152006c172886506321f8403383ea82c30ba417384ce829b0534166834d06aa148c1d0801f0a2603f20a6c2e905ce053411881610a4e085413d83a50dfe13444e8829e874b0a640a64367812e279a13dc14d07ea09ea144c06716010856054814d042a058213dc2990e590856118829908020b94171800f05ce006407e8317063a22a410a86ff07c21344110c0cf07890856007801905ca0ec44ef894c82c31c540a68713153217f42bc826b098505360a685270d720d340a6835f044209e45228138829b137c0a68161042a1aca0fbc2e503ed05860a6827b0d8205340b0827b89be085617280cd0a3604e40fbca450313093c13d840682c308540a685f90d6213bc165414d842a053435986c105d20b9c16584ef0d62274426883f50d6d053626f80a906be0d3400780cd09d613fc28e851b029a0e742ea844b1412058434e82cb0d5505860b086e10d8a12dc157828882c30b2c393872103ee11ec476414d89be033428d82e905ca26940b6814d0dbe1c9c354868303e60d9a0a6c4df019a146c0b682e505d2269427f814d0d3a1aac34d86710bce156a0a6c4df019a146c0b6814d03ee07d433b414d85ca0ba426f80cd0a3610e40b0816d09fe062437086770ab60534301831d0bd612620c4c3670d9e1a1413683890b1616342b285eb03120c7424c4367896e09c41d684d6842b137c17482e50e521cb436180cd074a1b8c28e851b04e2085424a89a502da1ab434381f706ce276458b44958e5a09c4394835f069a1c8c2ea844b14121ab40fb847b06ce17bc24a4215842a04e4522827b0895085626f80cd0a361b8c39482e905ca269421c816d0d5a093c0fb8a45042a016a1d2c5270e290d8e268811e86a31b2417686ca859709c425b82ca859b132c25341a785ce0b9456f416985d20b942388479098e1bb2074c1690895039605e828d13fd02a637480a90de2069c37a828304e209dc13586d50c9e1ad400880e901ca1b9c1fc866285071bc437a82830daa14a437984b709da0b2e3aa84d685071bc437786f5059614b427485fd0c0e15e429d82ad059a07f4348827f0d6a12f411a41a781521bc429185270de61b5425b827109ae17f430385790a760d8c0d3827b05061ad41a8864e86c7006c0f6820906ce1a7a0d3c0a90036069c03386f10dde149c36a82710a461bcc25b82e905ce135c303853b06c6108420e81a513a205a4363869f03ee0e921b1c6f1096e09c426b86030bd60d8a0d3c6f10152149c36a82710a461bcc25b81a70dca135c30185eb06c61bc429186f3096e149c36a827109ae17f42d882e905ce13444e88b1b0d8d069e32786d50de61bc41d88b190c0617f42f5857909821ad40d383638dde0ba41728443134a05b434f847103ee12520d3c00f0032034458640a98de2113433c80a90daa14a429386f30dea12dc2ad84ed0bfa16c428386f2815319e437781ff009a02a43798b81052102a616582750dde0ba417385050ab612fc29685fd0c0e15e429d83890d8e13fc4e880cd09a21ad426486e480df1bfc37882ed0e31006e30c806f0a46128c32082710036191415682cd0b1617fc25183630c81006e0d384a300de006c05444cf8452133c25940a9815209fc2f1461b8e3a1a5c3654617803e0a422f1c62703fa18fa251c01b0c611206007801901a2232a23bc00f0032284215ec25304be0b6a149c4cd094d006e037801b001e005400c85290c6d080e10186170e55080e23e84810e3d071612a82da80df01bc0e282030c4a18fc318826d0a5a190427486030c0e17ac29d83890c5e128c5204203869a0d7c0d3820304430a5c2364203834e09e40fdc35f069a119c522846c838b01bc31281a700de02a413c835f069a18fc0fd8627052e291423341ab89da25d20d3c641053218b20b2c35f06ba0d3417482e706aa00640878a05052612fc25940a98c4a18fc0ff863080df0af4054820306be0d34233806f02a2059429682c7097e0b9c504851b13c5)))) (q (q (ReplayFast.packedGroup 6 0xe8402682e301de1584032811e80db0b9c17280e300da108a077c34d06be037a032c1350786108c007801500e60d3417381a10a121d4c2988065001e00641b080ce81c7146c29540dd86be0d3417182e701ba0f1406fc4cd09a2119a06ec04d05c610042b083d7026a006c1af83550786108c06e815908e2146c24780df01c603d432d86590c92194c32f827509d20fe430180ef0c8d03d602682e31162006c02c80f30d061a1433e868909d20fe4301866101df17ac04b849703da02ea071c35f06aa146c244834d0299037e02682e30802158409a83c30846146c1af835509120cfc247847109d60f5c00d801500ae273c26e832101ea082421e80df0b5603bc0718559053e140c0a84159809a03741eb801502b2015c4e7816d02c21c2c329827709d216a41904159809a100417180dd13320df41e183d705ba22c401f81590346055c497811514ce15342a885cf07fe11d42d941a3848a013417184010ac204d400d834d05ce02f43a9828d03ee09ea0acc659034601640b6868281bb013417184010ac204d41e1842307ae0c6c06e81591166072444281571142124c38487270cb20f2c0f4c27713ae13a20e4c2dd008207164b48091822a02420acc2e3009a158400d835f069a0b9c1aa851b091e0564102875282b30d7c1aa851b091e006c05d8097009a0b8c1ae89f1112d037602682e30802158409a83c308460f5c1a68015139e03740a6c43d02b903be02682e30ac2005400c825d01de05640f040e3802a273c0d0804d05c610042b081350786108c27583d705ce196c32a865f08de17ec30a84d9054e0ab4158868f06a6099c325815901120a2c09040df81b6037c07184f90c8d03d638586530e1e09dc27485fb0c0a185429c814d09b1037618d835f06aa068c0e2870b0ca609dc27485fb0c0a185429c80f501b60374333885709d6006c0f486a101d61c3c28e868e838b0c6c0b0c3010e42195c13b821509d104d6026835f05c60b9c00a835505ca138c270849f10ba2afc0978863078a058409a840110c20c6c3ed89cf0342212424981a38a1a1c220b0c2e305ce127c1e2812f05ca013442e834d06aa0f8407f83a102b71f6c18d886082a309bc07a412f8dde01341af82e306aa138426f8abf0dda1bd423c8862819b01341718560809b01340a840c986ea2964097830680df0dd4177839680d707cc354404d819a013403580c900dd03361a683550466013403584bf05d20b9c0378441087614c429683e507b21ee40ad84d3019a2744275816103461b8434287270cb61c2c367872104da037c11183890552058c2bd41a380de110403581a3059619da0d1c4b70eaa2c720b0c7b9009a01ac37187030cba1a1c396870d0e461b4c13884bb087e037c0b182230afd056e00c804d00de01ac29883e5001e03542968441062a12fc20782e705ca056c0b080fd003e278c28d899b072e16dc2ca82f3004a24e20b0c04d06be0d34236806f038617540b04187808202320b0c01b069a0d5411984a080d701ac03783e3009a003c00c815106c6033c23b806383f60d7c14b806282a30134155414d848e03d2035c06b0a4e01340c387148153006c1af834d042211b2035c06f068601ac00d804d00de0e7c1f2835f069a11b41088467083a08341b0840f017a070c00c800f01aa03f417e888a81130944505406b8a560136026833d00dd01a6300814d0d0607f433b404d80d601a429785130152013414882bd0a021ffa026c24b009a07b416d406b80d608a40448253052102260358089053609fc1148a4516820a42044c06f07ca003c1ef834d0112144c240414d83f207bc34e412586be0d34235406b8a1201bc007801900d60f9406781c480d70d7c1aa806b157e0a42035c06b04c60a42035c2e905ca10e4037835f069a01ac092844108d6006c10780bd0522070412981a480d70ba4172843900de006c0358125888a144c265842308c60d3400780890ffd0386359867303e61a62034c4df00d207b4026829080d3137c037801b06be0d34034806b088211ac148824b04ae007c0d281c1101d01a60378069068601bc1f18293003e137c27a816102b6053402687e1030219cc324868504d20492034c4df09ea05840ad8151034601bc172801b00d20f7426f84f502c20c541748221088a2694148804d003e009416e82e50456087c3e288650fc200fc41181810a8219d4339867d0cf61a143388131000e09ac1d581c9055e0382110c2cd08c6013400f87e1030212a20e2c01f1069068e26f861709be13d40b08019001e035441a829082a30a440a6c01f1085043639486e303fe1a1a057c68707ea19ea037c35f069a0434236806f170208841a683550522007c11980fc8153097c12a829080df02a40d1801b00ce02bc110806f029a0b9c172815104b20a64268825d16dd054611080a90346006c03380af02a214a409a81c505210546037829509960d341aa8233044202a40d18b430036019c0a6852f02a20a44271827b07d102a614a80af0442053405482e5049a0a6411f852f08021f7c148824b04ae069214cc68d0a590a56210806e84b314b416d820d84aa0192057c1ed009a0d34086835f08da0a44110801b170202a417281a10fbe02bc3ff410d80de118c08641f583ea07fc34e410d844201bc0a6852d021a083412a84d4821b006c110814d0a5a) (q (ReplayFast.packedGroup 6 0x661e3832880230c6c2b7400f80220d7c1a68059001e10ec233400f80b2003c29880670e42003c36e8271009a016439184b700220f6438384d70bfa170408e83df0df5003e007801b09c2006200dc00f0a4a006c031820b01ca01ac032829080c7003c28982bd003301ac148400f801e0d341af84670032019c00882e905ce107421d89d10e421c8c35e86cd09de25d2007c011001e0f94295400f801e006613c8062801f004400783df0a55003e1af834d001e006406a846705c602a4026894500220d0c0338011009a0b8c4468421088210ec49d81810cfd019e036835f069a11b4033834d06be01b4233815300e607ec13c84d3002214c413e8243001e00641ef80d080e7019c1a6835f00da119c2698229009a003c1ce81650a2901b60338229084e144c148825316221084092827f088901ae026834d05c60d54119856080cf019c008800f003201a606b83e3019d019e02682e30566255402682e3069a0d7c41788310522119c210893b0022019c1a1888c80cf004418a82e5009a0b8c4a98375072e16e42a1800f007e208c46681d512890196026835f05c60d5455f886280b3013428982e3109a213c1484015875e26b2008c0df00da01340718011078e01941ed806700d6180c2d3835501da005402c809f00d2022418f837509c6033400d82e305ba003c0c388850c12129403989190156086c14884af08a624c2044c04d05c60b9418d89ab125901a602682e3064226ac497405980220b9c17283d504c20944036801b00b208240348057017a11a40d2406b82de13a413b865080d30194071801107b6019c07680690ca2191c25d816f0bfa16c4035812b0c9901ae29485270cba27bc32f406980220b9c17283d501b607a4033405980ce0b9c17280e301be00441ea826101da0f6c271806d019a0194174800f002a01cc225844d080e2694075847101b601a432386650cc20164103406980d204a432c86510cbe19240b782b503fe17ec32686150a52280c32e406781c6004407683db0cd204a432d401181c60044293852300ca0fa403680cd01be019c04480a5015e1134035804d00360d7417482e305ce00541aa8019037602d404f8583021e274426984e7119901ae0358068815f006c1af835d002a0d5400c820f0176027c1688583091a290408740a58112004403283e900360ba417289a501d208142258443029e0a22044c0e30022148c09c4069809a0b8c17288a1130a0c6c4c1406781c60044293806507d2006c17482e500ce112c4d28089015e2b6c03480a4815f006c03283e900ce269c07f8103015e134c0a98240815f0b941748011003601941f480670896269407f80e3009a149c29182e301ba0f9c035811f009a0b8c4b0406b80d602ba06ec2e505d2004400d806507d2019c22589a501f6038c293852309be01b406682c91506049c55b802d0a4213ac052810d01c201ac4ba868480d707d403586de814b01941f480ff01dd0226008801b00ca0fa4033804d01fe03ec1ae82e3003223344b28a07021e042c1618126802301941f4801b0112019c5c0801100da03341484089802201b406680df0522013417182e502b62172008c06507d201b400d834d0a5a03d406e8213017a004457180a5037a0222008c00f003203e400840dd85ca01b407a806507d214b414080cd001e00645c080dd080e098408280118022035a06ec01b06be0d54247820b01ba0e8a07ac52d00ca0fa403680cd0036003c00a80671702112c07a84330a06041a07ac0ff009a0b8c09680f512ad04b6026801b05c6047e05588cc81eb013429680fb002203fc03682e301de255424987270d7e1cac0d5872881df0134171894481d70b9c14880a9051e278a074c2e905ca269407440e584061aa410185f10d5d038e03281a681bf019437286f109761bbc06f812f00da139406685fb0846185427580e3094e13ec37a86c701d60ac434f816909b1038e37980df025e01b4066842309d6019437286f109761d5427240df8de212d427285fd0b82180c2ed84b500ca1b94026800f0032037c1db849b07561b9c37483db01aa134c20a86ea81bf01b42fe85c10de212d403286e5009a0b8c17382e512a625541db837507561ba41cb86e70b6a0f6c1ea859f0c9e036c548820680cb0d7c1a680df00ca038c1f0864f01ca149c09686d481cb019407183e10c9e1bc413b83d70dce04d4377806d019a108c275801b001e005437a828307f201cc33c8663162e17ec30a80eb0d3e05a404b84d901760ab410586d481c70194374406d869a0d545a44065826a019407782e3009a0b9442d842305ce0f1402682e305ca262c1b9896c80cb0d341aa806507c20e8402682e301c6158422684d108960d341aa83e107420b9409a82e905c60b9c211806d080e131c130824f04b6290c07280ff07890396211835d05d20b9c00a835500320414072809f02660dcc0878a7b13a214aa072c01b0176140405a40e3869a0d5403283e1074204d400d835f05ce019c08f87530522083c298846709aa039206ec28d017901b600d82e905ce0d5428d80e308c2142c1d1852e80cb0d7c1a680df069a0d5406e83a100ca047c1f58135052204d41a683550742047c21182e50a6201b410684ab01ea112a08fc04d05c60b94175885e81eb006c109801506aa03b4504809f017501961a6835501ba) (ReplayFast.packedGroup 6 0xe5403681c1084200ac0188079033a004c5278b7108721122036c9c700da02ea035c06b14660002035c00114c20e5403b806b02ae065447387730e6d01de0008a6102760b8411d85b51502016447d4075837e2b92035c881015e234a023c0ab036e0202022c3170fb9010e0ed8088806f11642aa4001800200dc1e0802d137a010c45f83750686045453681870a9215341e385c70b9e0ffc02283b107d203fc46640458a2e0fdc282824911dd010e0d0802d137a0dd418b8a59008a00941a180430076010419d88b6806f0004023806b003e01d404f831b007e08ec2da85b90b3e150c5998077084e0084419805d02f200dc3ee88be80eb007c03a809f8f9a21ec2f4887880eb0e5418d803f047616d42dc85470b3e150c5998077084e008402e8179006e23ec0ab8a97117d01ae18b8001008e027c455807500d5027e18b8395115622040ab806b8d1621c2023c1bb138a021c023806b00e322341ca823c80d70c6c01f87dd121224a4492404786e20dd4170831714b216dc2ca88ab008e00942ab4047872a08f444340438b6e16d42ca859f05e6284c1834015863600fc3ee4011885a17ca000c001002a0dd400f839500220f041a1806b100601c402180b9117e15f42898ab714ce04542a685cf07fe145c29682d5059e2a0c02380cb1199010e00883c100d62334021807b0782200c1a1845b003e00a419d819303be1a3c0618409003901c600883c111de01ae013806b00df0e7402d406b81ee0f044a5801f0686116c03883c1125225c4494892512ca175c05281ad050e04c40e581150ea1004600f806b019201bc19b836d083e28e42b888c700221f340ae898c80df21ec00888dc80d7271407089c500de004444689c51252229a008c23b0a8a004200ac00106ea01ac1e0801511ba239c47d849302ee0e6a00ac3c1002a027c070c94501bf24a402d409f87821cdc4ab80739252263a00ac3c105c216dc2da80730a8e15ac1e0809f143e179400a409f87820b845408978802b0054498406b80020dd4035809f073608ec440849310ed027e1ca80bd013e0326473836d1472232204fc09f063621ec1b68a3910e5027e2dc854300ee004443d8881066e124c39f407791ba0db451c88c680d72714035823b11421cdc459406b938a0b842da806b00e72a044c3406b80de16e42a185b70ad601aa037c93b125225c2035c0110bca22ca000c06b00de116c18b839500e600040128a590b6e16d42ca859f05e60bc403b80b906860c5c20789c1116e212c01d8443084e032203bc3b1081e116c1ba801f07262afc1a181df156e110c541830280030c5c52c88c70b6e16d42ca8001008b1a2c45c40018b3e1fcc3fb87f906860c5c1ba801f00862d6c1c9833b09ba064c554845900ee00040648305084e0f1c40a848d04ca025c022407785e60bc426283b3080901ce1a1845b062e007c1b88073004a01c452c85b70b2a0bcc178840f0762085c4dd81c30d16244c030890680e30e4c55f807080e70d0c18b801f00e6000403b882700e21f744814077862e00044948b5d0fba245a039ca590b6e16541b88343062e0bcc20789c11376070c039882700e2240a039cb5d122d01c601380a100e101be0358073062e01dc04f806f10ed027e012831714b216dc2ca82f107660bcc20884130b72150c2da8395017a26d43e387cb10f2144c55484590a7a17ec306816f0a0e1d1a03bc05910e901ce039831700ee027c0378888813f00941b8831714b216dc2dc85950a860bcc4da840f1376070c4454077910e0166011805880e724a40398023004a2262039c92900b624a422d831700e629642db85b90b2a150c17982f1136a103c1d88217112a01862dd806104fa2c42039c9291132016618b8a590b6e165417882f3098a16e42a185b50b3e01cc02c406b80d6037c0128a590b6a01dc58388e280ef0d0c18b80e1126e250404f849300ee240a070ca590b6a151c5ae80e112de2a5c48a40e1925229642da854701c2027c48b40e18bba246a06fc06b062e29642db859505e60bc40ca83b1081e29642da859f062e0dd406f88d301fe0d0c181844281bf0dc401380df1382243c050808281bf24a44e08b5d125501de050873e80d701ac0118025110e21d4494889880d729642da806b115601dc2498881112624a44564073862e00fc3408b3300ba03cc20181630852124c2b1406b94b216dc2b5806b115601cc44985e5111101ce52c85b70ad601cc43b85e5110101ce52c85b70ad616d40398077960e2292039c9290bca22b2035c31714b216dc2ca82f107660ed417985b506ea0b8402c889d0fa61f5406f4059862e165417883b3076a0bcc1ba82e1007e01cc03b834502fa136c035805901bf11442aa400f801e059a06ec00f0b35036e00784f681af003c1b2401d801e007203ac31708b620cc0ed839300e903560df8b3c819f067405780cd81722a22057c04316e5027e1bd809e8153009c06280ff09ba295a052c027018a03fc58f8aab14ad027e2fb85bf08550226270848a80eb123c213851702250196032885880e70dd418d891107322b0c1a28077080613142dc81630a86158c13985de80db00c41b881bb1456065c578832480d724442ec839880cf124c03140658726116c0ed81b5032e2cfa031c1cd030206bc03a4059844a089c299404d85362c4200dc38d0fe1))) (q (q (ReplayFast.packedGroup 6 0x2bda035c00111ed01961a5828516fe10f4193406195b22bf4307405f804e050a009c45d08be004a029cb5310d501161e7840a8077179446f40318002260a00ac1e50e7900461958031006d000e01d800315e2004400a88f08077035400140158006116c1c78431102a00ec00a822904ae0a8c1164015871e116c218881506122afc21085110836148c2928487002a066c0af83d306b500ee22d8003084221641c78431140201ac0c78b76806f29bc55082648063138c5a84017808a291c29640158a62146c5234003800603dc07e800301ee005c008801512e5005e00180f7002a005c00880651151005e00b801500060044493885510a201bc4e2898a802f005c4e28002802f004400a89670022005403288a9002a000c1b880dd07de0fc4008801f0726116c0108abf13c6085c282898b063a16644a683b100c1005601b8017002a000c03c8371142a0e3c22d8511086200c40b9806a806f000c03c8371142a005c0278031871e10c4184831309fa06c200bc38f08b62afc001807906e228541f783f1003e005c4f1846a802f000c03c801f006e005c001838f08b62afc03c8371142a005400f82170062143c5244031871e10dc206813700d5005e001807906e2285400f845b0062118c287838f157e29240ef8437081a16442468017001a042404b80828063000c03c845b003e00dc10b40038022000c47e8a01071e116c21888150a2200ec001880f071e116c018403b83c2014c54a4037871e116c55f841d083211945248a148007019400188750006004446f8037117206cc2c388dc806f000c0088aca80632afc28f4003806228040014031800600dc2c380310862206c17e403780ca000c1c7887106f6144421881c70612145c54a832b00760c2c56483c70e9100561c7845b157e007c4e1843106560052018c8bf007a0dec1c7845b138610c40e38309011e145c2a685470b9e16d41fd85c9078e0c54185401583b22ae44ce822e801706e4169400380160194008887d002a0194008887d11d206040108377006223dc18e8ad50b6e16e42ae85950a862bb4411805f0762233c00180f100fa051411880d280630044405839300f6007c22d836d05f2107c28280db006217242db85c707ee0ec406388ce802b004422d839303b6123c28b8021101220141bb801511ee0b7c18e8ad50b2e16dc2da8413082216542d68aed07fe0fec1d983cd0b8600dc2e5401588b628a40dc88f080170194008800b118221f446c808111ee116c17c837b1016007c04f8315002a1714549806c813f20e440e400b80ca004446088e910fa002c47b808190122014037c31d05be008401e85c9105216dc2dc8117023216542a18aed05e62aec1d9818302f604f429a400b91b2007c22d8a290372002a032c065143e2a140378065143e020204dc3c113050206542808080cb2a140324077809220b2032c06500de004407e892912b101be00888fc80cb0044040806501ee249a032c0810022019407b897280cb020407b806f002202044de8967022a019409881cb158e15242b581a900ee2532037c081137a009c03740898a8e072c563408181120044405801f11b202044674089802223c203ec1af11d101d6013839c80cb06bc02d401180ca03dc00840658002019403a80110fc6234203ac00100ca00440dc8a0f11f201d4461802d10fe0c6401f839303b62acc28b8833084e2384012880d10220b841be8aeb026216842d28595006e001c2aa85cf05e60bc422b83fb08260ecc1e5809a80eb01041c0800100ca00440dc8a0f11f22384012880d10220b845338115030e15242a683cb079216542aa85cf07fe13c40988457000e030424e83b508260bd2008c00101f9002e22d82f9083e0db42b8833705f6002c0068a6900220fc45608a2c80db107c1b68571066e0bec005800d0022133451684fb0221015602a858080cb0004032842100d9019603a808900fa01d415f800111f2238443f8021063223ac4da85410b2a0bc41d9853f0b3e00fc0c080650822104c406881105c20df454883cb026200dc003809b8182127203ec07d00ea0226000892901f901f603a807d0002203c40980fd010303fc1a180c500520dcc52e80d10776278c4bf84b280fb000446d4077850e0292018c31505f600c417b407580ea01f403b8af10002251c49f889101020a744aa40818632167203ec0770002009c1ce80fc80eb01d4000893480ef0004468407580fa116c0008837106a2434468839306e2035c1f783f113c611ac0e180fc80db01d407e401d80fa031400e406b8ffa1232032c02309220bca02cc3710109012e17085530b3e039a022c5090a5900e61e382c4806328b4006801080570574259401586da107c17c874b05ed004e516857080030bfc009818d0001004e000801315e200ac0188015141e06fc43c403180820e5400a81e70fb900ae000801315e20dd4015823b14b20e5c43d8315149900ae000801315e204ec00f802b0fd621c402c845b117e22dc17c8039117900ae000801300ca00040098af1084200ac03a88788057004c0008af1072a02f41c985b50b3e2ccc21383090a2e116c40a8abf084216b41ba801f088a057c0258b610135004e0008a33000201ac009802b00820b840e28041008a23ea015c421027622fc45b805910e2067401581b5172100ae1ca80cc8027) (ReplayFast.packedGroup 6 0x242005c009092600540008013000a002c4738961001e251200ac01505be02ba00ac013000a26f400a81a116fe2332004c009006d00e61ca8003000a264c4a8896b065a02a201bc037018200041ca8003000a26244768049065a009c4b1839d0152252201bc0c1000a26f4019c395000601f40d08b7f11a500260048af8805700140508092802b01ac009c3c100090036474803b0e6d002e0028493013500262da8115011100160008009000a00cc45789c50012001443e40098066000400283950006002c00489c5132d002e00580090066001421081c100022714572898a80170024002803300162714249800100c625da004c00914660e540018001000a23fc00280330016124c000806311bd0026002803300d50016009881f001a0e54001800906ee00cc00588851166124c0024013803e0024009803310f5003601b881f001200dc530803300160e5400188b309260de444d85e5014e14dc21385bd00da0c3a004c01506460db400f807f083e2a94004800d077e0ee400e84ad0055008624989fd0e6d005600a8a6100410056019800b006e0e5400188fb03da02dc2498014806f0e540018033001607b403840218066002c01c8061006600841ca8003006e002a010c0330016019c0c0802103da0e5400183af06e224c401e8ac9035e04c42a4855d0ad6051c510840f089e013c23540678066019c0054061872a000c46e806711f500e600f803916a600cc005839500060ddc4cf832b084e2b641e7808100c2020c4bc4061865606041bb81af15f216f42da85750b5a08040e3806081030dc41ca800309261d4c027c1c3131d00e601983950006002c01c849311f500e61ca80330006002c46e806311f500de48c808112f100ce1ca8003006600dc01c804f006e000401980871252223a043c033000200dc43e404f810e02aa01bc09f006e013c0198395000624a4449409f809e0e5400180331159013e0438037009e02ac05a892900660b7c0578882806f0e540018033110200dc043c49300f70de45b2839a8067030c0198087072a000c04f892900f6027c1b881bd092624a400080631279027e00083950006027c4c9408780660004061831d072a000c04388fe8187031c0618395006607b405d80030192271c18e80cb019a16744a040cd872a000c48740cb80660e540f680bb00062ab4064c31d143a2312063c03306ee07b418e85c90b6a16b45a9801f072a000c4cf832b00c210d42178ad903c60f3c04640c38066027e18e808785be2b4a038c0bd0be900de055804f0066002c1ca805505be0e54001888106ee027c3e681b9141a021c18a8ad9061e0f4421e803715b601c4439403783720b5c289821d043212fc01b40c1822a0fcc57c40ab8066013c05581bb0fca222a057c455156a1732055c03310f1027e43880910009021e1ca8003108e2202027c033009e016c494888880df070c02d404f90ee00ce027803300160e54001837715aa16d406f8b071291013e019800b063a0e542e480030b6a2c1c4764033872a000c019806f0146002c18e839500aa013c4cd83970b6a0cbc0178b0700f5013e0dd80a30bda28940e9804f072215a45a9809f0236021c5a6409f809e0e442b485ed02460944008408785b22c9203dc00112b501be1ca80030066002c1ca806f10a608f4487406f8366002a019c0af0066002c429831d000223fc0118377072e165c2da840f065616b4226806104122bfa019c0331042002c462806f11c6000405588fe80df2064037403386f21e040054031804224ea00ec4e3013d004e20f8aa506460db40ae844309c210bc516400b8016004c450801d0066000403f88a2803b002c43b80138026002c018800b002627140524013810e004c005807b12c2013c4cf8945005e00745308a86811b0ae41638016810f004c005839500f602ec1b889cb128901ee009800b11cd004e009800b103e02bc1ca80b703ca22ec476883f03a211542a48629156900e600088b4800b2be42da854703a20014540400b8072002a009c39500aa004a038c43d03a6075c1058175020208da009c323061e0e445a9807b06da10bc5528013145a036c17c403980e2207c01c40718eba0afc4654039800227143ae88f0801700e4005808700e1002e1ca80550072023400580b503761f944a540b581462bba005c395047a252c1ca8471016a04ec0db823d0a26283416b82a513a62c340f5800a816b0de405a883f0a8e16d40db8001072e0c54530884112ee0dc41ce87530baa00241e78359061902d65308918811b00e405781bb0fca255a01cc87b018600e445f816b000223dc43d88bf06f20cac01e8471072a2be405a8a730122023408a854d078e188c2e78a5f07fe11f43108628807323bc00088f706f203042da85ad05ae144c195852d00722b62060c00111ee0de41cb8315061e2b6416b8513141a06e421383c70a5a10f428b8adb07f6071c2e885d30181030e1ca800311f5030622a8484806f2a6c29682c70322067c01b40af872a000a055c32b1495023e04789f0807716dc2b5803a802b0ebc00a40938002248203ec00111fd01e62a88092801f0cb4024802700f22dfc062800f00f902a65b980a880fb2dcc03e40a5800223a204fc4e10621025e00088c0811f1ce44c884828107055439b4081937216fc39b407d804e102400e406d862a)) (q (ReplayFast.packedGroup 6 0x2b9c59781dc805b00941e0806680570014012817100cd0096012802d00d900960158005004a02c40354025800a1004002802700ee012419e8319007e0dfc238802506d226541ac87a9009614fc2c9805d00fe050409f840f0f2e1de42338189009900ae015802d80be0012015c02700ee0df403482e10092114c0364027973a001200ec001006e011c02c8037003a000c0278383004e005401b8047005a06140064027806e00040228b970065007e5a9801e803b0f04009400b801600e40098033004e00740de8000804f115416f83830692173c229802b02ae028c5b380268073000c01c4013807602140094007800e241203dc007120d01e6003892a80ef001c4604075800e2462039c007122d01c6003890280db001c462406b800e21c2034c0071175019e00388be80cb001c487400b800e002a004c0070011018e003892480a7001c4424051800e220a024c0071171011e0008007000a24a40054005800e0012020c0270006055c01c4037806e0214024403587060612017c25d04c201ea007c10515c6093c2034007805e001c4128051001e00bc00380ad00b624a40e1803506de2512007c08b022a003c0e7802f0802019c0f286a3070e1d642a685cf07fe15241de878e806b003c0298888801f01040078067000e037c4a4400f822a00d402380630302003c18c8023154627ac4f685490a32100c2ca85e105e216bc1da8416808f00bc0238a7500ce01cc0034063801e00d4011831915e9011e01a806714e625442a58543001e00bc003836b037a250414e89b500ce255a007c067000e011c007403580ce00bc003836b006a018c5cd88b480c700d42ee854d0b9e0e040178401022a0ffc28b806b0a2614aa028cb6b005d00a62008028808300bc4128006806b001c56b802e8023094412e80510021001e033800680530cf40364019884201c2003c00700c60064017802911ce29d44644029800e022c03181e50052006404e85490ad600d42f2802f14ea231a01ac5e511b900a600c806303a200bc045833311de06fc20085130e762a6c3ec80b28033018c01482df070e00bc22a811500d201e4529801910ed00a616f838714ca0272003c02f000e00a403e888080530454003806311da00bc04580570166234c0f281cb0e66048401a88f4800f018c47681cb0116079401780070166100439d4007870a045403188ed03961d3c2a685cf07fa0f1c47a88e3035e15242b58a21089e0d1c0988065005e0da419a832911f623fc012804111a6001c01480ff168e02fc4f2846680cb238c20f88fb004a0b7c20780631032153c47681cb035e04c403282f5076a0ecc1c2874f1432152422c84570aba14f40cc81490aee05fc11a4065839601dc2c9406380ce019403a8881010223ec017833d022a018c5ce88fe81030194033802f14ea234a032c45500ca01a4017808114ea1d744654081805e10045c388ee80cb04540324075816200ba032c047005e02c403c887c808f2e74017c02f01020e1c0238049006629cc15f85510106004a023c081070e011c532811501020e1c5354047805e0b7c00982e100420194019402f800201d4023802f010e020422a8069006d021e03a81f1007500be01781d500e90216494800080eb01d4000408388aa27da03ac08b00ea02ec577408180ce013c0008929007101fe18c82f280cb019419c407983a201e451f407d884206741a0407b9486084c2034035811e0d5c01a4053870e1154029861080e301c45b540778a8e1d3a038cb0b16f901b61b48995084228ea035c067115901660e1805880d30e1423989f680a715444fb4035818a00d411c8483168a023c03483e100a5018e18c8381004626844f688f30a96103c0bc85a300c6111a033c00300bf019c19e805e80cf10040014063884e0252030c36b0fad006600c88e88063008c018405f8716000a029c34f0741000600080fc809f00044804049800221fa022c00111b500f6000886e807700044aa40398002257201bc001112100ce00088d0805700044a3402780022562010c00111f9007e0008866803b000449f401580022382009c00111f1003600088ea801700044864009800224ca002c8c30003002c00f8395000600141a180090002014c006805f07220c3c56c842f079e0f4401b88d2801b0004002800900160e5400188ff004e028459889928013002c00483950006231448789291255002e002800b00ea0054249807b000a002c006805f0012004c4924015800a0034005805f137a002406f8904801b001400583710686005400e8085140e06b40bc800c803b0004004890b1252249a00ac005001626f4013800900562cc402d400d839a0082005c00506860de400581ed092600340248015061e109c0414015872a001400480b9109622da006c395000a002c0f68001119e033c006400b800a0d0c00f800b0092007400a8391061e2b6421783cf07a200cc01bc60b006e02343074037803e0b2415d8016806700140058015005a232200ac005001222ec0d08b7f116d002e002800b005a0292005c097001300540028049065a00740058371003e00240e185130ea62a6c0224009802a0014024800b0012000401c40158016002400083950006003e4ad89291325002e00580090002022c1ca8003000a02e447f807711a5002e00289bd00660026004800b05be) (ReplayFast.packedGroup 4 0xc000800b000200ca001c00f02950006004800300020082001c01d00ae000c0048011000a005a000c00100120032000c2bf0012004c000801d136a15042b580030bca013a000c00701aa0002003c0090029001600382c10009005e4cf80048023001c05e400d800e0032007c38d0009001e0028b7b0012011400780070001003e0028007000607b402a800f0032267c21a839100222724217832b15b20f3c00b8a410372144c1504019800a001c00180010372144c16b8b550a5a290453e8040801f001400f8157008600f2003cb7b000b001c002400b86e227140054009938a001c00d800106e224a40054007800e002400c80651252003a00cc00700c200260018008801f0dc43eb8079000f011c4128025005201c40078007005600640138181004617940d7856d07522e340cc402b80f600a600c87e4801f00643f28019001e0142013c019001e011c0138b2300a5009e013892900c629d40234027804a001c00c804706d62c8c0188075035e17940c0856d075208cc04c8198804b00640148046800f016c4948006803301bc00c80350386011c5918062803307040e18072801f157c0234005800a003c210833d01b2001400c800f805a003c0c58004801f00b4002802500ce29d41988027005610041d3802f001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17110 : (runProg 6 (evenMask 217) (s17110,get4 s17110 0) p17110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h47 h52 h54 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u16 (R u14 Z675 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z684 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z686 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z687 14) 16) 46)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u46 (R u16 Z2439 16) 46) 47)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6062 u6 6),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1224 u8 8),(R u128 (R u108 Z2478 108) 128),Z3861⟩,⟨⟨(R Z294 u78 78),(R Z6729 u6 6),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u91 Z1426 91),Z2824,(R Z4298 u120 120)⟩,⟨⟨(R u108 Z607 108),(R Z7014 u6 6),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1773,(R u121 Z3149 121),Z4614⟩,⟨⟨Z1001,(R Z7641 u30 30),Z1001,Z1001⟩,(R u37 Z1971 37),Z3589,(R Z5488 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u27 Z1258 27) 57),(R u118 (R u116 Z2580 116) 118),(R Z3982 u8 8)⟩,⟨⟨Z380,Z6819,Z380,Z380⟩,(R Z1550 u78 78),(R u121 Z2931 121),Z4392⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7109,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R (R Z1844 u44 44) u52 52),(R Z3263 u111 111),(R Z4700 u124 124)⟩,⟨(R u116 Z1034 116),(R Z2058 u120 120),Z3644,Z5700⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6364,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1357,(R u116 Z2689 116),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R (R Z429 u10 10) u13 13),(R Z6892 u6 6),(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,(R u91 Z1591 91),(R u57 Z2952 57),(R Z4460 u124 124)⟩,⟨⟨Z898,(R Z7213 u10 10),Z898,Z898⟩,(R u116 Z1863 116),Z3352,(R (R Z4869 u8 8) u48 48)⟩,⟨(R u118 Z1140 118),(R u108 Z2158 108),Z3708,(R Z5871 u120 120)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6540,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1390 91),(R u101 Z2740 101),Z4192⟩,⟨⟨(R u27 Z528 27),(R Z6951 u6 6),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u91 Z3040 91) 121),(R Z4544 u124 124)⟩,⟨⟨Z936,(R Z7333 u13 13),Z936,Z936⟩,(R u101 Z1901 101),Z3495,Z5338⟩,⟨(R Z1195 u85 85),(R u108 Z2262 108),Z3786,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6067 u6 6),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1233,(R u121 Z2523 121),Z3866⟩,⟨⟨(R Z298 u78 78),(R Z6752 u10 10),(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1470 u13 13) u30 30),(R Z2853 u120 120),Z4312⟩,⟨⟨(R Z665 u78 78),(R Z7043 u10 10),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1801,(R u128 (R u118 Z3186 118) 128),(R Z4636 u120 120)⟩,⟨⟨(R Z1014 u52 52),Z7658,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1985 101),Z3614,(R Z5547 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6186 u10 10),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u91 Z1284 91) 121),(R Z2616 u52 52),(R Z3995 u8 8)⟩,⟨⟨Z389,(R Z6830 u30 30),Z389,Z389⟩,(R u27 Z1554 27),(R u121 Z2936 121),(R Z4408 u120 120)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z7120 u30 30),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,Z1851,(R u128 Z3306 128),(R Z4716 u120 120)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z2063 u120 120),Z3658,(R (R Z5770 u48 48) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6456,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1377 27),(R (R u116 Z2697 116) u124 124),Z4060⟩,⟨⟨Z488,(R (R Z6905 u6 6) u10 10),Z488,Z488⟩,(R u91 Z1598 91),(R u57 Z2956 57),Z4480⟩,⟨⟨Z908,(R Z7236 u10 10),Z908,Z908⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3384,Z4937⟩,⟨(R u21 Z1149 21),(R u47 Z2181 47),Z3746,(R Z5954 u6 6)⟩⟩,⟨⟨⟨Z185,Z6594,Z185,Z185⟩,(R u27 Z1397 27),(R (R u118 Z2801 118) u120 120),(R Z4244 u124 124)⟩,⟨⟨(R u91 Z548 91),(R Z6973 u6 6),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4564 u48 48)⟩,⟨⟨(R u91 Z967 91),(R (R Z7345 u13 13) u30 30),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u118 (R u101 Z1934 101) 118),Z3517,(R Z5387 u124 124)⟩,⟨Z1199,(R (R u108 Z2273 108) u124 124),Z3825,(R Z6030 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6071 u6 6),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1241,Z2551,Z3875⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z6756 u10 10),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1527,(R Z2857 u120 120),Z4332⟩,⟨⟨Z670,(R Z7056 u13 13),Z670,Z670⟩,Z1815,(R u128 Z3197 128),(R Z4652 u48 48)⟩,⟨⟨(R u116 Z1022 116),(R Z7697 u30 30),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1997 101),Z3620,Z5579⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6196 u10 10),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,(R u116 Z2626 116),(R Z4008 u8 8)⟩,⟨⟨Z398,Z6840,Z398,Z398⟩,(R u27 Z1566 27),(R u121 Z2943 121),Z4424⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7135,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u108 Z1855 108),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z4732⟩,⟨Z1132,Z2117,Z3666,(R Z5813 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6497 u30 30),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1381 91),(R u37 Z2712 37),Z4088⟩,⟨⟨(R Z507 u78 78),(R (R Z6909 u6 6) u10 10),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u128 Z1641 128),(R u121 Z2980 121),Z4506⟩,⟨⟨Z924,(R (R Z7246 u10 10) u30 30),Z924,Z924⟩,(R u101 Z1892 101),Z3390,Z5230⟩,⟨(R u21 Z1164 21),(R u108 Z2205 108),Z3755,(R Z5962 u10 10)⟩⟩,⟨⟨⟨Z190,(R Z6713 u6 6),Z190,Z190⟩,(R u27 Z1401 27),Z2806,Z4260⟩,⟨⟨Z565,(R (R Z6983 u6 6) u30 30),Z565,Z565⟩,(R Z1734 u38 38),(R u57 Z3116 57),(R Z4580 u124 124)⟩,⟨⟨(R u91 Z977 91),(R Z7512 u30 30),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u118 (R u101 Z1941 101) 118),Z3525,Z5417⟩,⟨Z1205,(R u101 Z2322 101),Z3833,(R (R Z6040 u6 6) u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6095 u6 6),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1251 u120 120),(R u118 (R u116 Z2568 116) 118),Z3882⟩,⟨⟨Z347,(R Z6795 u30 30),Z347,Z347⟩,Z1539,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4372⟩,⟨⟨(R u47 Z744 47),Z7085,(R u47 Z744 47),(R u47 Z744 47)⟩,Z1822,(R Z3233 u64 64),(R Z4684 u124 124)⟩,⟨⟨Z1029,Z7746,Z1029,Z1029⟩,(R (R Z2034 u8 8) u38 38),Z3637,Z5670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6225 u10 10),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1350,Z2646,(R (R Z4024 u8 8) u48 48)⟩,⟨⟨(R Z403 u80 80),(R Z6887 u6 6),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u91 Z1584 91),(R u57 Z2948 57),(R Z4444 u48 48)⟩,⟨⟨(R Z878 u85 85),(R (R Z7204 u10 10) u30 30),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u108 Z1859 108),Z3337,(R (R Z4792 u8 8) u48 48)⟩,⟨(R u118 Z1136 118),(R u108 Z2145 108),Z3691,(R Z5829 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z6504 u30 30),Z161,Z161⟩,(R u91 Z1385 91),(R u37 (R u21 Z2720 21) 37),(R Z4108 u120 120)⟩,⟨⟨(R Z511 u78 78),(R (R Z6923 u6 6) u13 13),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u128 Z1650 128),(R u57 (R u27 Z3012 27) 57),Z4524⟩,⟨⟨Z932,(R Z7257 u10 10),Z932,Z932⟩,(R u101 Z1896 101),Z3439,Z5316⟩,⟨Z1183,(R u108 Z2254 108),Z3775,Z5990⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6720 u6 6) u30 30),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1421 91),Z2811,Z4276⟩,⟨⟨(R u108 Z595 108),(R Z6993 u6 6),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1760,(R u121 Z3137 121),Z4600⟩,⟨⟨Z989,Z7529,Z989,Z989⟩,(R u37 Z1961 37),Z3564,(R Z5466 u48 48)⟩,⟨Z1212,(R u47 Z2401 47),Z3854,(R Z6048 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6064 u6 6),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1228,(R u57 Z2490 57),Z3862⟩,⟨⟨(R Z295 u78 78),(R Z6731 u10 10),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u91 Z1428 91),Z2829,(R Z4300 u120 120)⟩,⟨⟨(R u108 Z611 108),(R Z7039 u10 10),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1786,Z3155,Z4616⟩,⟨⟨Z1003,Z7643,Z1003,Z1003⟩,(R u47 (R u37 Z1972 37) 47),Z3591,Z5508⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6170 u10 10) u13 13),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u116 Z2583 116),(R Z3983 u8 8)⟩,⟨⟨Z382,Z6820,Z382,Z382⟩,(R Z1551 u78 78),(R u121 Z2932 121),(R Z4395 u48 48)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7110,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u108 Z1846 108),(R u128 Z3293 128),Z4704⟩,⟨(R u116 Z1035 116),(R Z2060 u120 120),Z3645,(R Z5703 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6370,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1358,(R (R (R u116 Z2694 116) u120 120) u124 124),(R Z4044 u8 8)⟩,⟨⟨(R u65 Z434 65),(R Z6893 u6 6),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1592 91),(R u57 Z2953 57),Z4464⟩,⟨⟨Z901,(R (R Z7227 u10 10) u30 30),Z901,Z901⟩,(R u116 (R u108 Z1864 108) 116),Z3353,(R (R Z4887 u8 8) u48 48)⟩,⟨(R u118 Z1141 118),(R u108 Z2159 108),Z3718,(R Z5872 u124 124)⟩⟩,⟨⟨⟨Z172,Z6564,Z172,Z172⟩,(R u91 Z1391 91),(R u118 Z2797 118),Z4216⟩,⟨⟨(R u27 Z531 27),(R Z6957 u6 6),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 (R u91 Z3041 91) 121),Z4548⟩,⟨⟨(R u27 Z945 27),(R Z7341 u13 13),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1903 101),Z3509,Z5354⟩,⟨(R Z1196 u85 85),(R u108 Z2264 108),Z3787,Z6000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6068 u6 6),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1235,(R u121 Z2529 121),Z3868⟩,⟨⟨Z300,(R (R Z6753 u10 10) u30 30),Z300,Z300⟩,Z1483,(R Z2854 u120 120),Z4314⟩,⟨⟨(R Z666 u78 78),(R Z7044 u10 10),(R Z666 u78 78),(R Z666 u78 78)⟩,Z1812,(R u128 Z3188 128),(R Z4640 u124 124)⟩,⟨⟨Z1016,(R Z7688 u30 30),Z1016,Z1016⟩,(R u101 Z1987 101),Z3616,Z5550⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6188 u10 10),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1293 91) 121),(R Z2619 u52 52),(R Z3996 u8 8)⟩,⟨⟨Z391,(R Z6831 u30 30),Z391,Z391⟩,(R u27 Z1558 27),(R u121 Z2939 121),(R Z4412 u124 124)⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z7126 u30 30),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,(R u116 (R u108 Z1852 108) 116),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z4720 u120 120)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u57 Z2067 57),Z3660,(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6485,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1378 91),(R (R (R u116 Z2698 116) u120 120) u124 124),Z4076⟩,⟨⟨Z499,(R (R (R Z6906 u6 6) u10 10) u30 30),Z499,Z499⟩,Z1606,(R u121 Z2977 121),Z4492⟩,⟨⟨Z918,(R (R Z7238 u10 10) u30 30),Z918,Z918⟩,(R u101 Z1889 101),Z3385,Z4939⟩,⟨(R u21 Z1151 21),(R u47 Z2188 47),Z3750,(R Z5955 u6 6)⟩⟩,⟨⟨⟨Z186,Z6596,Z186,Z186⟩,(R u27 Z1398 27),(R (R u118 Z2802 118) u120 120),Z4254⟩,⟨⟨(R u91 Z550 91),(R Z6974 u6 6),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1712,Z3105,Z4568⟩,⟨⟨(R u91 Z970 91),(R (R Z7351 u13 13) u30 30),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1935 101),Z3519,Z5388⟩,⟨(R Z1200 u85 85),(R (R u108 Z2274 108) u124 124),Z3829,(R Z6032 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6072 u6 6),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1244,Z2561,Z3876⟩,⟨⟨(R Z326 u5 5),(R Z6762 u10 10),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1528,Z2869,Z4336⟩,⟨⟨Z724,(R (R Z7057 u13 13) u30 30),Z724,Z724⟩,Z1817,(R u128 (R u118 Z3199 118) 128),(R (R Z4664 u48 48) u124 124)⟩,⟨⟨(R u116 Z1025 116),(R Z7703 u30 30),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z2000 101),Z3632,(R Z5584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6198 u10 10),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1329 u30 30),(R u116 Z2627 116),(R Z4012 u8 8)⟩,⟨⟨(R Z400 u80 80),Z6846,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u27 Z1571 27),(R u121 Z2945 121),Z4428⟩,⟨⟨(R u65 Z859 65),Z7150,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u116 Z1856 116),Z3317,(R Z4770 u8 8)⟩,⟨Z1133,(R u46 Z2122 46),Z3670,(R Z5814 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6498 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1382 91),(R u37 Z2714 37),Z4092⟩,⟨⟨(R Z508 u78 78),(R (R Z6915 u6 6) u10 10),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1643,(R u121 Z2981 121),Z4508⟩,⟨⟨Z927,(R Z7248 u10 10),Z927,Z927⟩,(R u101 Z1893 101),Z3403,(R Z5231 u120 120)⟩,⟨Z1180,Z2211,Z3756,Z5973⟩⟩,⟨⟨⟨Z191,(R (R Z6714 u6 6) u10 10),Z191,Z191⟩,(R u27 Z1402 27),Z2807,Z4264⟩,⟨⟨(R u16 Z582 16),(R (R Z6984 u6 6) u30 30),(R u16 Z582 16),(R u16 Z582 16)⟩,(R Z1735 u38 38),(R u57 Z3118 57),Z4584⟩,⟨⟨(R u91 Z979 91),(R Z7513 u30 30),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1958,Z3545,(R Z5436 u48 48)⟩,⟨Z1206,(R (R Z2325 u110 110) u111 111),Z3835,(R Z6045 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6102 u10 10),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1252 u120 120),(R u118 Z2574 118),Z3883⟩,⟨⟨Z348,Z6796,Z348,Z348⟩,Z1544,(R u57 Z2926 57),Z4376⟩,⟨⟨Z761,Z7093,Z761,Z761⟩,Z1825,(R u128 Z3239 128),Z4688⟩,⟨⟨(R u116 Z1030 116),Z7774,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3639,(R Z5676 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6248 u13 13),Z88,Z88⟩,Z1354,(R u116 Z2676 116),(R Z4028 u8 8)⟩,⟨⟨(R Z404 u80 80),(R Z6889 u6 6),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u91 Z1585 91),(R u57 Z2949 57),Z4448⟩,⟨⟨Z883,(R Z7205 u10 10),Z883,Z883⟩,(R u116 Z1860 116),Z3339,(R (R Z4819 u8 8) u48 48)⟩,⟨(R u118 Z1137 118),(R u108 Z2147 108),Z3692,(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6534,(R Z163 u8 8),(R Z163 u8 8)⟩,(R u91 Z1387 91),(R u118 (R u101 Z2729 101) 118),(R Z4112 u124 124)⟩,⟨⟨Z512,(R (R Z6924 u6 6) u13 13),Z512,Z512⟩,(R Z1653 u80 80),(R u57 (R u27 Z3014 27) 57),Z4532⟩,⟨⟨Z933,(R Z7263 u10 10),Z933,Z933⟩,(R u101 Z1897 101),Z3488,Z5318⟩,⟨Z1184,(R u108 Z2256 108),Z3776,Z5992⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6721 u6 6),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1422 91),Z2813,Z4280⟩,⟨⟨(R u108 Z600 108),(R Z6999 u6 6),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1761,(R u121 Z3138 121),Z4604⟩,⟨⟨Z992,(R Z7633 u30 30),Z992,Z992⟩,(R u37 Z1962 37),Z3572,Z5476⟩,⟨Z1214,(R (R u47 (R Z2403 u45 45) 47) u48 48),Z3858,(R Z6054 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6065 u6 6),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1230,(R u57 Z2493 57),Z3863⟩,⟨⟨Z296,Z6738,Z296,Z296⟩,(R Z1446 u124 124),Z2832,(R Z4304 u124 124)⟩,⟨⟨(R Z612 u80 80),(R Z7041 u10 10),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1787,Z3158,Z4620⟩,⟨⟨Z1010,Z7644,Z1010,Z1010⟩,(R u47 (R u37 Z1973 37) 47),Z3596,Z5530⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6178 u10 10),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1269 27) 57),(R u118 Z2586 118),(R Z3988 u8 8)⟩,⟨⟨Z383,Z6827,Z383,Z383⟩,(R Z1552 u78 78),(R u121 Z2933 121),Z4404⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7118 u30 30),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u116 Z1847 116),(R u128 Z3294 128),Z4708⟩,⟨Z1036,(R Z2061 u120 120),Z3647,(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6449 u30 30),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1363 27),(R (R (R u116 Z2695 116) u120 120) u124 124),(R Z4048 u8 8)⟩,⟨⟨(R u65 Z437 65),(R Z6899 u6 6),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1596 91),(R u57 Z2954 57),Z4472⟩,⟨⟨Z904,(R Z7228 u10 10),Z904,Z904⟩,(R u37 Z1880 37),Z3359,(R Z4896 u8 8)⟩,⟨(R Z1142 u85 85),(R Z2168 u110 110),Z3742,Z5923⟩⟩,⟨⟨⟨Z175,Z6570,Z175,Z175⟩,(R u91 Z1393 91),(R u118 Z2798 118),Z4220⟩,⟨⟨(R u91 Z544 91),(R (R Z6971 u6 6) u30 30),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3073 u44 44) u52 52) u64 64),Z4556⟩,⟨⟨(R u27 Z954 27),(R (R Z7343 u13 13) u30 30),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1904 101),Z3510,Z5361⟩,⟨(R Z1197 u85 85),(R u108 Z2267 108),Z3823,Z6021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6069 u6 6),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1238,Z2537,Z3873⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z6754 u10 10),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R Z1494 u85 85),(R Z2855 u120 120),Z4316⟩,⟨⟨(R Z668 u78 78),(R Z7045 u10 10),(R Z668 u78 78),(R Z668 u78 78)⟩,Z1813,(R u118 Z3193 118),Z4644⟩,⟨⟨Z1018,(R Z7689 u30 30),Z1018,Z1018⟩,(R u101 Z1988 101),Z3617,(R Z5556 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6190 u10 10) u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 Z2621 116),(R Z4000 u8 8)⟩,⟨⟨Z392,(R Z6837 u30 30),Z392,Z392⟩,(R u27 Z1560 27),(R u121 Z2940 121),Z4416⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z7128,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,(R u108 Z1853 108),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R Z4724 u124 124)⟩,⟨Z1095,(R u121 Z2102 121),Z3661,(R (R Z5811 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6494 u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1379 91),(R (R (R u116 Z2699 116) u120 120) u124 124),Z4080⟩,⟨⟨Z501,(R (R Z6907 u6 6) u10 10),Z501,Z501⟩,(R (R Z1628 u30 30) u64 64),(R u121 Z2978 121),Z4496⟩,⟨⟨Z920,(R (R Z7239 u10 10) u30 30),Z920,Z920⟩,(R u101 Z1890 101),Z3386,Z5208⟩,⟨(R u21 Z1152 21),(R Z2194 u44 44),Z3752,(R Z5956 u6 6)⟩⟩,⟨⟨⟨Z188,Z6621,Z188,Z188⟩,(R u27 Z1399 27),(R (R u118 Z2803 118) u120 120),Z4256⟩,⟨⟨(R u91 Z557 91),(R Z6980 u6 6),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1726,(R u57 Z3106 57),Z4572⟩,⟨⟨(R u91 Z971 91),(R Z7353 u13 13),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u118 (R u101 Z1937 101) 118),Z3521,Z5389⟩,⟨Z1201,(R (R u108 Z2275 108) u124 124),Z3830,(R (R Z6034 u6 6) u10 10)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6093 u6 6),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1249 u120 120),(R (R Z2562 u52 52) u54 54),Z3880⟩,⟨⟨Z331,(R (R Z6768 u13 13) u30 30),Z331,Z331⟩,Z1535,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4348⟩,⟨⟨(R u47 (R u16 Z733 16) 47),Z7083,(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,Z1818,(R u118 Z3202 118),(R Z4668 u48 48)⟩,⟨⟨Z1026,(R Z7710 u30 30),Z1026,Z1026⟩,Z2011,Z3633,Z5586⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6202 u10 10),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1330 u10 10) u30 30),(R u116 Z2630 116),(R Z4016 u8 8)⟩,⟨⟨(R Z401 u80 80),Z6854,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u27 Z1572 27),Z2946,Z4432⟩,⟨⟨(R u65 Z866 65),(R (R Z7180 u10 10) u13 13),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1857,Z3319,(R Z4774 u8 8)⟩,⟨(R u118 Z1134 118),(R u46 Z2134 46),Z3689,(R Z5815 u124 124)⟩⟩,⟨⟨⟨Z139,(R Z6499 u30 30),Z139,Z139⟩,(R u91 Z1383 91),(R u37 (R u21 Z2716 21) 37),Z4100⟩,⟨⟨Z509,(R (R (R Z6921 u6 6) u13 13) u30 30),Z509,Z509⟩,(R u128 Z1645 128),(R u121 Z2982 121),Z4516⟩,⟨⟨Z929,(R Z7249 u10 10),Z929,Z929⟩,(R u101 Z1894 101),Z3408,Z5234⟩,⟨Z1181,(R Z2222 u111 111),Z3757,Z5975⟩⟩,⟨⟨⟨Z192,(R Z6717 u6 6),Z192,Z192⟩,(R u27 Z1403 27),Z2808,Z4268⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z6990 u6 6) u30 30),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R Z1737 u38 38),(R u121 Z3132 121),Z4588⟩,⟨⟨(R u91 Z980 91),(R Z7514 u30 30),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1959 37),Z3550,Z5445⟩,⟨Z1208,(R u46 (R u14 Z2348 14) 46),Z3839,(R Z6046 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6106 u13 13),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1253 u120 120),(R u118 (R u116 Z2578 116) 118),Z3886⟩,⟨⟨Z349,Z6804,Z349,Z349⟩,Z1548,(R u57 Z2929 57),Z4380⟩,⟨⟨Z764,(R Z7107 u30 30),Z764,Z764⟩,Z1831,(R u128 Z3241 128),Z4692⟩,⟨(R u116 Z1031 116),(R (R (R Z2037 u8 8) u38 38) u48 48),Z3641,(R Z5677 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6250 u13 13) u30 30),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1355,(R u116 Z2677 116),(R Z4032 u8 8)⟩,⟨⟨(R Z405 u80 80),(R (R Z6890 u6 6) u30 30),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u91 Z1586 91),(R u57 Z2950 57),Z4452⟩,⟨⟨Z887,(R Z7206 u10 10),Z887,Z887⟩,(R u116 (R u108 Z1861 108) 116),Z3341,(R (R Z4822 u8 8) u120 120)⟩,⟨Z1138,Z2152,Z3694,Z5868⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6536,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u91 Z1388 91),(R u118 (R u101 Z2732 101) 118),Z4116⟩,⟨⟨(R u27 Z518 27),(R Z6949 u6 6),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1659,(R u57 (R u27 Z3015 27) 57),Z4536⟩,⟨⟨Z934,(R Z7270 u10 10),Z934,Z934⟩,(R u101 Z1898 101),Z3489,(R Z5320 u48 48)⟩,⟨Z1193,(R u108 Z2258 108),Z3780,Z5994⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6722 u6 6),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1423 91),Z2815,Z4284⟩,⟨⟨Z605,(R Z7001 u6 6),Z605,Z605⟩,Z1763,(R u121 Z3143 121),(R Z4608 u120 120)⟩,⟨⟨Z995,(R Z7634 u30 30),Z995,Z995⟩,(R u47 (R u37 Z1969 37) 47),Z3574,(R Z5478 u124 124)⟩,⟨Z1216,(R (R u47 (R Z2404 u45 45) 47) u48 48),Z3859,(R (R Z6058 u6 6) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6066 u6 6),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1232,(R u121 Z2516 121),Z3864⟩,⟨⟨(R Z297 u78 78),(R Z6750 u10 10),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1447,Z2850,Z4308⟩,⟨⟨Z656,(R (R Z7042 u10 10) u30 30),Z656,Z656⟩,Z1788,(R (R (R Z3180 u30 30) u54 54) u64 64),Z4632⟩,⟨⟨(R Z1011 u52 52),Z7650,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u37 Z1974 37),Z3613,Z5546⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6180 u10 10),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 (R u27 Z1270 27) 57),Z2594,(R Z3992 u8 8)⟩,⟨⟨Z385,(R Z6829 u30 30),Z385,Z385⟩,Z1553,(R u121 Z2935 121),(R Z4406 u120 120)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7119 u30 30),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1848,(R u128 Z3300 128),(R (R Z4712 u120 120) u124 124)⟩,⟨(R u21 Z1044 21),(R Z2062 u120 120),Z3656,Z5707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6450 u30 30),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1372 27),(R (R u116 Z2696 116) u120 120),Z4056⟩,⟨⟨Z455,(R (R Z6903 u6 6) u10 10),Z455,Z455⟩,(R u91 Z1597 91),(R u57 Z2955 57),Z4476⟩,⟨⟨Z906,(R Z7230 u10 10),Z906,Z906⟩,(R u37 Z1883 37),Z3382,(R (R Z4901 u8 8) u124 124)⟩,⟨Z1148,Z2170,Z3743,(R Z5953 u6 6)⟩⟩,⟨⟨⟨Z184,Z6572,Z184,Z184⟩,(R u27 Z1395 27),(R (R u118 Z2800 118) u120 120),Z4224⟩,⟨⟨(R u91 Z546 91),(R Z6972 u6 6),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z3076 u44 44) u52 52),Z4560⟩,⟨⟨(R u91 Z964 91),(R (R Z7344 u13 13) u30 30),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1932 101),Z3512,Z5385⟩,⟨(R Z1198 u85 85),(R (R u108 Z2270 108) u124 124),Z3824,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6070 u6 6),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1239,Z2541,Z3874⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6755 u10 10),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R Z1495 u85 85),(R Z2856 u120 120),Z4328⟩,⟨⟨(R Z669 u78 78),(R Z7051 u10 10),(R Z669 u78 78),(R Z669 u78 78)⟩,Z1814,(R u128 (R u118 Z3195 118) 128),Z4648⟩,⟨⟨(R u116 Z1019 116),(R Z7695 u30 30),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1996 101),Z3619,(R (R Z5568 u48 48) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6194 u10 10),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u116 Z2623 116),(R Z4004 u8 8)⟩,⟨⟨Z395,Z6839,Z395,Z395⟩,(R u27 Z1564 27),(R u121 Z2941 121),Z4420⟩,⟨⟨Z830,Z7129,Z830,Z830⟩,(R u116 Z1854 116),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z4730⟩,⟨(R u21 Z1096 21),Z2112,Z3663,(R Z5812 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6496 u30 30),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1380 91),Z2700,Z4084⟩,⟨⟨(R Z506 u78 78),(R (R Z6908 u6 6) u10 10),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u128 Z1636 128),(R u121 Z2979 121),(R Z4504 u124 124)⟩,⟨⟨Z922,(R (R Z7240 u10 10) u30 30),Z922,Z922⟩,(R u101 Z1891 101),Z3388,Z5225⟩,⟨Z1158,(R u108 Z2198 108),Z3754,Z5958⟩⟩,⟨⟨⟨Z189,Z6624,Z189,Z189⟩,(R u27 Z1400 27),(R (R u118 Z2805 118) u120 120),Z4258⟩,⟨⟨Z560,(R (R Z6982 u6 6) u30 30),Z560,Z560⟩,(R Z1733 u38 38),(R u57 Z3112 57),(R Z4576 u120 120)⟩,⟨⟨(R u91 Z973 91),Z7510,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1938 101),Z3524,Z5410⟩,⟨Z1202,(R u101 Z2320 101),Z3832,(R (R Z6038 u6 6) u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6094 u6 6),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1250 u120 120),(R (R Z2563 u52 52) u54 54),Z3881⟩,⟨⟨Z334,(R Z6769 u13 13),Z334,Z334⟩,Z1537,(R (R Z2884 u52 52) u64 64),(R Z4354 u120 120)⟩,⟨⟨(R u47 Z742 47),(R Z7084 u30 30),(R u47 Z742 47),(R u47 Z742 47)⟩,Z1819,Z3211,(R Z4680 u120 120)⟩,⟨⟨(R u116 Z1028 116),Z7739,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R (R Z2033 u8 8) u38 38) u48 48),Z3635,(R Z5610 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6204 u10 10),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1345,Z2632,(R (R Z4022 u8 8) u48 48)⟩,⟨⟨Z402,(R (R Z6884 u6 6) u10 10),Z402,Z402⟩,(R u91 Z1580 91),(R u57 Z2947 57),Z4436⟩,⟨⟨(R u65 Z872 65),(R Z7203 u10 10),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u116 (R u108 Z1858 108) 116),Z3326,(R Z4789 u8 8)⟩,⟨Z1135,(R (R Z2141 u10 10) u44 44),Z3690,Z5816⟩⟩,⟨⟨⟨Z141,(R Z6502 u30 30),Z141,Z141⟩,(R u91 Z1384 91),(R u37 (R u21 Z2719 21) 37),Z4104⟩,⟨⟨(R Z510 u78 78),(R (R Z6922 u6 6) u13 13),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u128 Z1647 128),(R u57 (R u27 Z3003 27) 57),Z4520⟩,⟨⟨Z931,(R Z7255 u10 10),Z931,Z931⟩,(R u101 Z1895 101),Z3437,Z5237⟩,⟨Z1182,(R u108 Z2250 108),Z3763,(R Z5986 u30 30)⟩⟩,⟨⟨⟨Z193,(R Z6719 u6 6),Z193,Z193⟩,(R u27 Z1404 27),Z2810,Z4272⟩,⟨⟨Z593,(R Z6992 u6 6),Z593,Z593⟩,Z1759,(R u121 Z3136 121),(R Z4596 u48 48)⟩,⟨⟨(R u91 Z982 91),Z7522,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u47 (R u37 Z1960 37) 47),Z3563,Z5452⟩,⟨Z1210,(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),Z3840,(R Z6047 u6 6)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6130,Z35,Z35⟩,Z1254,(R u118 (R u116 Z2579 116) 118),(R Z3976 u8 8)⟩,⟨⟨Z352,(R Z6818 u30 30),Z352,Z352⟩,(R Z1549 u78 78),(R u121 Z2930 121),Z4384⟩,⟨⟨(R Z771 u80 80),Z7108,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1842 u44 44) u52 52),(R u128 Z3246 128),(R Z4696 u120 120)⟩,⟨(R u116 Z1033 116),Z2055,Z3642,Z5678⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6358 u30 30),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1356,(R u116 Z2683 116),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z406,(R Z6891 u6 6),Z406,Z406⟩,(R u91 Z1590 91),(R u57 Z2951 57),(R Z4456 u120 120)⟩,⟨⟨Z896,(R Z7207 u10 10),Z896,Z896⟩,(R u108 Z1862 108),Z3351,(R (R Z4864 u8 8) u120 120)⟩,⟨(R u118 Z1139 118),(R u108 Z2157 108),Z3696,(R (R Z5869 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6538,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1389 91),(R u118 (R u101 Z2734 101) 118),Z4120⟩,⟨⟨(R u27 Z522 27),(R Z6950 u6 6),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u91 Z3038 91) 121),(R Z4540 u120 120)⟩,⟨⟨Z935,(R (R Z7332 u13 13) u30 30),Z935,Z935⟩,(R u101 Z1899 101),Z3491,Z5331⟩,⟨Z1194,(R u108 Z2260 108),Z3784,Z5996⟩⟩,⟨⟨⟨Z285,(R Z6723 u6 6),Z285,Z285⟩,(R u91 Z1425 91),Z2817,Z4296⟩,⟨⟨(R u108 Z606 108),(R Z7007 u6 6),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1765,(R u121 Z3144 121),(R Z4612 u124 124)⟩,⟨⟨Z1000,(R Z7635 u30 30),Z1000,Z1000⟩,(R u37 Z1970 37),Z3579,Z5480⟩,⟨Z1219,(R (R u47 (R Z2406 u45 45) 47) u48 48),Z3860,(R (R Z6060 u6 6) u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17110 ok17110)
