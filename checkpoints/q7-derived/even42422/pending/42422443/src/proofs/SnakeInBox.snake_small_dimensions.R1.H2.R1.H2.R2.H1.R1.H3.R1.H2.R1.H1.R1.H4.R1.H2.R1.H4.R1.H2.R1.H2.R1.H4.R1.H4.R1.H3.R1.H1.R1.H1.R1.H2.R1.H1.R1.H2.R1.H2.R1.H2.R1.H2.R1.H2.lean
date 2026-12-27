import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s21918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495806578716) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 9371954901322555981888) (lf 59926672416805) (lf 59926672416805)) (node (lf 8043744303020015894674) (lf 8191147090228696973344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224768237)) (node (node (lf 9961593105864873598982) (lf 1144030866671910996) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 434227) (lf 15838576691) (lf 434227) (lf 434227)) (node (lf 1843297) (lf 1071986461069115460) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856)) (node (node (lf 2214830093) (lf 123156845821996) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 130849266237448) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 132507057873125) (lf 3309873)) (node (node (lf 106113677893785) (lf 7084333436405832597532) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 720654010402734094) (lf 70922862469153) (lf 70922862469153)) (lf 1859763) (lf 3260781))) (node (node (node (lf 1597587) (lf 878296496611885096) (lf 1597587) (lf 1597587)) (node (lf 129754989961356) (lf 9372063014101892137072) (lf 129754989961356) (lf 129754989961356)) (node (lf 16711868629) (lf 122056528871456) (lf 16711868629) (lf 16711868629)) (lf 115457138711704186634616894)) (node (node (lf 46731190542357) (lf 1135039060579942512) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163571348) (lf 1062926485121237000) (lf 846777897163571348) (lf 846777897163571348)) (lf 6913040483) (lf 3260681)) (node (node (lf 4093878293) (lf 131953878499386) (lf 4093878293) (lf 4093878293)) (node (lf 68723570745373) (lf 6936642381429482881036) (lf 68723570745373) (lf 68723570745373)) (lf 62129856897071) (lf 3440961)) (node (node (lf 55528894341157) (lf 8412724190796216795166) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 9530015758) (lf 141300197695665) (lf 141300197695665)) (lf 16712114389) (lf 3424633))) (node (node (node (lf 1006706695) (lf 1116999921515298860) (lf 1006706695) (lf 1006706695)) (node (lf 1071953480082833550) (lf 9530433550) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967070931) (lf 15838576676) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 7822230220957885309074) (lf 102265050841116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 999880487445102600) (lf 1564839) (lf 1564839)) (lf 1892455) (lf 3277077)) (node (node (lf 4228112399) (lf 138553766936676) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971885) (lf 96766418878476) (lf 139100905971885) (lf 139100905971885)) (lf 1974385) (lf 3260747)) (node (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 8707583860102396117012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2039929) (lf 10604339230))) (node (node (node (lf 1155085) (lf 878307492936286266) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 1466404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825498701855) (lf 1153024867290349628) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002337)) (node (node (lf 10330428900450345598996) (lf 95668786282536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 122052099211272) (lf 12953526453) (lf 12953526453)) (lf 16040960235) (lf 3178789)) (node (node (lf 53328528793625) (lf 9371720692151699734552) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 8707863078881247084556) (lf 12953575599) (lf 12953575599)) (lf 17248952497) (lf 3318163)) (node (node (lf 1342130966965370924) (lf 8855301941074556616748) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1941709) (lf 1062930883168206868) (lf 1941709) (lf 1941709)) (lf 16980598971) (lf 15033983072)))) (node (node (node (node (lf 286727) (lf 963877533110681628) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 9298276011418640646208) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704818709) (lf 846764695573987360) (lf 5704818709) (lf 5704818709)) (lf 141304224719037)) (node (node (lf 95668115988618) (lf 1026943873429831776) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482931) (lf 15972810803) (lf 1482931) (lf 1482931)) (node (lf 8657838113) (lf 15972810822) (lf 8657838113) (lf 8657838113)) (lf 3162371)) (node (node (lf 4093878293) (lf 139649520484396) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 130849266253832) (lf 35738222026805) (lf 35738222026805)) (lf 139104127639725) (lf 3522869)) (node (node (lf 1008894837821505688) (lf 7084387479601361141788) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268019740704) (lf 792711602964299790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8389599349) (lf 3285391))) (node (node (node (lf 872488965) (lf 1026927928699289640) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 12013060104) (lf 7449485359) (lf 7449485359)) (node (lf 1761433) (lf 11811553316) (lf 1761433) (lf 1761433)) (lf 9445881521099734106334)) (node (node (lf 83418980732527781374738436) (lf 1144052856904466556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675319574676) (lf 846754799297871880) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15504007331) (lf 3195149)) (node (node (lf 103914654638221) (lf 123158187999296) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 6493974566855176880140) (lf 139101174472891) (lf 139101174472891)) (lf 69826438291503) (lf 3195205)) (node (node (lf 1368103) (lf 8486276985408123666472) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 9530032142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980549813) (lf 3539321))) (node (node (node (lf 4764852231) (lf 1008913530592428078) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 81368558493716) (lf 1450033) (lf 1450033)) (node (lf 6510256157) (lf 103365904662576) (lf 6510256157) (lf 6510256157)) (lf 70926889590897)) (node (node (lf 1677910035) (lf 136349911810076) (lf 1677910035) (lf 1677910035)) (node (lf 2023591) (lf 1153002877057400840) (lf 2023591) (lf 2023591)) (lf 135255904018658) (lf 3522841)) (node (node (lf 105014166282383) (lf 139654083887216) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298010295745849426076) (lf 103363488743436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 70926084186161) (lf 3408215)) (node (node (lf 31339370061833) (lf 8855446054063609479208) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736550504384708614) (lf 9932406804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1693423836756623416) (lf 11543863340))) (node (node (node (lf 1206988891270258692) (lf 954870336271843392) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783081) (lf 12013928496) (lf 106114751783081) (lf 106114751783081)) (node (lf 123710025195679) (lf 130854501072956) (lf 123710025195679) (lf 123710025195679)) (lf 141304358904033)) (node (node (lf 10805780629) (lf 117659019165736) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 96761587040264) (lf 12953526441) (lf 12953526441)) (lf 1126030764565946594) (lf 3375401)) (node (node (lf 53330676293661) (lf 9150620972045170425880) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 5903624714399380570126) (lf 12819325087) (lf 12819325087)) (lf 111830139851395718072385586) (lf 3514795)) (node (node (lf 3288703013) (lf 9371954890327439704108) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1153002877057810452) (lf 7449731143) (lf 7449731143)) (lf 16846250171) (lf 16644595832)))) (node (node (node (node (lf 548899) (lf 1080971123422527516) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 8855473106447699329120) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 10737975328) (lf 1761367) (lf 1761367)) (lf 9445872513900345131196)) (node (node (lf 172051) (lf 1135030264486920288) (lf 172051) (lf 172051)) (node (lf 1482805) (lf 17181892736) (lf 1482805) (lf 1482805)) (node (lf 15101321377) (lf 130856782774366) (lf 15101321377) (lf 15101321377)) (lf 3318163)) (node (node (lf 499741) (lf 138550143057966) (lf 499741) (lf 499741)) (node (lf 68723570860085) (lf 1153043558988234760) (lf 68723570860085) (lf 68723570860085)) (lf 9298240007368016167116) (lf 3506487)) (node (node (lf 1008911880453062808) (lf 9371810766343270563868) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744817) (lf 9529753614) (lf 141300197744817) (lf 141300197744817)) (lf 8389566565) (lf 3457393))) (node (node (node (lf 1409392645) (lf 878304193461829676) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 130853897093128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2040021) (lf 4698177572) (lf 2040021) (lf 2040021)) (lf 9408965512754617893054)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515699) (lf 1062927584632881160) (lf 1515699) (lf 1515699)) (lf 64328745918533) (lf 3326221)) (node (node (lf 103364831715468) (lf 139650862661696) (lf 103364831715468) (lf 103364831715468)) (node (lf 139100906021021) (lf 87970325725196) (lf 139100906021021) (lf 139100906021021)) (lf 132507192058031) (lf 3342661)) (node (node (lf 11745435815) (lf 8855220874082240544808) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 129751902421006) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 991351) (lf 3539325))) (node (node (node (lf 9740061028098481635332) (lf 837768491234181172) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 9933086740) (lf 62126769446959) (lf 62126769446959)) (node (lf 191321466372124) (lf 11811733552) (lf 191321466372124) (lf 191321466372124)) (lf 70926889525313)) (node (node (lf 10671562903) (lf 95668115193886) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 87965493886984) (lf 3825639449) (lf 3825639449)) (lf 1108016365720846502) (lf 3277083)) (node (node (lf 122608365592719) (lf 6198808653873847435288) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 1062926485121695756) (lf 8523358271) (lf 8523358271)) (lf 16175194349) (lf 3195229)) (node (node (lf 11812544678) (lf 8855464068462118993960) (lf 11812544678) (lf 11812544678)) (node (lf 181426532761666) (lf 96766955749396) (lf 181426532761666) (lf 181426532761666)) (lf 2056315) (lf 13087703092))) (node (node (node (lf 918828891447050372) (lf 1035935129564659776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833321) (lf 135802303053884) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245099679) (lf 140746078863428) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751841)) (node (node (lf 3959676957) (lf 131952670539816) (lf 3959676957) (lf 3959676957)) (node (lf 16711622825) (lf 1071953475719790600) (lf 16711622825) (lf 16711622825)) (lf 68727060930661) (lf 3244331)) (node (node (lf 87046201075363972919820312) (lf 8855148809891132719132) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325151) (lf 8191020979543525720078) (lf 17114325151) (lf 17114325151)) (lf 2007251) (lf 3457381)) (node (node (lf 4094009381) (lf 9371954891426951331886) (lf 4094009381) (lf 4094009381)) (node (lf 7449731087) (lf 129752305074196) (lf 7449731087) (lf 7449731087)) (lf 70926889607277) (lf 878287699444989976)))) (node (node (node (node (lf 1597573) (lf 878300893987373086) (lf 1597573) (lf 1597573)) (node (lf 103365905588364) (lf 9298276029010826690656) (lf 103365905588364) (lf 103365905588364)) (node (lf 14967038103) (lf 999887084515278880) (lf 14967038103) (lf 14967038103)) (lf 1153060609204256956)) (node (node (lf 945853788350218387) (lf 1144039662764933220) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568007182266614972436) (lf 639588113840177160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2105569) (lf 140753461313646) (lf 2105569) (lf 2105569)) (lf 3383707)) (node (node (lf 33537319477261) (lf 123157382692916) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977629) (lf 1153051255569743880) (lf 35738221977629) (lf 35738221977629)) (lf 9298226494919463764140) (lf 3326269)) (node (node (lf 55528088969251) (lf 9298275991627431346204) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557105825) (lf 846754799835119630) (lf 106115557105825) (lf 106115557105825)) (lf 7852564533) (lf 3473779))) (node (node (node (lf 4630683653) (lf 1008913530458210348) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 12013633548) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843353) (lf 573476) (lf 1843353) (lf 1843353)) (lf 70927023841377)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 81366276538376) (lf 2023609) (lf 2023609)) (lf 15839568098) (lf 3260687)) (node (node (lf 2214846479) (lf 131956428636256) (lf 2214846479) (lf 2214846479)) (node (lf 106115557073053) (lf 76970377641996) (lf 106115557073053) (lf 106115557073053)) (lf 1080995317913796782) (lf 3342663)) (node (node (lf 11745419399) (lf 7084387486198430908456) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 6936696429023057936404) (lf 1728707) (lf 1728707)) (lf 2040055) (lf 3441023))) (node (node (node (lf 1188972293469052934) (lf 1080971125033140276) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 62126769446953) (lf 1112511164489383968) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 140749300564016) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 1253401) (lf 131951999451166) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 1062937480237678600) (lf 8120705081) (lf 8120705081)) (lf 7449960547) (lf 3178785)) (node (node (lf 999903581619609742) (lf 8855193843688383250456) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4228243487) (lf 1062926485121712140) (lf 4228243487) (lf 4228243487)) (lf 16175194289) (lf 3342685)) (node (node (lf 3959808045) (lf 9372080988917983051816) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 8781496937186935144468) (lf 1794243) (lf 1794243)) (lf 8523833403) (lf 14228676692))) (node (node (node (lf 1215997190170861574) (lf 1144021520621748288) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080961229026328744) (lf 1466438) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1008928926708973726) (lf 1153043558988234820) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224555201)) (node (node (lf 155035032059922) (lf 95669054717996) (lf 155035032059922) (lf 155035032059922)) (node (lf 8254890043) (lf 4698177544) (lf 8254890043) (lf 8254890043)) (lf 13429734148749317144620) (lf 3440943)) (node (node (lf 106113677910173) (lf 8264898035527627112476) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 720654008121032718) (lf 35738221944865) (lf 35738221944865)) (lf 2056419) (lf 3457383)) (node (node (lf 7315365933) (lf 8412724209487914467392) (lf 7315365933) (lf 7315365933)) (node (lf 16107962572) (lf 9445804903823055896596) (lf 16107962572) (lf 16107962572)) (lf 70926889492541) (lf 1116999920173121560))))) (node (node (node (node (node (lf 155653) (lf 878300893853155356) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 9150666030031676768320) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 96767761055776) (lf 1744981) (lf 1744981)) (lf 141304224768189)) (node (node (lf 96217938911367) (lf 1008923977362178134) (lf 96217938911367) (lf 96217938911367)) (node (lf 483379) (lf 15839158380) (lf 483379) (lf 483379)) (node (lf 8657838175) (lf 1153052355081388100) (lf 8657838175) (lf 8657838175)) (lf 9482770506746634698944)) (node (node (lf 4093911069) (lf 131952938975276) (lf 4093911069) (lf 4093911069)) (node (lf 137451571470514) (lf 140746078846984) (lf 137451571470514) (lf 137451571470514)) (lf 139104396091627) (lf 3375413)) (node (node (lf 123705863938201) (lf 8855220867485170778140) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241712) (lf 8191075022739054264334) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1728691) (lf 3309933))) (node (node (node (lf 1597603) (lf 878300894658461736) (lf 1597603) (lf 1597603)) (node (lf 1062952877965025420) (lf 9372081028500401651824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1843415) (lf 129753110380576) (lf 1843415) (lf 1843415)) (lf 115457138711701987074490430)) (node (node (lf 46732801155093) (lf 1144046259834699888) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675520925874) (lf 720654007852449800) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 7181475939) (lf 3293449)) (node (node (lf 4093878285) (lf 136351925076026) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899919622172) (lf 666609715228344332) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 69826572574767) (lf 3522881)) (node (node (lf 88253503491431971867082756) (lf 6420241649148895789096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 1062927584633323534) (lf 141300197695649) (lf 141300197695649)) (lf 16712114357) (lf 3449251))) (node (node (node (lf 1543577607) (lf 1135014320024813612) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176731410574) (lf 16577052686) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846151899) (lf 15972810788) (lf 16846151899) (lf 16846151899)) (lf 70927023743073)) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 9932275720) (lf 1564823) (lf 1564823)) (lf 61029808365639) (lf 3375385)) (node (node (lf 6375596047) (lf 138553901154406) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971869) (lf 8707655913298387664908) (lf 139100905971869) (lf 139100905971869)) (lf 70926084202605) (lf 3293515)) (node (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687948871) (lf 9445453623052120358932) (lf 56630687948871) (lf 56630687948871)) (lf 1693423836756623476) (lf 13087522846))) (node (node (node (lf 147336437276676) (lf 1080971125435793466) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524526761) (lf 974884) (lf 97318524526761) (lf 97318524526761)) (node (lf 69825364418591) (lf 12617039932) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002305)) (node (node (lf 10268893333) (lf 98967321215016) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 294920) (lf 12416622761) (lf 12416622761)) (lf 15906726115) (lf 3227941)) (node (node (lf 53330676293663) (lf 8264952076524132401176) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 129751768203276) (lf 12953575583) (lf 12953575583)) (lf 1153054011731837104) (lf 3342687)) (node (node (lf 1342130966965354530) (lf 9298023798844391161900) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679501) (lf 1071938082557165588) (lf 1679501) (lf 1679501)) (lf 17114816747) (lf 15302418532)))) (node (node (node (node (lf 548871) (lf 1008913529384468508) (lf 548871) (lf 548871)) (node (lf 59927477723173) (lf 9372062987713613070400) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916693) (lf 103364830920736) (lf 14295916693) (lf 14295916693)) (lf 141304224653501)) (node (node (lf 783713206178758790) (lf 1035951072684589152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1532083) (lf 15973376110) (lf 1532083) (lf 1532083)) (node (lf 1585337444088922144) (lf 17180917830) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3227907)) (node (node (lf 237589) (lf 105564793733166) (lf 237589) (lf 237589)) (node (lf 35738222026797) (lf 140746078863368) (lf 35738222026797) (lf 35738222026797)) (lf 139104396091621) (lf 3359031)) (node (node (lf 8265006124671624773784) (lf 8265006121918684200988) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228420168508112928) (lf 846754799298052110) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 8121131109) (lf 3342703))) (node (node (node (lf 1409359877) (lf 1080971124227833896) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 417800) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843413) (lf 1062946276330831908) (lf 1843413) (lf 1843413)) (lf 9445881521099734106302)) (node (node (lf 83418980840616371454885892) (lf 85772107743256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516153) (lf 78069889089544) (lf 516153) (lf 516153)) (lf 1876069) (lf 3244301)) (node (node (lf 103914386137229) (lf 131954281152576) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 6936696424625011425292) (lf 139100906021045) (lf 139100906021045)) (lf 110621361578709332567638062) (lf 3227973)) (node (node (lf 3154452519) (lf 8855211866882985787432) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 1062927584633339918) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443547861) (lf 3187075))) (node (node (node (lf 10134610055) (lf 1080971124630487086) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 81371846983700) (lf 35737416622125) (lf 35737416622125)) (node (lf 8389402653) (lf 999895880608284720) (lf 8389402653) (lf 8389402653)) (lf 70926889590881)) (node (node (lf 2080579607) (lf 138548935098396) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 87963346403336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1108016365720846502) (lf 3162395)) (node (node (lf 122606352326799) (lf 138555109113976) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 76970512121868) (lf 4362592315) (lf 4362592315)) (lf 1657386792662171696) (lf 3490135)) (node (node (lf 10920724719606218145828) (lf 9150593959243499175976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768159698950) (lf 1062930883167944724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712114361) (lf 11543273516))) (node (node (node (lf 95118293049477) (lf 963877535526600768) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849705) (lf 11812134960) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202833862871) (lf 140750105870396) (lf 140202833862871) (lf 140202833862871)) (lf 141304358904001)) (node (node (lf 12416393365) (lf 123156577386536) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 999895880608120840) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 3424553)) (node (node (lf 53330676293657) (lf 9372062965723380514840) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 666610812592488462) (lf 17114325179) (lf 17114325179)) (lf 2023669) (lf 3539297)) (node (node (lf 4094042157) (lf 9372080991117006307372) (lf 4094042157) (lf 4094042157)) (node (lf 5302181903) (lf 122055723565076) (lf 5302181903) (lf 5302181903)) (lf 16846119099) (lf 16912449603)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999920441557020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812916909) (lf 9150666047623862812768) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232641470535) (lf 1062937480237973536) (lf 52232641470535) (lf 52232641470535)) (lf 1153060609606975676)) (node (node (lf 188435) (lf 1144037463741677664) (lf 188435) (lf 188435)) (node (lf 33538661720085) (lf 1112519965682810988) (lf 33538661720085) (lf 33538661720085)) (node (lf 17248821471) (lf 140752387571806) (lf 17248821471) (lf 17248821471)) (lf 3326211)) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 15838576648) (lf 68723570860077) (lf 68723570860077)) (lf 9298240007368016167084) (lf 3522871)) (node (node (lf 303139) (lf 8412724189696705167388) (lf 303139) (lf 303139)) (node (lf 141300197744801) (lf 792711604306575374) (lf 141300197744801) (lf 141300197744801)) (lf 8389566549) (lf 3482023))) (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 140749501890568) (lf 97318524477583) (lf 97318524477583)) (node (lf 1745049) (lf 122052099473444) (lf 1745049) (lf 1745049)) (lf 2105473)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1071934784021839880) (lf 1564857) (lf 1564857)) (lf 59930162274341) (lf 3162383)) (node (node (lf 103364630315148) (lf 138552693194836) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115557138605) (lf 9445453618654073847820) (lf 106115557138605) (lf 106115557138605)) (lf 140203907735727) (lf 3162439)) (node (node (lf 15503532199) (lf 9297942731852075089960) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 130851414065166) (lf 1597507) (lf 1597507)) (lf 1040503) (lf 3359103))) (node (node (node (lf 1188963496369373188) (lf 878307492533633076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416605737) (lf 1112485875721568288) (lf 35737416605737) (lf 35737416605737)) (node (lf 191323345518620) (lf 122057602613296) (lf 191323345518620) (lf 191323345518620)) (lf 70926889394241)) (node (node (lf 10268893319) (lf 105563719991326) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 87965628104712) (lf 8120639541) (lf 8120639541)) (lf 1925227) (lf 3293467)) (node (node (lf 855771900802154638) (lf 6641530511643681980440) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341807) (lf 1152998479011282956) (lf 4228341807) (lf 4228341807)) (lf 132507192107185) (lf 3244381)) (node (node (lf 12349415590) (lf 9150666016837537234984) (lf 12349415590) (lf 12349415590)) (node (lf 1679555) (lf 8781442893991406600212) (lf 1679555) (lf 1679555)) (lf 8523849851) (lf 12483387450))) (node (node (node (lf 918828892453707914) (lf 1080971125838446656) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607917) (lf 1466436) (lf 132504104607917) (lf 132504104607917)) (node (lf 140202699612319) (lf 14898937924) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751809)) (node (node (lf 1270046982769180690) (lf 136350717116456) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 9150449853405299277976) (lf 103358656905224) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 68727060930605) (lf 3260715)) (node (node (lf 10625756967207516225564) (lf 6420223628153316507676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 81373390077966) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 3359079)) (node (node (lf 3020201997) (lf 8412724202890844700724) (lf 3020201997) (lf 3020201997)) (node (lf 1843405) (lf 130851816718356) (lf 1843405) (lf 1843405)) (lf 8658067579) (lf 878296495538143256)))) (node (node (node (node (lf 1204359) (lf 878307491057238046) (lf 1204359) (lf 1204359)) (node (lf 129754989985965) (lf 9372063005305799114848) (lf 129754989985965) (lf 129754989985965)) (node (lf 1108007568553951382) (lf 10737991712) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089087)) (node (node (lf 1220629) (lf 1117019164512288870) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 76970377445384) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1843361) (lf 3178761)) (node (node (lf 2214830093) (lf 138550545711156) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311925) (lf 1153052355081388040) (lf 68723839311925) (lf 68723839311925)) (lf 9298240007367613317292) (lf 3350935)) (node (node (lf 29140078370853) (lf 9372062967922403770396) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 103363622961166) (lf 141300197728433) (lf 141300197728433)) (lf 7852433461) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1026927928967725100) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 16577036300) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950489) (lf 129749620408356) (lf 16711950489) (lf 16711950489)) (lf 70927023841345)) (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 792714901499052040) (lf 1564851) (lf 1564851)) (lf 16376439010) (lf 3293455)) (node (node (lf 4228128799) (lf 136354475212896) (lf 4228128799) (lf 4228128799)) (node (lf 139101174472877) (lf 76970511859724) (lf 139101174472877) (lf 139101174472877)) (lf 1144046262788374702) (lf 3162443)) (node (node (lf 15503581351) (lf 8265006128515753967656) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 720657308803399700) (lf 1859779) (lf 1859779)) (lf 2089207) (lf 13087473688))) (node (node (node (lf 1188972293469052932) (lf 1116999922052169780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11215908654132681343016) (lf 12013797408) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825498701911) (lf 8781713125362212110384) (lf 69825498701911) (lf 69825498701911)) (lf 70926084087873)) (node (node (lf 18143619768329) (lf 138549069316126) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825541145) (lf 1153009474127265800) (lf 3825541145) (lf 3825541145)) (lf 8255299691) (lf 3211553)) (node (node (lf 1318945) (lf 9371702677753190219800) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 1071933684510670860) (lf 8523341871) (lf 8523341871)) (lf 17248952557) (lf 3162463)) (node (node (lf 7181131811) (lf 7084333445201925619756) (lf 7181131811) (lf 7181131811)) (node (lf 1925315) (lf 81368558632980) (lf 1925315) (lf 1925315)) (lf 17114833147) (lf 14362894422))) (node (node (node (lf 1216014782356905990) (lf 1008922877850550356) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1080969475564880044) (lf 135805524607046) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1144037465621479582) (lf 15838576708) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141303956250849)) (node (node (lf 155035032076306) (lf 102266124582956) (lf 155035032076306) (lf 155035032076306)) (node (lf 8254906427) (lf 122052099473416) (lf 8254906427) (lf 8254906427)) (lf 13429788193594314407980) (lf 3178801)) (node (node (lf 123705863954589) (lf 8412471988117571960860) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567473) (lf 6493974567954688507918) (lf 70922862567473) (lf 70922862567473)) (lf 2056403) (lf 3178861)) (node (node (lf 7315234829) (lf 8855446067257749012544) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 10737713184) (lf 5839167571) (lf 5839167571)) (lf 8658067517) (lf 1135014318682636312))))) (node (node (node (node (node (lf 286725) (lf 878304192388087836) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 9298239982621621616704) (lf 59927477755949) (lf 59927477755949)) (node (lf 5704933445) (lf 8707655924293503942688) (lf 5704933445) (lf 5704933445)) (lf 139105067180221)) (node (node (lf 86871016292486) (lf 1135024766928781398) (lf 86871016292486) (lf 86871016292486)) (node (lf 417827) (lf 15838666860) (lf 417827) (lf 417827)) (node (lf 6510338081) (lf 14898937926) (lf 6510338081) (lf 6510338081)) (lf 9482770504547611443392)) (node (node (lf 270365) (lf 136350985551916) (lf 270365) (lf 270365)) (node (lf 137451705688242) (lf 122052099489800) (lf 137451705688242) (lf 137451705688242)) (lf 132507057873069) (lf 3391797)) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 87970459942926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9224480056518695862450) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 878307491728326696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 130852622024736) (lf 16711950551) (lf 16711950551)) (lf 141304358887647)) (node (node (lf 46732801187861) (lf 1135043458626453624) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 78067741605896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15504023779) (lf 3326217)) (node (node (lf 88521223348365) (lf 138550948364346) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714830349899516968988) (lf 666609715362562060) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 69826438324327) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7084324435803647606824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 1071934784022282254) (lf 141300197630113) (lf 141300197630113)) (lf 16980549861) (lf 3473785))) (node (node (node (lf 2617319431) (lf 1144021519279570988) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 806232304161914900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 137453853434066) (lf 17180917796) (lf 137453853434066) (lf 137453853434066)) (lf 70927023743041)) (node (node (lf 7822230220957683957892) (lf 123155772080156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 1062930883167813640) (lf 2023615) (lf 2023615)) (lf 61029808136231) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 136355548954736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 846753700323491852) (lf 139100905906333) (lf 139100905906333)) (lf 62129856946225) (lf 3342667)) (node (node (lf 26940786663433) (lf 8855401018067335692328) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027664488512300269574) (lf 81368424153108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13872528070710259515448) (lf 11274838056))) (node (node (node (lf 147337511018500) (lf 1116999922454822970) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783085) (lf 2023460) (lf 106114751783085) (lf 106114751783085)) (node (lf 12913288357932668928030) (lf 122058407919676) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 141304358969585)) (node (node (lf 10805780631) (lf 105564391079976) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 130849265975304) (lf 12416622745) (lf 12416622745)) (lf 16846266603) (lf 3309861)) (node (node (lf 35736342732825) (lf 9371756720948718764056) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 130851279847436) (lf 17114341567) (lf 17114341567)) (lf 958563) (lf 3408225)) (node (node (lf 1342130966965370914) (lf 8412724198492798189612) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15906480269) (lf 1153002877057794068) (lf 15906480269) (lf 15906480269)) (lf 17114816731) (lf 15436636262)))) (node (node (node (node (lf 286739) (lf 1026927927893983260) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 9372081002112122585152) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416725) (lf 87965628399648) (lf 16443416725) (lf 16443416725)) (lf 139104664527037)) (node (node (lf 1204243) (lf 1080987068958376032) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 16577839214) (lf 1466531) (lf 1466531)) (node (lf 1843423) (lf 1153052355081388102) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 4093878285) (lf 123156980039726) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 14898937864) (lf 68723839311931) (lf 68723839311931)) (lf 139104396091565) (lf 3408183)) (node (node (lf 1008911880453079196) (lf 8855301932278463594524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421857) (lf 78069889269774) (lf 106115691421857) (lf 106115691421857)) (lf 8121131093) (lf 3375473))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 2483101701) (lf 2483101701)) (node (lf 7449468943) (lf 1466376) (lf 7449468943) (lf 7449468943)) (node (lf 16711950549) (lf 1071953475719790628) (lf 16711950549) (lf 16711950549)) (lf 9445881521099733975230)) (node (node (lf 83418980840616371656237060) (lf 92369177608216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516135) (lf 999877188910170120) (lf 516135) (lf 516135)) (lf 59930162520133) (lf 3260685)) (node (node (lf 87971467526284) (lf 136352327729216) (lf 87971467526284) (lf 87971467526284)) (node (lf 103916399599773) (lf 720652910756888588) (lf 103916399599773) (lf 103916399599773)) (lf 140203907735787) (lf 3260741)) (node (node (lf 6912548903) (lf 9371720700947792756776) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 1152999578522927118) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16443547829) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 9932529684) (lf 35737416622121) (lf 35737416622121)) (node (lf 8389304349) (lf 11811717168) (lf 8389304349) (lf 8389304349)) (lf 70926889590849)) (node (node (lf 5838675991) (lf 139648446742556) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 792721498568917000) (lf 1515577) (lf 1515577)) (lf 135255434215590) (lf 3195163)) (node (node (lf 122608365609119) (lf 139654620758136) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 999876089398984716) (lf 4362592303) (lf 4362592303)) (lf 1657395039200722992) (lf 3539287)) (node (node (lf 10920724719606218145800) (lf 9298167911833444024360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876623) (lf 1071938082556903444) (lf 876623) (lf 876623)) (lf 17249018041) (lf 13087637548))) (node (node (node (lf 774704907278172292) (lf 1008913531800387648) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 1112518862144634928) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025162911) (lf 122052099489860) (lf 123710025162911) (lf 123710025162911)) (lf 141304358772929)) (node (node (lf 12416458905) (lf 125355600674856) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 11811553288) (lf 16711688377) (lf 16711688377)) (lf 68727060930667) (lf 3162411)) (node (node (lf 10625612834976808796184) (lf 6641539521041959993372) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 6493920524759159963662) (lf 12819226783) (lf 12819226783)) (lf 2056437) (lf 3375461)) (node (node (lf 3288702989) (lf 8486511175887282241582) (lf 3288702989) (lf 3288702989)) (node (lf 7449862223) (lf 8707863083279293595668) (lf 7449862223) (lf 7449862223)) (lf 9372081034554964132026) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 9298240000213807661152) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 1071944679626932256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609606910140)) (node (node (lf 679955) (lf 1080989267981631588) (lf 679955) (lf 679955)) (node (lf 93091568025198314593337380) (lf 1153052358504087662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101321377) (lf 130857722298476) (lf 15101321377) (lf 15101321377)) (lf 3514795)) (node (node (lf 33537319477269) (lf 105565196386356) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 15972810760) (lf 68723570860061) (lf 68723570860061)) (lf 8855504637150434525356) (lf 3178813)) (node (node (lf 811043) (lf 9150593952646429409308) (lf 811043) (lf 811043)) (node (lf 106115557171377) (lf 792711604440793102) (lf 106115557171377) (lf 106115557171377)) (lf 8389566517) (lf 3359091))) (node (node (node (lf 4630618117) (lf 954870334929666092) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155279) (lf 1112477078286237708) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711852185) (lf 557092) (lf 16711852185) (lf 16711852185)) (lf 70927023841401)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1152999578522468360) (lf 1515687) (lf 1515687)) (lf 13134604257418382426148) (lf 3211535)) (node (node (lf 846764701413179532) (lf 123159664394326) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557138589) (lf 792710503452672012) (lf 106115557138589) (lf 106115557138589)) (lf 140203773485231) (lf 3211591)) (node (node (lf 11745419427) (lf 9371729708147047514152) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 140747018862606) (lf 565315) (lf 565315)) (lf 974951) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 1008913530995081268) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695672361) (lf 135800424005664) (lf 62125695672361) (lf 62125695672361)) (node (lf 191323345420316) (lf 129754184122416) (lf 191323345420316) (lf 191323345420316)) (lf 70926621089889)) (node (node (lf 14429708439) (lf 117658348077086) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 999887084514967560) (lf 4362543145) (lf 4362543145)) (lf 7449976939) (lf 3326235)) (node (node (lf 999887088878010510) (lf 6346436649659320827928) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228341791) (lf 999876089399001100) (lf 4228341791) (lf 4228341791)) (lf 17248952559) (lf 3277149)) (node (node (lf 101166882300070) (lf 9372026945722454507560) (lf 101166882300070) (lf 101166882300070)) (node (lf 1794253) (lf 846758098370002964) (lf 1794253) (lf 1794253)) (lf 8389615723) (lf 13087752250))) (node (node (node (lf 7527046286980775231620) (lf 1116999922857476160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607913) (lf 2023492) (lf 132504104607913) (lf 132504104607913)) (node (lf 140202699579551) (lf 1062971565098647620) (lf 140202699579551) (lf 140202699579551)) (lf 141304224686305)) (node (node (lf 155033153011730) (lf 138549740404776) (lf 155033153011730) (lf 155033153011730)) (node (lf 4228358203) (lf 12616957960) (lf 4228358203) (lf 4228358203)) (lf 68726792429613) (lf 3309867)) (node (node (lf 10625756967207516209176) (lf 7084306414808068325404) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356162593) (lf 8781316789903305113614) (lf 35738356162593) (lf 35738356162593)) (lf 2023635) (lf 3408231)) (node (node (lf 7315234853) (lf 8855464075059188760628) (lf 7315234853) (lf 7315234853)) (node (lf 1974477) (lf 140747421515796) (lf 1974477) (lf 1974477)) (lf 8389615725) (lf 878300893584719896)))) (node (node (node (node (lf 1597575) (lf 1008913529518686238) (lf 1597575) (lf 1597575)) (node (lf 129754184654988) (lf 9150666049822886068324) (lf 129754184654988) (lf 129754184654988)) (node (lf 15101255893) (lf 1062937480237989920) (lf 15101255893) (lf 15101255893)) (lf 70927023726687)) (node (node (lf 46730922074131) (lf 1135033563021803622) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447573) (lf 76970511663112) (lf 103916265447573) (lf 103916265447573)) (lf 17248821409) (lf 3211529)) (node (node (lf 4093911069) (lf 105565599039546) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311901) (lf 78074720927756) (lf 68723839311901) (lf 68723839311901)) (lf 1957999) (lf 3375425)) (node (node (lf 55528357437477) (lf 9372080982320913285148) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728417) (lf 8781496933888400261134) (lf 141300197728417) (lf 141300197728417)) (lf 16980582645) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1035935128222482476) (lf 10000375941) (lf 10000375941)) (node (lf 855780697969049742) (lf 98415820701710) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2039961) (lf 140746078863396) (lf 2039961) (lf 2039961)) (lf 70927023808625)) (node (node (lf 6641530511650192507012) (lf 92369446043676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 81368424022024) (lf 1466535) (lf 1466535)) (lf 134156258156770) (lf 3326223)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (node (lf 139101174472861) (lf 9395535884) (lf 139101174472861) (lf 139101174472861)) (lf 1144046262788341934) (lf 3195211)) (node (node (lf 15503515783) (lf 8855301938875533361192) (lf 15503515783) (lf 15503515783)) (node (lf 1459212463387459588) (lf 720657308937617428) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2023655) (lf 10469531676))) (node (node (node (lf 1155211) (lf 1135014320561684532) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191848) (lf 1112518861070893088) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332690001951) (lf 12617023548) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002361)) (node (node (lf 18143619751945) (lf 139648580960286) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639529) (lf 96760244764680) (lf 8120639529) (lf 8120639529)) (lf 909419) (lf 3244321)) (node (node (lf 53328528793629) (lf 7084324427007554584600) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341855) (lf 1152998479011299340) (lf 8523341855) (lf 8523341855)) (lf 141303419347121) (lf 3211615)) (node (node (lf 1342104577880981538) (lf 8855220876281263800364) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 999880487445495828) (lf 1925339) (lf 1925339)) (lf 16980599019) (lf 15033524320))) (node (node (node (lf 1216014783430647814) (lf 1080980471888609364) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080969475564880040) (lf 140746079264838) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1144037465621446814) (lf 15972810820) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141303956250817)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 104466222637234) (lf 557064) (lf 104466222637234) (lf 104466222637234)) (lf 13429788191944845590572) (lf 3211569)) (node (node (lf 106113677910169) (lf 8855193845887406506012) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 6936696425724523053070) (lf 70922862567457) (lf 70922862567457)) (lf 2056371) (lf 3195245)) (node (node (lf 33538393350181) (lf 9150593972437638709312) (lf 33538393350181) (lf 33538393350181)) (node (lf 5704933395) (lf 1153009474127298592) (lf 5704933395) (lf 5704933395)) (lf 8389500989) (lf 1144021517937393688))))) (node (node (node (node (node (lf 155655) (lf 954870333855924252) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 9372026958916594040896) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852433477) (lf 846764695439769632) (lf 7852433477) (lf 7852433477)) (lf 141304224719085)) (node (node (lf 95667109314694) (lf 1144031966183538774) (lf 95667109314694) (lf 95667109314694)) (node (lf 417811) (lf 16577822828) (lf 417811) (lf 417811)) (node (lf 70925010329633) (lf 15838576710) (lf 70925010329633) (lf 70925010329633)) (lf 9482761497348356702400)) (node (node (lf 1946329101) (lf 138550008840236) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 573448) (lf 1548349) (lf 1548349)) (lf 139104127639781) (lf 3473717)) (node (node (lf 123708011454617) (lf 8264952078723155656732) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288176160) (lf 9445453619753585475598) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2007157) (lf 3211631))) (node (node (node (lf 1089541) (lf 1008913530189774888) (lf 1089541) (lf 1089541)) (node (lf 3288719375) (lf 98416222961672) (lf 3288719375) (lf 3288719375)) (node (lf 2040023) (lf 140748226822176) (lf 2040023) (lf 2040023)) (lf 140203773386943)) (node (node (lf 83417800140907063963435012) (lf 1144050657881211000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 792711602964119560) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15772475619) (lf 3178765)) (node (node (lf 103914654638229) (lf 116561118134336) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 81373255860236) (lf 106115557187757) (lf 106115557187757)) (lf 61030076833839) (lf 3178821)) (node (node (lf 88255274414894044026257412) (lf 8412490009113151242280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7121298999747529801888) (lf 1152999578522910734) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549845) (lf 3506553))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 135799618699284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402709) (lf 1153051255569743908) (lf 8389402709) (lf 8389402709)) (lf 70927023611969)) (node (node (lf 7822230220957885309060) (lf 131951865233436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 1071938082556772360) (lf 1368215) (lf 1368215)) (lf 13208400242012121219110) (lf 3490073)) (node (node (lf 88521357582479) (lf 138554572243056) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 846753700457709580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70926084202545) (lf 3359063)) (node (node (lf 26940786647049) (lf 8486511172588747358248) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736546106338197510) (lf 999880487445233684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1693419988264583224) (lf 13087604776))) (node (node (node (lf 147337511141389) (lf 1144021520219095098) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849709) (lf 11811577904) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862875) (lf 129754989428796) (lf 140202833862875) (lf 140202833862875)) (lf 141304358969537)) (node (node (lf 101715631349909) (lf 116559507521576) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 140746078584840) (lf 16711622837) (lf 16711622837)) (lf 16846282987) (lf 3326245)) (node (node (lf 53328528777241) (lf 9150593950447406153752) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 140746884644876) (lf 12819325103) (lf 12819325103)) (lf 1007715) (lf 3440993)) (node (node (lf 1417261) (lf 9298167914032467279916) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 9932685332) (lf 6375989319) (lf 6375989319)) (lf 17114816699) (lf 16107724912)))) (node (node (node (node (lf 548883) (lf 1035935127148740636) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 8412724220483030745172) (lf 59927477723149) (lf 59927477723149)) (node (lf 134154714497172) (lf 999887084515262496) (lf 134154714497172) (lf 134154714497172)) (lf 1153060609606975724)) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 17181335680) (lf 1466515) (lf 1466515)) (node (lf 17248821471) (lf 129757271130206) (lf 17248821471) (lf 17248821471)) (lf 3293443)) (node (node (lf 237581) (lf 131953073193006) (lf 237581) (lf 237581)) (node (lf 33539064504365) (lf 1062971565098647560) (lf 33539064504365) (lf 33539064504365)) (lf 139104127590573) (lf 3424567)) (node (node (lf 1008911880453079192) (lf 9150449837458353291292) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 999877188910350350) (lf 106115691323553) (lf 106115691323553)) (lf 8121131061) (lf 3441009))) (node (node (node (lf 4630585349) (lf 878300894926897196) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 2023432) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101239449) (lf 12616957988) (lf 15101239449) (lf 15101239449)) (lf 9445881518900173848766)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123072213014) (lf 9529573384) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 55531981545509) (lf 3293453)) (node (node (lf 103364831715476) (lf 138551351017536) (lf 103364831715476) (lf 103364831715476)) (node (lf 139100906021037) (lf 720652910891106316) (lf 139100906021037) (lf 139100906021037)) (lf 140203907735783) (lf 3293509)) (node (node (lf 6912598055) (lf 8264925063722461151272) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 122055320911886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443416757) (lf 3416479))) (node (node (node (lf 22541666164743) (lf 1135014320159031342) (lf 22541666164743) (lf 22541666164743)) (node (lf 62125695688745) (lf 12013699092) (lf 62125695688745) (lf 62125695688745)) (node (lf 191323345518676) (lf 1071953475719954480) (lf 191323345518676) (lf 191323345518676)) (lf 70926889525345)) (node (node (lf 5838725143) (lf 92369580261406) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 846764694902669320) (lf 4362543157) (lf 4362543157)) (lf 135255904018598) (lf 3244315)) (node (node (lf 122606218043535) (lf 139654889193596) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 9395798028) (lf 4362592287) (lf 4362592287)) (lf 141303419363565) (lf 3178845)) (node (node (lf 101166882300070) (lf 9371954888128416448552) (lf 101166882300070) (lf 101166882300070)) (node (lf 876611) (lf 792714902975676436) (lf 876611) (lf 876611)) (lf 1153058410315284664) (lf 13087653934))) (node (node (node (lf 918820095354028164) (lf 1026927930309902400) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751766697) (lf 1071953476324278320) (lf 106114751766697) (lf 106114751766697)) (node (lf 140202833862815) (lf 573508) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751857)) (node (node (lf 828750302635278484) (lf 126455112319016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416524441) (lf 1062946276330831880) (lf 12416524441) (lf 12416524441)) (lf 68726792478821) (lf 3195179)) (node (node (lf 10625756950164884652056) (lf 8264852999531353325596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 666610814739972110) (lf 17114325167) (lf 17114325167)) (lf 2007267) (lf 3391845)) (node (node (lf 7315267629) (lf 8855446057362144362542) (lf 7315267629) (lf 7315267629)) (node (lf 6375989263) (lf 8781650059574266019860) (lf 6375989263) (lf 6375989263)) (lf 2072701) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 9372026976508780085344) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967038163) (lf 1153009474127560736) (lf 14967038163) (lf 14967038163)) (lf 1139548161054703804)) (node (node (lf 14161191059) (lf 1117018065000661092) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1153057310265835630) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 141302345490593) (lf 140753327095916) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (node (lf 35738221977645) (lf 17180917768) (lf 35738221977645) (lf 35738221977645)) (lf 9298240007368015970476) (lf 3309885)) (node (node (lf 124256760676515) (lf 9371954881531346681884) (lf 124256760676515) (lf 124256760676515)) (node (lf 106115557171361) (lf 96766553096206) (lf 106115557171361) (lf 106115557171361)) (lf 7852564565) (lf 3391859))) (node (node (node (lf 2483200005) (lf 963877534184423468) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 9395658764) (lf 131403519221903) (lf 131403519221903)) (node (lf 2040033) (lf 129749620391972) (lf 2040033) (lf 2040033)) (lf 70927023841393)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 720657306387382280) (lf 1515671) (lf 1515671)) (lf 134156258156770) (lf 3244303)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 846753699786424332) (lf 139101174472885) (lf 139101174472885)) (lf 1144046262788374758) (lf 3227975)) (node (node (lf 15503515811) (lf 7084360464600666636328) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 6493974571253223391252) (lf 581699) (lf 581699)) (lf 974935) (lf 3408255))) (node (node (node (lf 9740061028098481635332) (lf 1026927929504596020) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446957) (lf 87968916750368) (lf 62126769446957) (lf 62126769446957)) (node (lf 1567320846488993820) (lf 130853695766576) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926621089857)) (node (node (lf 7895918115861830975622) (lf 123155906297886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 10737680392) (lf 4362543129) (lf 4362543129)) (lf 893035) (lf 3522847)) (node (node (lf 999903581619609750) (lf 8486258962213521129496) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341883) (lf 9395814412) (lf 8523341883) (lf 8523341883)) (lf 141303419363505) (lf 3293533)) (node (node (lf 12349472937) (lf 9298275998224501112872) (lf 12349472937) (lf 12349472937)) (node (lf 1925325) (lf 103364025614356) (lf 1925325) (lf 1925325)) (lf 8389615675) (lf 13087801408))) (node (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 129754385449028) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1144037465621479638) (lf 1071978764487606340) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224686273)) (node (node (lf 155035032076316) (lf 139649252048936) (lf 155035032076316) (lf 155035032076316)) (node (lf 499771) (lf 1071960072789655560) (lf 499771) (lf 499771)) (lf 13429788193594314408036) (lf 3326251)) (node (node (lf 88521357631641) (lf 7822176177757792567324) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862583841) (lf 9445399576558056931342) (lf 70922862583841) (lf 70922862583841)) (lf 2023603) (lf 3424615)) (node (node (lf 4094009357) (lf 8412724206189379584058) (lf 4094009357) (lf 4094009357)) (node (lf 1974497) (lf 8781713109969049321492) (lf 1974497) (lf 1974497)) (lf 8658067565) (lf 1008913529116033048)))) (node (node (node (node (lf 1597579) (lf 1144021518340046878) (lf 1597579) (lf 1597579)) (node (lf 1062952877965025420) (lf 9298276037806919712880) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761493) (lf 1153009474127577120) (lf 1761493) (lf 1761493)) (lf 115457138711704186634747966)) (node (node (lf 29139004497941) (lf 1117024662070427760) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 9395339272) (lf 134702859460757) (lf 134702859460757)) (lf 17248821409) (lf 3227913)) (node (node (lf 1946329101) (lf 116560715481146) (lf 1946329101) (lf 1946329101)) (node (lf 68723570810925) (lf 5903624713299868942348) (lf 68723570810925) (lf 68723570810925)) (lf 69826572574823) (lf 3408193)) (node (node (lf 55528894308389) (lf 8412471989217083588638) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 999877188910612494) (lf 106115288670369) (lf 106115288670369)) (lf 16712114405) (lf 3408249))) (node (node (node (lf 1105927) (lf 1080971124496269356) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410598) (lf 12013649934) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1117015867253227672) (lf 14898937892) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023808609)) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 81368558239752) (lf 1466519) (lf 1466519)) (lf 16376496357) (lf 3227925)) (node (node (lf 52229017165839) (lf 139653010145376) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996946589) (lf 792710504794947596) (lf 103915996946589) (lf 103915996946589)) (lf 1144045712696983726) (lf 3244363)) (node (node (lf 8486285992611741450374) (lf 9298023796645367906344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259480481796) (lf 87970862596116) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2023639) (lf 13087506460))) (node (node (node (lf 1171595) (lf 1144021519816441908) (lf 1171595) (lf 1171595)) (node (lf 11216124826914795126824) (lf 417828) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332689936415) (lf 1062952873400762428) (lf 53332689936415) (lf 53332689936415)) (lf 141304359002353)) (node (node (lf 31338296188937) (lf 94569274638376) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639513) (lf 4563697672) (lf 8120639513) (lf 8120639513)) (lf 1007723) (lf 3277089)) (node (node (lf 35736342749209) (lf 8855211858086892765208) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 122055186694156) (lf 12953575611) (lf 12953575611)) (lf 16175177905) (lf 3277151)) (node (node (lf 1342130966160048162) (lf 8265006130714777223212) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1053962173263921290) (lf 9932668948) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 16980599003) (lf 15033172035))) (node (node (node (lf 1216014783430770703) (lf 1135023667417153620) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564863656) (lf 14899634270) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1144036915530088606) (lf 17180917828) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141303419248833)) (node (node (lf 2214830101) (lf 116559775957036) (lf 2214830101) (lf 2214830101)) (node (lf 1126004373065261234) (lf 129749620391944) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13429788193594314358828) (lf 3244337)) (node (node (lf 123708011454623) (lf 9297915703657241051164) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737953509409) (lf 720654010268516366) (lf 35737953509409) (lf 35737953509409)) (lf 1859795) (lf 3244397)) (node (node (lf 26941055082509) (lf 9298167925027583557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 792721499911225376) (lf 14698586323) (lf 14698586323)) (lf 114852675792889672658419772) (lf 878288799225069596))))))
set_option maxRecDepth 524288 in
private def p21918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca434e423384660b2a6e3c61d0a55371611b85389b8701241db869d0d6a1cd4029805500f601f41e280cd06b206ac3744dc1806a0834259868c8dd3353c02982db0dd136fe38784f88d4b1c6c3524dbd8d52018a6ddc5fd08a536e60238d4e99870abc2b48cc30e1936566b182511b29021e02f804d0472021a1ffc3ff088936de002800900a135ee0f087138d221b4a36fc2af0e4a1c4a341c6831af61a12366c7ad0d991a8635086de9b6b043c0828b2a9b671a74354c7ad0d5136c624683f89b5f0e046354c618bee3182180c28b060136b643688790c7e21d23aac7550f121cb26d5c2e9032136a62f2862c9aa717f427d49d98052354a4ebc9d7139a18fc4ec4d8d97e2102463d46ed9b1a1bb26c2cd8507aa368a66eccdd04c1369e06181329b270bac6c980ee9b4b086c6534da3892634fa6d0c3e307f1367e49889290c7e24b2044c0890a6611ea6cec48908a5366e6b5816c91f703b40c747a3843623ea3bbc7a30eed366607c800d03c51e5e3cb85689b03040c6c04d97844a04dc6c14d95864603dc65787148d431e24350405b87ee24aa02cc05b000201626c9c2c3074d05d63568d6b02e91afe3cd86be9b231b3c6c7c09101f11d9e3d087668d971b2c6c6c7ab0e4d362e0d8823e9b1305b46c3c6cb0f561b62247c625091d36160a58d489b07017c0444d8186f205ca6b1cd6305ee1bcc36880f69aff036405f4d49892e35226bec5550c4a14ea6bdc59d0c2d0bfe2f082fe9af30eec2c24d778906114a6bac3ed1609358e1e68d629ae7127c69f4d71893e0fe26b7c48108a535b624983f88d631c6c3584d6b8f121b7a6b4c6ed0f561bea3a8c7ad0ea1359e17b83229acb0bdc492448f891e11ea6b1c2f703c1358608e84529abb00a46ae4d5f805201926aec3cd0ead356e2df85bb08fd35661ea8d578b7e16ec23b4d55857a16042654d5380c61a9c35487ab0f5a1b2c34e80f5000e01526a8c1071a6d353e01480548da31e243684d4d85ee03da6a5c5570a753526312847a8c07180c30485848eaf32a403243a38f061d5a1c9c39307460b2a6a3c28f051a0092654cca909f5351634385330d01350e2e6843e8e031d843804d2d806a34b26a0c14702920b2a67ac1ad19351e0e3b087828a5b14b41ef436b8b760dac67a462d8b7618b205ac289016a0b9415242fd85160bf269fc55507f11ace35987ab0d35344607481908e8b1d141e842fd86d20bf234fc79b0d3d1ece68887b28efb1eb43be4d3d86ca19ac1d74d3b856e0acc0a947b58f6a1eca69cc14301e934de04880f49a6b34ac0324d338d6a1ca63d687289a6303d4697ccaf0d4d34b603183bd1a571ac438d87309a531cdc3cd86b69a4f028c14b45c98b621722692c10f169d348e0d984cc9a3f0d8468f4d2182b20a5a68fc1b104d208f2677c5b919dd1d96382876499f3169467c4d1d86c60eba68dc0e9017934662bd861285470a2417185a90545345e2dc82f119dd34561b785389a270ba41b282750751173e2dc82f10b9d32f62dc85ce8e8f16c42c68ca50b8e1c2668887468dd3072c1578cbd0dd11a5e34b8708852f0a0414b4cf78b7a33da688c7b50f39179e14585e70609343e28686149a1b1c843d0c7a30f41342e2d2861285530a241544d0985120b841524d078a1a087a682c2dd0b620a042c7819b0b8e0a540acc7050f3d05560aa82c302b1340e0b786a90f5a1b6a680c5a90c251c8e34b872299ff176c30747798f261de267ec5b90b3e33dc15a85ce8f2b16e42d182e70b9d1a6634c87950ad133ee67386c299f3142c3074cf7894a1332382c7af0e0933d62f3862c8e171a6438582ae8dd71e8c37547738f6a1dca679c0e1055e32f43614cf1837614c42674cef8b3a173a3c8c7930f2133b619e813099d716b415346c78bb6183c10986128d2b1a543634c2b851630aa651c28905450a9e14482a6968707cc0fa8b429857179c6514b35985607ec59a4ce983f6135c27d4ce78f6a1d1a121c5db0c55090612082c10485339605486c18e5a18663c486c085430a2415046158c3215b430a4ce38516178418144bf85160bf225cc5a70c2d0ec625c856f097d0eb61d882b30759338615982c103a528865018a1f0c7628822d5c5ab096d19b633683650c590496092872b80ba00f4037439187420e44165470f8efe1be63cd872a84630b041d441d784620abc37c87a30e1d07460e882b503ad337e02f808699bb1aa43d686fc994f01746534cdb8f561bb2346c0650d561a3439583be99b3114c66bc6ad19ab1e243aa4cd3876a12cc1df46f5876a12cc01d83be8d231a4437a4cd189c20f7a667c55f07f1069e01d83b5077e069c666c72f0dcb1d843724ccb8aa2138428a46ef8f5a1bba664c22b00f932ae65586ee998f00ec0e3804700a9331626e822903bd105620a87498ad21d24661c7af0f2d1cce3d587329983135c27c4cbf855e1c0c65ec7b50e1532ee37687ab0d4d32e6024807c81670dc42ed80b2996f01f465ac3cd03bd32ce3538cb18f561aca657c7ab0d9532b63668cab8f5a1ad2654c7830ec21aba653c3e300e11b8e3cd86e2994b0fec20a40b38b7611bc330862c815f02bc059802499470dac182430186d6179c1804389869e058c1c444d183761342650c4a10969327e167828103420c5c14a4c9d859e0c241c14c9b8942131a2e1c5b10b85) (ReplayFast.packedGroup 6 0xc6c6934ec18cbe0dbc29982428a5b14b431540b5868602d275fc0a301c13af632682d90b8a0e1668683849d77138428b4eb98bb618b2747c1431d1e01ea75bc6250a793ad61b8862e880310047124eb38e1a115426985ef0a2d3ac6386877b09f53abe27085109aff1a7c6bf4dcb9b961c92756c14b031d3aae1ee85149d5300a4753c11b00c5039607680e5059537966f2869a9c4b146c28a85dd1c493a9634586aa9d47052c0424cb3996637e2750c13900f51b9e37387849d3f011c089c02902253a760f98c2e9d37064c0d24e9982961eba74bccb10df53a561f7813f00fd334e01d86ed19a53a4e6588e768d771a4435d80789d23138429d4e8f8d7a1d12699c02f07d6326c69983be9d1b16b46514e8b801201526f9cdf301f137560178dd49d1308a4735c4d70e8a1b5437b8e6a999b33340d24e878d4a01520a7c14f0109375666384b31ba93a1600380509d0712942c24e818d9a1bbc735ce6b01e939fe3c187109cfb1a943a246df8dbe1ea273dc03b09660f0273cc4d70e1939de02483eb00f535fe01783bd00a6100c6bf4e7589ae1cea739c22b00fd39c626b81ef03bd39be1138e6d89ae077a733ce67077939ae00681de99930fc46644e6988123804733c7551ca9115e2fb848908ad399616985c49cc708b465c4e61858e08fa72fc73f0e9d372601c80471b9138460488e109c77010401c8dc99c763724700c0391c01397610a80708d431a840b74e49827e12147244e5b99aa0f4269bce551c8a1af43ac44a98056010471d869d0d9a34da0dbc1391935065e0db84a9032d39661f6870c846702141198cde85cb0b941524239847208ec1654e57829e0544165423386da08ca72ac48508a1394e34e86a91949384609e80f48227044c7088e3a9ca313740ef4e4f809601341654d87827203d46c3816e9c9b04e46f180f49c9703ac07182ca9c9339140b78d6b0d7139161f78e449a6f04e469b4e47812202a2722c13f00f5105e20b84009c8701241f581390202390603d8cb300c538fe02080529c7b38a40314e3b81ba014a694c3c71a5201ea71cc483089d32de1138193196d1a3e348868e9c6f0f9410a80729c6b34ac6894e338c321ab2718c1ff00c9389e7138cb89c5f0fbc0a1807e9c5b02f42d780be9c570194714cd2b077d389e35a86a900c9389627185849c4702f405f85af194538862d682a89a7302440838d389c3f0f1c70ec225098214e26e0c4dd0326370270dc1ed09ba357c35887449c33137439d4e178e761d72063c3c71a5232e2060c0c7002e03023a0c1ff038e357c6d98d4e896b36e41df83bd094206b426385970eea1d0425a4e1586ce0a2a709c10f01ed38466d980629c1f07fc6638db31abd383608f84091a59382e3538cb11bf5382620480a88ee31abc353869119621dc2703c00900f93816019819300d2380e65d8cc49c0310241de4dff9bf61ad435480669bfb1a9c034475b8d0e1a142ed862e8ad312d43ad85689bf7089c65c4cb5996a1eb26fcc3f1045a1eb26fbc08500960b2a6fac4e10aa614526e6c3f11b9937ce36883d09be312ac28a4013876a011c0098731077937be35880629bdb0f141de87330e4d36f66de87349bd7169c3094de19bc2379a27cc03909f137a631284769bcf024408580f49bcb32c403d4de38da21ae403d4de18d96344a6efc19303bd377638687269bb717dc2a484fa9bb3089c6eb86b500f9375e37784d7044e1cec00881de9bab37241df4dd3802a02126e7cdcf03bd37463a7845089f313e43878d129b9f1bdc3a24dcd808233226e5c7430ee9370611681de9aab17dc22a4d31874a155c13e4d23823e00c40344d1388120f0267accaf01ea003c3864ca58052018a64ec23719bd326e020807a91f7081c6af47af846e360a3d6c04100f91eae26b822703c11e6e1158cb88f33050c69c8797800e01ea3c9c39f11f51dc603e800903bd1ba601486e88d1b00d4346476f806234c23b4c2071ab91d861da8dc08e4b16d467a471b8b6a326a263c5b5098d0ef61da83bc87830ed41e043bf876a0efa310c5b7194917162d885c48b8f16c42e345b38b661882311c5b30c45187e2d9861e87970edc1e543c9876e0f221e3c3b7078d0a6e140829a852b0a0414a429985020a621e2c3b707890bfe1a58c9c85170a2c17f46d78e4a1b5a364c7250d91004e38d80128e331c6c38c46f78e361bda373c71b0dcd1b5638d86d48d7b1c6c35e473b8f5a1cea3a5c7690e951d6e3c987708e871ebc3cb47418f5e1dba38bc7610e2d1a2e3cd868a8e6f1e6c39b470d8f561c32344c7ab0d111cfe3d5875a8ad31e642b443d18e820f4239ec73f07a11cee39e83d08e231d0c1e8470d8e760f42157c711055d1a4e38682ae80271a4c009468f8d1e004a345c68b00251a26344801299730fac65c4cf18b7a348a121c5bb0485327e2de8cf08cdb19ac68946318b7619b2045c05f011518a62dd8628860b0a2c182430385160c0a317c5bb0c6118ae2dd862a88030ee4200407380ba01ca03ac05d00e901b602e806c851f16ec3174099851e0262152c289054913362de84cc89a316f426844c98b7a1322267c599193d132e2de84ca851b16f42674197851a065a042c05f010901c602e807080df0174037441b8b7e106a2bbc5771aa91e263378d168ebf1e243af4d31820e024469880689b93)) (q (ReplayFast.packedGroup 6 0x3fc7234f579c3e1a6a0d2c051001206927aac3b707ce1c327a9c5390a7a0dc4273846f0c59333666683be996f071c0f48041005a015434d8cb10d3a1bbc65b4e879d0e1cc27a0c32f1c2905667a081590d2d37ce17b84dd1be53d466e98ee48a6b14d41ef4f4f8b320a5a6dac1111b690b9622e8ef6817316bc05c82e49e9b06bc290871a9e97162c16e85c49e930b7c6b746df81961b7a7a3c49b07f13d1621a80bc9a1b0e0c2c78d0c9e87165414b4f418b1e0a5279fc2e11e7b16a46514f3b85ee2df279cc36f051d3cde31d85d38ba616ca182c367060939962ce86c69a1b34347324f35865e338a799ccdb195e077400680f89d7b162475e4f3186de3ae2776ceed1a5e019a797c5d90b65394e01480411ca6015265ac6a719621abc3488cb4854b0b9c1524f2d85ce168c6514e1f87d6387a795c193034534262d780bb1a113ca60fd80689bff07b46ff4f2789ae32a23eec7e10fba00923b1c6bd0ec5078617b8f0f0e260782792c33907593c8e08d80669e43064c6624e31806638c2022c093019603d2021c04300893bbe1f78eee9d2f3c3474b825e9e3f0f8c0924d9785ee3c3c0068d969e3b0f6c29f432386f60c8a0f0c4dd03c13c6e6f38be09deb1eb40d5804100f600a402980cb06b23bd26f2cde500a5317e5a881f718bd3c661f483c68f171bdc3c54f1781b212040c74f15802a329a191c5fb06450f3e00783cf1e1e0bdc789c6d31e231a440f14f0f85ee044407c4f0d844e01f2755c3d51d553c2e2fe84d519513c2619d86149dbb0fac76e4f0783da0192767c4d509b615a270fc04919621ccc70f807c8e23135c0fc82f707a21c44368869101f200347674f0587ca085c0394f03820a03d26ddc11d090a36ea780c11900d1365e6578cdb01ee365c0ee4edd8e6632c40248edd00f612c620884b0878f011c1e34eff840e0192227c3bd0eaa113a1c9c085031e012c02683929dfb1cbc3c184f69df715bc2074ef9997e349a6f7c11b08a637bc3ac4ebf85a23afa77bc0cf0c413bd616d8cf29de7011c0294045808a1c2a1e2c3e90789254e06e829312a50a660ac829886170c2c48a4ef187d63b72777c143193538f610480689adf16342e24d518b4e183a6a5c46f1a930dc41474d3597222e842598bb099b301046f2805493f307ec0fb8c668f63024401887b101f127de1ce818c93e700d40324799995e32c41f7879893cb153c75d49d98082012454e4993806a38f23d8c6d10d5a01a23b4cb3d09662d8a3b2c04100f11c7e02483eb01011b161008205166d1a5e2c78e648d1b1a5c3d845f58f421e3a279c0351a6a0ef2278c5bd0b7614da276c04100a912b61da868c88331a9c032418b831630d214dc10f167906563128d4a83170f8c59e8eef0d5a33540c58bfb023606546b783e3167a062c5fd811b1dde1a9c65786af0d220f8462083d707aa0a6c2448485188a30fc2568c430c4a35f46f4847b044a0db420c813702a603d411b800d1ce230a2256ceef0d4e0f8462083b509aa1c341f48c38853706541f18b3d03162fec08d8cd91ddd065625684050812101c1f18b3d03162fec08d8eef0d5e1a441f083b11882298c52f84470bee17f42fa8c45185e126436284ed09e213cc4c989e506720cfc19689f913e627dc14d87030e0a1a6438f819505fe09440ef46c587ea24e2258c13708f112b61f18b3d03162fec08d845f876a34b20c5ceef0d5a335435586f90d7e1a9c65783e3167a0f84620815b1de2043c2588bc90316114422a85f70bfa3114617839d024e1204688418b87c62cf40878ef11dde1a9c657818b01ea0254049800701ee0f8462086ab0d7e1be43568cd502b612c41e6869f0d5e1e0c01a8a6314be101c22f84470eca30bc10782f909fa12b43a186c515c6014c4ec82db01c11d9622f844707c62cf41f08c411dde1a9c65786ab0d7e1be43568cd502b63bc42588bc901d2126c201810f024e03040c883371195117e24d83e3167a0f846208eef0d4e32bc35586bf0df21ab466a815b1de212c45e4810f1b7630bc09388c483170f8c59e83e118823bbc3538caf0d561afc37c86ad19aa056c77884b11792043c09b8765093603a422f84531b7617dc6178c45024e0e740c5445f826e0f8462083e3167a0f54223845f187e30e41f483eb18862e446a487af188a2b8c61485490ed11d9609b83e3167a0f846208eef0d4e32bc35586bf0df21ab466a815b1de212c45e4810f08a2115424085f70bfa3114617839d024e0632258c10f006a102468980911aa23bac22a84b1015602a422f85f70bfa0b4414a876509153bc61f18b3d006a0f846208ef10d4e3b9a778c3b51de21c323cbc79701e93bc61f08eca9ddf0f8c72e8b3c9ddb043c07a4eeb823e3b3466b84509dd301241e34ee783f60192772c3e300dd12a607f84a89dc700d47534ee18c3a119276fc2251af532a665480689dbb01241e24edb9b1e02ac18884549db31d5422a449d893a0e740c8414d829a063a073c0e7073e064276bc3bd1dab1d542284ed38c3a265a768c29d01793b3e26b81e29d9b00c408f80629d97135c6204ec9808e0f1272ec10f1a8f00d4031451b87ca3972289c51307ae146a235c5db08d618c22efc0251a8e06d416545dd8bba177c1ef423b84763b1e0a48d8283c308a40f04ec58b1e171a761c185066a0eaa693c59305ae) (q (ReplayFast.packedGroup 6 0x10fc7e7840e829308bc03c803503f61bb46a08f7f19be360c0268149152a40141df4a958e621ac403480fd152a0e9424f85610eb610f40c84a9581fa2a5454b8df7020e0e7c6888bf89a83089437680351fc11bb603c822f006a07ec3768d8319be01346a081491efe1354806827d03a60bc4807849f0eb5403e01a84d5076a401c64583bf07d237726a0c3a5073e2a3c5488d408ddb07ec112803509aa08bc806900f093e0fe4376818aa01f1bb4622500d8a8215848038dbe9bfb3e140918dfc8ddb1bd43768e50a0170e942b0827a9fc340141df872f0d223eac6214fd78a863f5a117c0790c6608bc11b8087047615647bf8ff907ae14e429d84cd0af218b27ebc3ed1cff3f5c6e3422f806a07ec73f8543200a17dc1174e7f83f600d47f080351f5212cc61c83e91cfd3f868028fe09f7b17e47de4ead9efe08d4248814b1fba3a8c02680e51bee0e7c7564e7f8bee0ed426a8e7f1f79402625984fca00f12cc6224d2b9a4634ac68950058966310a801c3ef0e1933a62fb8ce8a003335422a4fff9ebe2b0a7fdcddd1c0128be5178a2d0595344624d8d1089ef13542a184f69bcb01046f2407980f23fea7fec5bb0a793fee0fd84ad03f600d4259818b188a019435787831fee310c7fcc5591e8d3fde2a184d50bee13ea7dec5431f793ea62a18fa89c57357c6d98e3e941f12ac71546e98b7216ec34240799fee0e942b0849f00f207ec2b0849f09d60ec41d2803515c612cc37a87310d6201a407e8191141e08be26b84fc80f31ba40f3827f04f607041128078831b0fc402086a70d5632c434f807b00fa08bc02940798082394c6a780fd0d36063465880788dd300d46af80410d4e1aac658869f00a6015406c81c10dd1283e2f7844d08961a1c21a8a0e9fef07ec1d2849f1ebe2dcc7fb8caf01d206440c780fd024e04dc6a68b9a9fef00d4353806901fa3442736c3f1045a1dc63b880649c0f019435786a70d2232c47038e6c9e17048c78546e9831e09f409b82250ec908be0658359045e1ba27fac2f7021a3ccc6fe4079826e01e27f9c3d307f13d7608d8d9d8bee3672718c1c71eba38c27f8c48508a53fbe17b8f329fdb0ca41454feb9f8e1a9a654c11f0bee32a27f4c411087d09862a482609fcf1ecc30f470f8e1e376a7f2ce790e4d3f8e70087551fbd3f8626b8dbe89ff1bd4259820b09fd3f7e204810b08a1230617b88c09fbb16fc2dd847c9fb7021c11d828905c237da27fc5fd09fd3f6611484dd0326373a7ebc73b0f0d3f561da8e789fa703343104ecf89b23b3a7e8c66304853f3e0938397053a064421580c09f9b0d841d44fcb86c208fa27ec3bf0e1e13f27e4c4d51cb136261bc80dd022a1dae09e8d891c211b5e36b876a9f8f13541f4870c9d1713541f4873a840300bc37a84b30402071c3988ccd0d4a3a2a3a5c74b1ded1056203840508291b0670086c11f4d3e7e10285fd1f3d102e1b2828e812f102c04b4fc58222365a7d1c1371f453f0e1ef85e98bd20c0a20bc13d08c9025e04b84169f830d040604fbf89ae07bc27d4e19876a38624c4c2f7020626227dec4d509f535862fe8d609f771de43d24ca18b2e1db6650871b0ee61db27d8c4d50a8a3ec27d0cfa10e5d334e6698faa9cc30b0c73044ff8e5e1e0c27f4fb9896633327dbc36306720e9a7dac4b317f53ece7c88bbe9af712cc6df40f39af603ca7d8c03b096608046df4faf825601b27d6c1a102b1360609e8d809ceb0ed473a4fab89ae07d46ef4fa989aa36fa388c1110e213e86100878309ae3e846604fa7820a00bc06e80911c113e961028d529f47024417b80f2998307bc6604fa18d221b9474d824f1bbd3e7e26a85451d611c6638c8784834b037470886d30d9e1b9434f81a49f3b0e0424381729ba3121408b84091ba11df63be86fc9cab045c2048e549f370d8c1d34f9999ae01a20a7c04b029d3e5e08784529f2b16ec2df814b08fd08ce02682329f2708d46c14bb98246047c5dc4ed588123b547004f69806a043417b8f6900d13e4670086cb1bcd3e3e2048bc89ebf3d7c7004f8d823e2efa728c1931ca13e2e08d8e549f130fa47644f8783e62fea7c2c4dd1cb13e0e09e80f69f0300d47834f7f8296360a7bec35f05153dee2b68579097537de6a08df69ef3182c75c4f7784f209ec17481d29b8f0fb46e34f758b4a12ea7b9c11b1325333601d8ccc9e17083c7854e8f87de3a3a009c02f002539360828e4c9bc300e46f04d87820a361a6ebc1ef1bad022602f808883c307ac0f04eed821e3bb23d8c1070f6138160f68e049ecb00ac7b2415985a605627b1c3e31ae10f3e00883ce9e0300a47804ec385c23b0a706c3b51c191eae0f787aa9a2700e46894f3787ca3d8a797c3511e6d3ba61f58ee886af0d5c7974f7187c601ca762c2d31d89105e22084169edf042c6c74dbf9b7e0efa684c3351a113cfe19b8f3e816b16a405a41e389ba078a7b6c94d126219344a74f6b873209fa7b4c6af09ba3c42770c495199d09861c082609da7120c7694d2f89063b8207cc10f1cba34bc143828301f13a961438285006a3a946a34d159a2a14da71ac0351c6a3b327b3c4091cf53d96143828101ba029a734c1171cd13d8e10b80709ec312147754f5f9a56348a667c3e1199d3d766d980589eb7100c2794f59808239126bcc3b91af1384607f8e109c8f) (ReplayFast.packedGroup 6 0x368c1fc8783188a15042a88ce918811e8e0c5824900ba04a41ef8c2f09c217a417b81eb0f45357627d849117f51dfe00e83d918723a8c61a8b910efe124476e477f83161a9c3938d471c022cf40928bc889f7056c124818b1b4631141c08489091a0fe42a88c410bee0f3427d8b3c8efb182c4f243cd840e3c8c3568cd51eb909860f782271bb61df413043a398720f345fd83e9188636c42ac8c290aaa31142a08fa3188217dc0828fbf0746367227dc929127a0eb4784833d00e50f3661c83e9188636c42ac8c290aaa31142a08fa318820f3457181ef0bee357427d8b3d0efe30d478f86f9005e3e3c1de4db198720f9c6d88c3e9f4730e41f383e9187e310c2a88db1831636c22eac55107f115a62468da08947128c27785d50ad1365e0878ca49183043c7cb87590d62351c61a416d9fb2062c4609011185e05b436d86d90d9a3e8c03881e71b2d3e8e6178015007a02147d18bc8a02304ac5e48c35201f1b04571416d9fb2062c617900f00e2005401e8ae3010a2f2409b80dd02de05b42408379199e30a2807cc2f00be062c0ad821518520de417b900f075a1f5c48e8fc3860617ac7e1500f8316156c1fc84810926360461f48c19dca3c1400a8c2f06da12fc4604fd981fa040c0808c2f1e0a2cf2767c1e91fb1372e0878d2d876a39746968ecf1325286e2da84a11b952806500900f13fa191450d500f8c86196c5054a018cae195431e8a0081a703440698084a01b18d4497500b828e24fa1b6ccdf06da02127c6d00b1f1a2cc2805c11702362c9a7ffc10f00c53fae1ea8f4691e323c4472825111c13f860f68f229b331b5437b8d989f9f00146624d6982523c12513c02f0072289a027c009009d1de66b4825e8e0f1de438348f9843a23e27d7c3790fad3e661bc883293130de44c44f8799563eaa7bac0dd1159245648a891d062224ba3cbccb10f2d3a4e74986a69ed71b346f34f69846e13842a985389ebf0af415d82b1057e28ba78bc0911c993c4e01a81f700d23da4353800d195e3c3a6fec1f71bf91a863538ee280b31a8402c4ecf8d4e165c2028ecf0e1932e60fd8f2288ff00f465c43a187421a1a20ec47b083a11fa757ce0d177d1d7609e875d1c21078e1f483b709ba07c417b87450dee078a755c485082d3a761db8fea9d3717f427e4e77820a367227bc5f709ed39b67c2874f1fe139462d482a89c7b01a47c286a69c4b0434709c0331c7937e667a874e9a332d3c1068c3499e71dbc5ef4719905e067c41d40a7806e045414980a682931c640a441e38326078a65dc10905ee064c26e81f11e26363a65cc2111f5d2a560fa8e9a84f3084413c4a4387760f4c1ed85171eea14523aec6cd0eba1192520c5170a26138c25d4a0f8ae234622dfc5bf087d1576109855d15291d2e1b18156856732ec72842af918e230c32288cc848f0cfc06141b7824e34420c6c1f3179505060938eaa812f025c0a0818d048e3d7c01a80650d561be41df84ab036e3ffa123c0971c1a07cc5e4418d812e06320ebce010e5a335430c84091f2202447ef81371e2e02a20c6ce0d16e5050604b85f91c1a2fc2027c1a3000e013c05340c9856a091a04bc18d006a283c04b80c9031a026c01a855f036e01940a086a709c2387c58341b781f200d47158d5f0d4e1aac2798cb10e661a7c1578a9703ae084c0db41d787c237d40eb41b7806a0194355869f0d4e1ccc6578cb10d5e1a442798e2b055e306c0db8c6283af37e464441b7823206dc17b81d68283050458a42af806a13b416d804107d63bc41e38e77197216dc06681ad06b201ec1578e450e95091e159824680f70b6c02087ad00f606ac67941d7879a366204bc0c907c2157c0c68035076a019435386ab0d5a1be466a83bf09562a5c5c2811b012e2ebc7f88f850bde3abc5d94097831a032401a80650d4e32bc35586f9077e12ac2af83e1152e2e1434f8a41148628fc55780f90492025c5d480471b72014c16d80db1c262e6c0eb8b909c27084c289860d1c492a5e24d8cce83af064c0e181d68d8700d40918f9905f51a6609383990321075e08d80351ed23fd417b81d7027603da1fec6c901c10bee2fd8d7683330d7c13e414189ba2a5a064c18d013617e401a83b515022a145d88c41162638ac6af80410d4e1aac2798cb1195e1a7c37c84ed077e0b6c0e181990b2e12bc34480c9028203840db83eb190d05061fe86c30e161a640a082fb1c2533ce065835919e506360fb8e9d03ce00d41248fcf07c203e473681011326018c2558df51fc200d4729819d14c606346214e9d9d3a3dac07e812715ae2e147298993033a2fea7b5d00b1cda0f840f380351ed607047558ad709da1a7434d872919620efc2558df51bf230927b5c55f03ce3dac7c3500b8bf2308c755c3991a2110067558400a00b02346f2c1391e0505760ae81671bc93f860f98ae29f9f17e40f98c409cdb07cc5c84d41806a390a698c3650a752a5e01a8e6c952b0e6c13f47af826e39da376ccb90a423ba22fcc03503f601943568cd50d5e1e0c3b0807917f6062c2fc83f909323d7462245f989ae00d42a08ce9201908be24c83f8829317e41be8324828f186c6cf86410c8e24ea03cc07909d601840a482370f5e021c11d8f7f028e15647fc83d70a7214ec27884cd0afe16042b78579083637dc316900b093e34c417782f10442)))) (q (q (ReplayFast.packedGroup 6 0x18542b083e30cf20fe2058c7b30d2d010e2a5894b007a0f8c0378ca70492054c4a3804311ea098c1378911125e0b6432b89470162250c0d981990f4a1e442a6851d051906662e286970b1a246c05d8932816306bc29081988087054c4a3854b129600f41f1806f194e11fc28d82491e3e017416e808d0162250c0d6804304ca244429081990c6618f432a894f127a0d947618d21123506662a6878f0eee1e8426385650b89010e23f803d07c6054c0e08199124a017478f851b194e01bc2a5894b0162250c4a382dd0fd6079c124892f04fa195c112834b05060bdc633838309ae1c8438e86eb0085066625f8367033102c669c80b082a7152c4a587ed07c611fc02e8d031f862492058c19705ba07042d887ed0492251c0e582c7056a0b040de81bb097e02bc012891104fa337c49288b901620d4c1d581530506246c31988db0dbe1a5a0e5c4cd011a15bc2528941033e246c65182e1039534e612481a9035624441338265128e072e497865719ee0a344a0851d03963d2a3c6c19f0119152e23f8f2d123600f4653851b04923c7c04d8d3911ea09c4131826f128e244449782cf1aba250c29083b112823d343ba87730e0a1e347a7854d0a960df47da8c109abb0bc40d981d29a733cb448d808d1a43067c1d889409a0700f46538273125e158423f83f7127a196417b8c6a99d3124c6d04ce387de01045e44cc19e3e309a54acd990f091b9e54a86e7198133766cc8758995b00a46de8ee8993714ec29b81bb099931163948d7e98871a9c7544b43827a04046818ee28d1f34e46568eee8beb07d46e045d587c217521c5c4091ec1073623c847d088624820e5c5f50a99010e2da81ad03960734385802d1bbe064c02180930d1d0e1e64b900718fd0aae1c582ab070d2cd62c78a219a421a5a4e9c6410c8a274a503cb4316690e8e1e88a210746281a59bcc6713f207d459b4c4195ea30fe0e3808c9873317461ac4b301190f4630d83d0985f05e47db4c2983d23c825fdc3eb1b852f260f78dd89723178c1ef4b3d88ba3192571c0490c4a031e29d8537044a13040634a65892a3682531c087047637da4b7c13912dd298601681c700a9297e29b8d151b5128961f88e729447366c35c49e58bee17f463541d78072075a491cc7b189a152463f44b187aa1c7c2588ef0924314cc1b7862a91830db411f477f874628842c9c3a30b250f463bf8a2107460f423bfc63d0c8a18dc50445938ca228921d1c6570c820e8a1e8c63d0c6a28121d1c64d1445086613482e91f99062e08b8e48811b023461a416d82563c12046c18b17f623045e48219187e0ed41d1813d011a1ae41e8816d1722326c571416d8b262cf40b68eca811b041410c8c3f027a12142c98b3d007a1b446b58cd51e063e0c0b7817308a23fc404680d9061a100c3bf80be9183062c8078bfa831730e461a8593167a0edc78f8bc90746126c7fd818b1fc5164e61a810f0b2522fe1cb81908b270ed457180290746297c5318d470d4e1aac35686f919aa1c3445f84810b2522fe52f8a630316164e22884530b26101425183be8317086461f818b090a120c5fd8c451ae60fe4621855b09aa31023e9c6b11d4d1f2e35480291dcd1f2610382271c0d1e8e25585128eff04ac6174219843230d214dc22903da3f841c08cdc84330a6c59e821918860e8c52f8a631b951cae01a83b50e1a1a9c7ff43c1876e3f1a14dc3c1031615a410c8c430746137461a829b076a37722b4c12b0e550f061e0818b0e5600f403881e701fa08646218c39076e30bc1d184dd05ee36643a243c197920f045c88569002a0a6c7518c3515c61cb45fd86191f4d15a61e08b91031601c403781e70432310c26e8bc9185e04bc04882f71efe3b7c787454f89aa15147d243c187821ca414d43c18432310c35a8e6318710a6e5e48e01186908661e0821918520a6c07e818b0e5601cc5e48211024230ba1e0c21918520f0459e84fb8ab215a2277c3570f663b121e0c3c1188230d410c85f918510f0610c8c2909c2062c2a983c10efe14421e0c2191852154c2f784ef042630bc1e086070b3a311467182f71182248432a8922878313bc10c8c29042630bc27d83c10aa613840c582f719c61f542ee86130c4a019c29d86a7044a3cca27dcf3505ee1f4a277c5ef07820864614855309c2062c5328a611bea1f243e688bf120616941ef85dd0a9e184c62288c1067a196c47e43c1843230a42a9818b03ce3aec2f788c10902333a10cc7a3167a086427d8bfb074630d41da80350f96043c72e86a70d561ab438686f919aa0f04201849101d223140c880c1088e3cfc46543c189a6062c1e08455095617bc2778c410aa214423e5cc351c1a2f223d1c21909f62fec1d1818b024a01bc5e4801515c630d47518b91008238043938cb11e19086627d8bfb031603f410c8b3d024a04a45e48c2f01221e8c17b8f0f0da61c5c1918d7318891e8e0f58c2e8eff12ac4c98c34843301843bf83dd01fa13ec5fd8249031607b403386a70d5a33543d187cb04320d140938bc90aa214442558e3518691f2e3bf84fb17f61f2c2a88a6114ca062c2a7844307ba03f41d18ebb1d6614542d28c350c26049c7c7454f8882110c1ee86250a9e279428a85370c0e3a0a3d1c3a31882087426b87cb0e191dfe27d8bfb01fa1dfc0c58d5d0f462cf40f680670d5e) (q (ReplayFast.packedGroup 6 0x3d0a1acc5b506b1199e333856d1ce50d660d783588f930b8419983a88ec734ec7cd41bb8a6e06ec29d4197822e04745904025832e13341dd802483bf1d8c2324005840e089c3e484d7000a00040ef8cab1e1925e66ee897916c5284e01a8efe93f7284c50a864d13f522fe6fb80e5117d3b9e2a98eba9dbf029414b4247848e02fa76dcecb0a2d2cd61698b348c0318043038d789d9718143068d789c7317dc71c4eb38122102470087270e5a32bc30c8cd51db53a5e0d785290e351c7638e8c5c9be310241da84510e9e1d4c38686f909a637c4689499b891a333a4cbc015132b099c66f499188ca089430d853a8ccf199c315498f86720eaa365cf6f0d96344a220c44107bd262e3cc874e8b2316444c789910c7e262a2c8c5911336191c4ca45918c8219644cb44a38b22128a20cc0350831332e1b6815699930f8466544199c3e10623bcc77918511ace02084ed0d6633226a9c4d703f2354a744c15706e214f4741c53b094f129c26646df8abe0f8436f8cce9a0707b47e78f06918f22f44638259118505960b28ebc8e13163468187090b890e1632c83849ce70bb465e4e6386ca36a21c2c2d902d20e146b74e538b2a0c6c14a4c43888611da541c3431a01296e331833707510a962d182a4854f168c17382a6949f0cdc33983a886630cc41454a2993a229ca513c4bb0a2127d626e83e90e8927464e88a6913ea126c51349f593ea123453489d1144f333c54149f59ebe27445348581057a13344fa8a8314b629fc04b8f69151628762a58c4293eb296c5348a39008629fc7348a4e93a309745348e5307c60af415881d3145216042b984eb097a010c5138a4f011a27445458ff907f2296c2468e6914fd274612e8a79077e1c9c26a89d119d23d5453f49d184ba15cc1588289197a2a3c2a18fa913ea28744e8820b1a09397605b80ee9ca729a42fc8a38947f13541f887448a9b07e40d3c1930966135c37a8199034e1cbc188854c946308b401981f30ee128b670f86a6941b12541fc46838c4a1a0a4dfc61d0eb926d612e83f88eff0f443bf8a0c89f305fc042425d89f229a412e81e9011913e604689bf03ea097612e89bf05620af415f82bb04ba13e45178a390052158454789b514523ea45394a299cba02324dfc55f150513e6539825d0abe02344da825d0a82010c5418a4f09aa12cc27c49b59ca62a2a12ece53151629a415882bd03aa38cc4da855b04ba2a3a4dcc23f1b05097615d857d1ca626d42ad862b14d2097404649b7847e3dfa4daca83136e0aec72982bd047e26e46c181371472043c7298a69137e26d451849bf94d2394c47d86af1dda1a440068cc5151526e64dc8a82936b26d451449b9936e0aec72982bd047e337c00a8ee51b0603f409b8a69151629e44dac3b707d23a22032c029136a01924dbca69147e28b40208e530a822a2c719822b07e23a5a4dacdb31b7126ce4db89b9062226fa12ece530a820af415d8229185208fc4d189b519b6143437d89b30c760972729c551150615647294d658bfa3592729ce5314f139762598a729ca729a47298a2c9bab37540464e53811a37545394e499c56023271ac7ef0c821fa2719cc3f1ebd249608584549237246c18489249c57089c7c38dfa9c5311d41b880d50c5a15ec20d435986b2032c3854e07927624f431a893e9beb07bc0fd8b3e9bd30eec25d4ddf8772103a2f6c5ed1af1290652083b09b9718d447b4b2386c209b41d74a0786ca18b24e1c3650cce0eba4bbc9771b9525fe0858b2292df04144b7426189ae09824bcc1ef140d25de08d811f177502b601880ac91bb25e446e844b088e25da4bcc9c3139a11244bf48dd91ba25e26eec1ed140d08ce164823283ff07fc5a74ddb820a043c5984dd98c9623226e5cb2d022e2c8a6e1c3d307b61462056c11f1d9a38cc056435d88c20d742e947678ece122a69ccdb11a7226524e0c63f138136f646588cd0c6a23226d8c64b0c72266a362cb630d8a2d026cdc06f043d27062e187b38f660d5a49bc3e50a2100260048dce91bb270422689cc91af0f5423d48d591ae24dc46e845b11a935fe0888c64926f117423089369abb07dc7fa499d8c7e267269cc635132d34de0748d2182222f5c08f8b489a07118c77b49358ed22d3a46bc93f126a118c46b4ce198ba04345a74c618bf631846334cd182220414605450b8a1612da5a2c1f91689330e31a89ce92871134225887a9283025c5d04911805238aa46dc04d01091d1e16e87468fa700bc1f78e531c1a018c355869f0d4e32c477a47598fa61d623f5c1171a6d1e962fb8d768f231af47ac478f8ab6319a390c3eb1de22b8c20883dd1bd11c7604b8b488dd700bc7148d5e8dbf138404382371ed233dc6c1853b01661442063c04907d6031a0bacea9023605d22c5c58b0b89148e291863d06b617143d986228acb178c314454d89ae3c422a5c3b51f0913162048eea848b06c4122438380be33420ebc10b03ad0d4e19e86148087010c1a985fd070511fe2628cc287070d4c01e851b07c6010c2fd8c9706cf1584117435388fe00f4021851b18ce17dc635856109323682146c57f0af21112131c56119d1072e8008780837b3ed46114199807640220a9cce104f9010e021847f007a146c30a856102a606640de86611b4106f624c8684833318541f1867107f1054e23f803d0a36) (ReplayFast.packedGroup 6 0x43c6ff43b38a5e1322118c2b504610ace1ed83bb1e450a2e2dd85db1af109be1678e52843308643368f1c848f0f6c77b82e9164614fa121ceeb108d067e1dd859f0975060e2af826f03060f6c1e982430a2a144410a824703ce29d45398c5d18fa02345a7819f024614841598e12848f0f6c1e9826f0306090c28a8215077613241d98c5d18fa02345a78033024637f44078c731dc204c2121c0570306290c1dd84bb0a1e167c0d1889d10c6090c63e822d1741090e425884d0c92213a0c1c26f00ae0f6c2a984f10b9629cc44f81831eba219444d86a3034615b4503836510e1060e44f85cb14e609bc62e83db0aa613c41e983bb0a2a14440f382151e7a02342f78b4f033e043c70986af0e2e090c1498bdf03061334160828b048e359a0c1c1e700ae0f6c68a85390a6e0a2c1328183048e195443a489f8b9609bc62e83db0aa6015c1e983bb056a133429c8dc50a6e08945d0889d10ca14540f38215011a2d3c0c9810f1c2632d457e489d87b60f4c28b82650345226e1ed83d30776227c6bc45cb87b6154c27883d30776226c44e82b50b9613346bc8537113f176c513489d87b60f4c6778cbd0b3e144244dc2b10ae632f2438c491075521962ed8d0a84df29d42af826e9057227444d864d10e109be5398f688307006401085db060237ac12380c3018a21b40c18130833f079c02b8895033e21cc137889f0c82228c2ed83011a02091c42c426f9e5a167442c8d790bc2091a0cfc26f1e7e20ac0cf88588347068c450889f0c9a21ca431c01d04ca337a408c08b0fcd1a8e351888f1122192444646ed902a204432488128d471a8c450865511491a8e327864b113d0c9607480c2848f015c184883110c6191432b88671cca2192121c5ef00ae20bc19288590c8a195c42f8e6510b5069e0d386450cae229a0d3c8790c7a21d20d1c1a310ee192443a41a38cae1944452408b8fd219243f6405798fe015c5b3824704ba3d841218c59034e022c1ed83d3184e2c5c5488c9703463b2c28c84ab1e41091e12181a701163d841ed83d3184e2a3c5488c971db6068a121c1a701160f6c1e983bb003a325c04b855f0a2e337c1b686df0fce090c2688b02834f091c0d385f918fd132e09f8e40848f015c5b38c59040e022c3e6423983da00d41138e26800b0fac00241a39e6631640458f6118d60eb47cc40e38046006400e80210fb9022e02b8b670116100c0f384f318fd022e7c381010116015c7b0812d0f7d022e00c80210346091c63f81e713e61ac43568d6b1f0e132c35180350d561a7c06c8ef3011612041ec84851622355c1d9801d01c603ac66f8a330471022e08080d907b20ecc00e816f168604dc0458b111ab628cc07180eb047308e44fa8b1a8dc33f7c72381611bcd1a8e3518c5918fe079c4f986ab0df213cc20181a3003200847008be9048e03645858e311879132e2658c8a8d471b8435144cb976a3e1c6a08c7e834731fc0d1854109961bb41dd8bc309a23fcc0d3801d012e02146a58b03904a3262376c01d19be2f0c0d381a3191631ac0f38f6117fa305c5818ba719063c043538cb10e661bb25fec1a7012e132a5e1c1a7099631fc5e18237012d2f0e63f801d19be025a4cac3ab056a1332265cf61075a31646358faf1f0d068e0d18c59099631fc02b809716cd068e7b081a3184d1a8e02b8b5d18e2025c265c6a30fcd06ce0d984ca8dc315041dd801d0dc2337c0428c9d1fe613446a58c8d104b1f9428f87ee8dc331c402b809716b91a8e00e8994834f015c5b341a398d63d841248f9a80af3d840d38057104a02761e9801900e201bc28d8f2480af069c63f8f6107663e8c0f38215042e31646358379183e2b6c5e18bfd008e00bc0e382930326068c37086e50d121a8c3978057013a0ef27d1c3d3003201c2412c3d3003201c40d3821518b207444128c3f162d330604883eb00923932622c6b5188a1ada0d3cc7f07a60064660807103ce08440d38c6a9983316458b8c8b1baa325a5e1ccc11785069e64b81a70119311e0f881f9188d3e6e1d68fae9f1f0f4c00c8071067201ba7c3cf61184d3e0e00681a29ed30f6c1e982131db53d8658b8f6918b231fc7c3849b1ec2008c00c801d00421f643ee8f830d3a322c61f8db89ed331fc7b48f8787a6126c1fc8f6100322d9c6538f851a1e008c00c801d00421f643ee84470fd93e0e35484491a8d36fe61a8dbe9ec33d8400c8f8318d62d9c7c2c1291dc93e0e63f8f611d662d9c78f8bf49d6704247594f698936333c03c8c969ec331fc087840308bd115666b84549d6700e475949bf890e26fa7afc55b1ad935c61f0855b1ae13cd65a08dcd16c92ee620481211e69113e241844e832f3d74264411d977204740cb4f5d837633dc29b4f4d88123cd676c8d12938b275422d89c4989f313c1138ba49e6731ac1018c58928325045cb4f238582133468a4f2183da1baa788c3ef17913c3e1da87449e1b143433786149e130d8c0bc83a6942b028c50a4ef785d209d469e4ef586e6150412c88f097732ee40cb8121163d3bae427864d1099065e775811b032d3bae5dc8b2a9d7f0d8c1b08d82869f032c1a7870a9c9f19cc7394e17819a3afa6eece1708c90da633a8d0e86630da419842fd865a0bf269dc2e904de0ea2510c58f0c7e2882655c5a11ce514b65c8852c9643393c0454a1585a2))) (q (ReplayFast.packedGroup 6 0x193c41f40c580ae00641cc80c50a3606fa062c057019a0314189838f065e199c062832f07b60f4c0be82650a7233f4288817d07320882189c8a30c9e224a0dfc5fb0bee319a0bec399065e3cb40be8181195600640108da682fb0e6406683db07a6031428b832f1e5a0c5418086a302f9031603a824913a20e641c7832f05da16e4066802300320074010819f04e609b413a8dc31f463cb4062831302f20c541d981bf0596035c2108da6862b211442f831f166d0c4e00c80211c4605f41808845102e0c8459b417d86260c52062c32f033e0e641398f2d1f46370c1c7817d03020cbc00c8021031212fc21a8313018a0c5659b8d2110010c4e1898801062a20c2189c321062620120c1c1830fad0cbe0c187d700ae1fa432580cd0046006400e80210fba015c32582c502fe1f0c3f780f105661f52167c1af0f9d0b1607181850f7d0ace1b285e6819b03343f680570c6a1fa20d1c3db07b20b141af85ec819b015c0668437034618dc31c888c834722843218890819b015c0d1843d086e10c43fd842711221e5443f888510ba116c06680a305a218843a6848907f9068e02b8639033e068c176861b07b60f641e98019004210f421b84310fee109c3ca887b110611dc42a80c301462fac30e8463128617dc6c68bf3103a202c28c8553185d068e30d8057086e068a0c1c7ed00ae194c15982cf065e203c0c189210ada173c1a742cf85660d0421b80570ca60eec40788491c520d3444185b7069e1e542e78cf110aa16844458281059e21ec0d7843d0fee033477c43418566015c329832f109220741a0834f869e067c444434f904e1e543c6885486830d3402b865307761e542e78cf110aa16844458281059e21ec2da81af087a1fdc69380cb197d0cbe21b82b283570b5c1dd834f06b206ac3f28cf10f8d0cae19683008567148402b4243877216bc20741a3901e21e443b863910d901d630881a300ea16b407e80190042069e7a280c483471e5403a41838306228432d889083071944329888c80eb1fa41978074811716a4145407580ea213c02b407580ea16b40d3808b0306015c1dd887510c216c414182b3034621dc63d83b30b1217c4325882b10da1c5c40d85cb06e238a4237851d0a6621ac31682430ada06bc25b886f09421c6c6378c730eea104c3a142b3811621d403a818300ae21c414585a9114901d62d6808b00ae0cac43a88790c6a21dc1598075109a211a03ac05701160cac43a88790c6a01d443b42b3856616b2195c05706820cac197c07511490cae02b834101161dc42d680fd03060cac43180fd0772226c2d38865081d0cae0c18614834f060c02b8c2b034e0d042f08d511139069e02b808b1856069c2d680fd03060064010887510e621e431a88770bc20cac6a88853018a21a4052861519f20cbc437889510651dc642b8dac8e2f03c443043418e2e193432088a8856703f41594075830616b407e808b00ae0f4c00c86150682229c03a87710c8220ca453c2890b520a2c1e98019068201d43b88844914b2134308489f8b76176c12e8d78909b16b407e8019004203142d3808b0306015c30788650bb6215c426886c90e3097453b88730a9228a2308c8710b590cae2d485e106561842431c3d300320d0403a8862913703f400c8021113522760c185ad01fa0064010860f0b52226e0628870912b06845e2487181fa0f4c00c806f108d218e3b8884090af215c4498641111d215e32c8647114d213e32687ec909b18fc43c45ad8b5a060c02b85f718f516b63df87ed030618541a2884d030618541a28fa2897b16b425e48438776167c25e48158b3a33fa376c5a11bbd1a8e02b8019004202f40628187086a1a8a287c3db06670d8469842b387a60064037421987a600647c7807104e60eb2045c18300ae006401082191f1e218c63d808b0566213c199833b0a1e061c05e88568a1f0064010850f1a36211a287c8151026192c40542b387320ce419e81851bea2104421864b1071022e0c1821901160ce463d8f8f1a321f32045c183011608647c7850f04e60aca287c183011631ec43182191f1e015c2878df50f99143e7c783330676006401087e90fda1efc31a89770fde02f41758d3c81171f9c10c808b067a1bb47c7818312460e64159c50f18f5022e431805701161bb410c8f8f03060ec4159883e8ddb218c10c8f8f00ae0064010833306720cec35186ed10e202f40c38101169d21c67c7884690cb006401080bd085e0312431c219109e0ce473985a11f1e008400c8795018a215e42387be909f08647c78183109b1f343b8cd1918f50ace450889509ea2d440f98c3684330acc10c83d3003209cc038818310961f321d9c3bb076508660c182b30432313457e8c3f0f8d08661dd8cf1043209d42b142b380ae060c3f3884d07a6006400e8c7b18de31742a18c7d193a213c5d082b307d60894132807115fa135c0fc8b4f00521dc2427c3d31ff121360c189230fcd0ace1ed83bb0566265429c484b98be07ec5a24847821e25fa287cb4f020207ec4004101820230420c1c1830a1e30fc57e44f9803a13e2298c3bb0a6213420c1c18318991c6638c819b033a215a407c80f1152191c448480f8ca618ec4494717914e18ec45245cb80ae21dc43a86350c9621e46a5886c8a7f313c11682291725148632687e88a1f1f1c0c181d089e3) (q (ReplayFast.packedGroup 6 0x274405f81850b4e0a2c3f740cf813a02fc1dc81850b4e103c79f8864813b02fc067816501aa0a0c04e8cec81ab03543f0416581aa02fc33c87e081ab03540678ced017d02de05b8164833b190c3f340d5819e02fc19e83d3003201c40c28d090b4e06740d98f7d01aa1fba0d9c6630d8e0eb206ac0d50fcd067605f86770431035632187d1004a1f543d980d4830b03343ec41658b4e377a067c0cf02f206040ad80bf067a03f406687d9058a1eec3e187e71a12169c6ef80cb0fa2026c16880e10d921ea406a86330c8637ac2ed87ee81ab02fc02b86970ce61fa2067c179030a02fc19e80fd019a0f6433b87d9058a1f0c6f58d090bc2176c3e88d0f0faa1fbc23d87cd08c20c3c632401f8776007c26440cd819a02fc1dd802300320ee400e802101aa015c0b285bb0bb60d940df80cf0fba06cc3f3819d0caa1614122c59d0fd106ce28e80bf0bb616ec1dd83b904ba14bc2c287e50b4a16742d487e30fd21f443928fbb1d89033e05f816506ca035475c8459019a02cc23587c30fb6033c21b87470fd1067603a80bf05622744124825507520cec3e6416581aa015c05f87ef033a1f9c31e8164835f1694285419d81aa0c8402b80bf0c7e059613287e881ab033405f80230032007401086770cc619e433987e70fde1f743f482dd0b1a009429189c10f9e1f541b08fec804b035401240cd817e0eec0118019003a00843e380cd037e06cc3f781650fce20940ce86330cf219cc3ee87e90b1a170c3ce87730f6a06bc3f185a515162a3430084b6835f06cc3f280bf037e1fbc00e8e970e361f3c156826906c2091431180d50109067605f80570c7a345c3f44165817e06fc3f786770f12015c3f4863f064103363e380bf0776059412e8cf10cee1e2412380570fd20674066828a833b1fbc78e863f1a3e13e43f041658f8e007c287816505d202fc1ed83bb003a198c75c83af1d46347c1b4416587b60eec13a826906d1033605f85a90b4a15ac13a83bb19e209740df866d1d8214741838f8f067a0cec7658979107a20bc416880110760b4c0d783490e0e1c6a05fc0cd076602fc1a7835f033a008c00c801d00421f1c3f6835b0f9e14c43f281650cf6199433e88430fba1fbc3eb87e304a60b543e682b30f721ddc392851d06020c7418682fd0f7d0c0615987b70e0a112c18087be85670acc1fe8f2e8603111c3ec86ed013602ec7a187d082cb0d3c3f683b30046006400e80210fd20c7c3eb83010f7e059422587dc82cb0c7433487ef06a211340b287d9085e1eea180c34f06020c8217ec7d505fa0214120432187ee1f82180c35f0f8e02fc1d9834f0fda0d6c3e7831f0fae094c3e6819d090235143408301065612043eb87e90faa0d2c2238ebd06a639843ec815b06ba0ad472e4301860e0c3418087d4863f18cc3f487ed0b120d7c3e382dd0b8a1e743da834f033a008c00c801d004219ac33f87ef0fba0acc3e180d506ae1f5419387cd084a0c84183831f0f7e3c2417087d0884b3414223844b0fa21f6468487be864f0f4c00c832686b718cc0118019003a008412687d70cd619fc33e87ef0fba1fa41ad82dd0b1217143ce87b50566174c1fec0d50f850c9e19382fd1b350ece1a7855b019902fe1a7819d0fda02fc2ad83b10fc6315461a8c4c81ab116422d80d50fb50eae2c78298804b11843e1401f87b6006400f801d004206ec0128536869f1fb41a780be82b320bc0ac884086a700741a94399877612f21c7cfe70d2d0e362318d7e83670eec0d9436999e214e21afc19d03a10a6616982990d2d03561dc80d508350d760118019003a00843eb87dd02d61eea1acc9790f990d4e4608240833b1fb405f8561069d066e0cd819d0fa23a343f1434f89323fca1a6c02f1de50d262cd8ede86830ee4220432f86ca296a18ac2e7149d0c4e1db89f482fb19140be4311806a0efa159c63906b90a6e1a2836885230bb44e142838cf20d4a132c59d1c9d06fe1b28fd0817f17bc05f41a980522fea0d2c02b0349013e1f58ae28003000402741a782f604ba0d1ccaf1f89061e2a3829a830700c4654417f876a3a920bec5410b2503c60868f1281c703fc3b540d7876e3a2a066c7ed017f015c05f80cd0046006400e80210fd2192c3ee40cd87ee015c40880bf886e02fa062c7191052208c0d08820817f10f42188057018a02fc3ca88550c9e216205fc291017e060c1768057019a031418989c30b720d941d58075049227447b480190042030c06b887b0fee028c4a185f71016263c0be88431796068444440d78c9e111c43e40c5830602fc06680c5112610c42238880818b0bb469e83651ce615b42ac862a817f060c19780c5085a02fc07180d70afa124431840e3819a1fba06bc38d060e0614010842d030e05fc17685b9003a109406b82cb0352179c3ea879501c62064078880281c7038c07887c281c70a0c40387ff0fe220241aa82d1019628542db8cbe817f06140108019030e02fc1e9806f0902348416240c5865e03341ec83b9018a0b0c15d836506c60d7c0d1838d1126219c40f847b0b46106c42f888706222cf2062c0c5065e0bb41d48019004206fc19c87c9034e0ce419786ed01c6112c2238806837f0cbc0628fa3033e370c0df812712f220e43768447106906fe066832f018a067c6e181bf0f2a0d220dfcfa312f20acc422417d9072) (ReplayFast.packedGroup 6 0xd0c154402581aa007c02b864100de007c02b80d50c820092037c01904ba02fc3fa808b0ff9009600f80bf01421fbc3df87d10bb62a0a010c01904ba02fc01087e9004a06141454025803e015c06a86410fdd00863f4859701aa006400f8057003a02fc2e3879f0f4e1c1434a84cf1e9e0c1c1be83190042202414d88368043006400f80bf1c2e343c3f94019803e015c00e8075017e0064010806f0fae1f9c3e880250cae02cc3f487c3085a167421d87d905161eec06182bb0146057c75c8491148901be05f82890b520a2c012c01f00ae01d43eb87e70c8a1fba00fc01d017e0f6c1dd83b90c6619d433080d5003e130429b802505b201bc14485a90fce1fbc4128351151a18042c285d10c3e1ee43d0858b017101be00e80bf0cc21fbc012801f0982035400e80bf0cc219d4319835100de033404f85d90fce1f44412838e80df0094319806f0fa202c406a8351004a0b6400f84c1003a02fc33086750c661f9c41287d50c3e1a5c68685670f3a0c5c3b987cd098e3d04167406f81aa0d4401286330fa20b641848d0c804b007405f86710fd1007e00e80bf0cc219d400f87e4804716e42df401d817e00641e9809d00e201bc1a280750046007401087d70fba3fcc2868f0d02ca1fa4319865f0b6202d43e8802505021a5c2f083311e821e7425c87c30f9e339c3ec82e503561f6c21487ba816b02747f980bf07a60064037807102ca197c3f780750fae0d1478687e90c6614340118021003a1f742d480b50176185c3dd87d90ba206747a4409d817e027405b859d017a015c3378ff281730e643f140b78046008400c801d0fba01d43eb8249017e1fa432c8057016e1f4414485a90516158434240b780ea1f5c3f482d90cb202fc34b87a90e460e2417f87c30faa0cc43df816906320aaa04ec09d1fe5027e05f87d50fce3d0412887ce813b027c02b80b9013a02fc337865f01aa03140998075017e0094198818f016e10a43f487ef0f861f640df87da804b008c00c801d00421f743f487ef0faa009427787d0826702fc1a182a2818b067c06a809f017e02740628343017e16a402b865f0cde09741dd83b91946068415c86010b0a25e42e888411042211441c883b033a3d2a062c19f017e0eec09981af018904ce04e80b9013e067c0cd81b300ae02fc3378159026506fe16c870882b3015c183860b12f205620d9c0b900320084192419b80ae02fc33780750b4e377c05b809b024e0bcc0cd41a18776142a0cdc7e90f9a1f443e3819b0755067e05f809d068a341a05dc0bb1bbd06761a8879d0f6a00942d9409f80ea06743eb809f0fc1067605f859d017905961a28d0e8173059405c80bd817a1f8205cc057017202fc7f9866f0fd103363e682570fcd02e60b2809d00ea02fc2e080b900ae0674066828b0d0a15040cf80fd0bde0eec1dc860b0c06294c52a8a3514ba07b401a8f26833f059405c8057033a033405f819f0f9a059405c8057019a01d42e080bf0516341c342419f833e294c5948c490c02083c602419f83da28d45958601019f081461140b98b8201d405f8771019e0a2c32a86590171067605f809d00ea0d7405b80b50fc21f5c31980bf05b2058c3ec87d11ade1f0c2c6879f06621c143ea8309052e026c09a83450c160d620b2c0bf0b3a05943f487e100ae01d432c87d682cb02740b280bf030b16a43e84165817e182409a859d0fd2026c05f86070c1218cc2d2858700ea1a5c14c82d30f3e1c14111829702ca20ec18b886e82cb06843e6409d80ea02fc00c8021013a0d740c881650c6606142c385a70c1216942ce85a91c5a181c08e87f1100e2034409880301462eec5e084b3053106160b28075013a0d740c880cd017e0f6414587e10f7e1fbc0c280251aae29620c2c3bb0772180c6da41658fc2015c05f80d50cb205941228647019a02fc1458817089222020b2c057017e169c05e40d580ea1f5a067c07510da02fc3b8888f0516195c12e888c81730974439409d813a02e4066c25d1fe502e60118021003200743ee80b9017a015c03a87d70f7e05a418380bf07b20eec1dc8603051616e46ab87ef0fd20d44012838514b21f640748243019d02f603a87d7017e196c32387e7113e1fba05cc0750fae02fc304859d00ae027e32c87e8813b027c69b87be80eb01d406680bf0046006400e80210fb202f40ad80d502ca02e4170832f0f761fbc04e831507521fa4319867905be1f7401287670b91027603a80bf02ca0b8419787ef01aa03343ec809d0f7e0f641dc82c306c610743e1841b071a1f6a0b2c0bd017e03343ec85a7013a033a06ac0bd017e03343ec85a7013a0cdc067c0190772008468d840e817b02fc04e87bf00ea0f4c00c806f1b6a0ca419d87d50f9a02f406780d5075e0d840ec87ce81ab0ae47658978819f02fc06687d90b4e02743df83d3003201bc6da80bd05161fbc19b87d1060e008c1dc801d004219e433987dd0fd2103c169809b144102f605f807505620aec12e83af0cf23fca03ac3d3003202740378075074a0e6c04fcdb50f7d01d612480bf00ea27440c285a705161fbc0b280d504ea09cc124807513a202fc0c285a70516033c02b8019013a0eec1dc80210c7e1fa42dc819f086a10842c28c431e7e031405e87bb004a1f443df809f178d059606787e081ab03540678057033a1f8206ac24900ea))))) (q (q (q (ReplayFast.packedGroup 6 0x232264c4b309ed131e39d86b51d4108666368c6517ba086461944bf825208447b842d7987e23820f0c1e105ae024456441cb8a9e17f40e540ab824202aa1efc3f107bd12f60868d4c89730f7452f4415805e105225bc3e10ef912c61f08ee684670ad411944ad87c23aea0cec3e1033902ae01c80aa86b310241ac44a599663ffa231c3e108c511ae5ac80b9168d118e2ad8a0c88c31ad439a84b088b70edc1f8810f1ffe32b43538cb10e1a149c3d64455987e1aca12dc37903fa096a229c24111a1114674086b482070de409c810314462892226c5611ec5112e0078e4c829b12440a643d1881204841e840d588120352224c36f11ad11060518c7c887732dc04644318a961d3a216c54b1ba10e3e1c78ad502722ab2213c111020a2b3a212cd6918923acc5e8412382461f4a211c2351d8d02ce02083b50165058626b816088433f94700441d986a0efa20ac02d00562f12207c69f1c7d10360fd875687fb082c7de4161820a07e40b0438f82860e3a1efc4dd14610f6e0fa808c87b302e46314219876e08620b0c1611ac10f4e10a83e50a3601cc01e812e82c30bdc66e40b983f202e206ac0910072041406a8d131bc2058467243d18bfa0f3e76c8e7a879739e43538f2887771af43d743118c3a0c42011c56b0aea103c01143b98bee3efa1d9cefd1a250e9608f83a4875712cc37343a58bee1154691430f9d66075c1ce8c48853f0a7c18743a39f222c9a033ce9300cd0e6e5cb8c571b8202321ccc0e9024e06421c7c13d15450da61da83691b990e3661a88ec87130fbc010c02900410e166b180b88707277412689e086fb01243f54371805237ba1b4c6bd147d0006016800086cb152c35343638a961a821b0c5650c521794099431184520d82050c3b50a8e0fb4050420f8f460c42000c29303e2083c17b81091b1e1b4c00086ce86c313741b08c28819309fc13d81b10192074a1b0c78b0a5509567128cd704a90d7e1f8819309ba08b40f88dce86bb26f44e989d4862b280418a434f91e20d7477a834e86bb24ac126890e859f0414167435b987e2c52119c2bd04650d6601c86e086af16dc20a4197894a065a1a9c3b51ff50d463198c6084670b1c11941bd837a30421a7c24f121506ee0dd8537099a0d2e2b785790c250d267c68dbc866727a44ef863b13cd08f6199823c8653193c19441479b3e051c805865912990d0e46588c50ca6230a198cdd911950cbe4a289490c6a251a195c8c311921904466431986320cac32b864512990cae4a2864112910ca632a865b14110c9e193898d12fa09344c14327864e09441278974864f25cc12c8980864b27ec1928a190cae27fa192c6510c9e19244fe409d9eda0274806892c864323d46e588f2863f275c66189ca863b0dc403a431b9b6226744cc43179a72232a187c40d01810c2e18b830f06150c5e489831712390c66495892d0c7a24c211ec1bb047a14ea186c91512360c3418d8912862b051c4a4417d87a21dfc1d1817d0c92282a0c5c0dd0082062a000c6e50d7e000217fc2ff13750c2661f8c02860731740908bde86030dc475c42ff939a18ec4e742fd80821d0217dc74f02221e62010c04100410b96665808485bf041409c83ef090a360416ec6db0db21b343cb40d59a261d5406a420384061b0a16bc2f705ad0b662418ed485af07ac08883231fde1c5216acf7b051618b47ae40ab88120a4c7c180aa859f0fac02482ce819b07ac06642d3891217cc22942d19c163c1a139c065122209cc35342cf82720312162ce0f01190b0e2bd856d081d0ace7bd828d088a15c425d42059c3e0812156c4991a7d0aae63d8f9117e10aa66208c4885470e04472429b953e30fc5a04299805e3a1c1df428b858233dc68a428983ce3d6a143c8c119bd0a1611c8c5483cb13940f2428389560c42140c24914523ab213ac5b7079509ce658807a84df1aa43778d0284d31a9c766425582460bea123c219189107660ec8682848b00dc1db8049041d090e0728392843300dc107c1090122064c17b868b1b2108163938e0083cb110c09940b5822202d20eec5571d6d076622184e7026506fe3668e10816f02dc35a41ab835631641be8c48836708a473841af89be1cea0d5c3791b5d068612789da833f06142224019803214b20cec0190705066e00c8534830b00642ee41598032177a099c01907bd02be00c80ae81f7003437b81e4819b089c17b81431c5e1ad436686ef019a03ea079c3bd19420efa06ac40908a1033600681dc818b378c07b40bf9bce1c4c7d540bd85ee024407940bb8bd60c0a05cc3cf0e2102de3778c28816b137417b8d99062502ce26b8e8e816316f47fe40a59cae2c82051c229038e07a43bc40a189ba08a473f409f850a0a1c344409d8c7619044a5408b80920fac72680031c8501d600c8da9172218b2037cc350959015e61f8c52803f0c6c00f4025840a3172010c11b0995007e2ca826f0d1a17fa00ec4dd0e55006600e843700421f6400c825d017e169c14580d5003e38d402b402181aa007421b84230872008416b82d90ff1008605f8021004a16943f1402581aa006400f8057017e0eec01286410a16225a012c01904ba02fc1458de9113100862cb80d50032007405f8021004a029405187f10ff20a6c2e387f30f3e1c1426740258042026c05f802510b61fe42d480a11026) (q (ReplayFast.packedGroup 6 0x81649b819f055a283a079c05707c203cc03b8155055a2cc41f0855109c204e43e08133097213045af83ef1eb21adc39b83c716ad02ce1f082ad09ed015e0798057184602cc6104057840a03cc139805704d23194647804118a604e4267426984e609a463380cd18a9015e10280f304e6031c01e807702560ec40aa8283191e015c0e884e70272267a141cf590d6a1b348028041188a3d62139c043018d09a67ac86b507de39d2102c205166108365b18e7716cd08165af80f307de3d6435a8e7516c503ce0798a9f09c20f8402e8133051a0ab427083e10266154413984b8822715446648d0b095903ce54f8ad7018e010c03b815501e62c3c5778139020a0b7c1f7848518ce0b740958f9d12de126458c40f380ee055406380f309be2c32079c043076a2bac082811301e63122089c105090a010c095896f09321632079c98b1b75031e089837d01e6044c2a88205030608341348bdf0d1e031a134c0f318e508360798b4e840b03cc5ef80f31822031c079818b18e5031e08980c701e615442708af9157a387c353820515a229947668a9a840b03cc57c804907d63c5c55e40c781e62af407981130aa21384063826915f1031e07981130aa2031c0c18a9a818f03cc57c80f30226154427083eb0092031c57d8ad10c36391409f81df890a077a079c11306fa044c079849b0ba903ce1068beb040a03cc10683ef00422efa079c20d022615442cd820d17d60834102811305060fbc0178041076a3bbc35a86b70ea21b34394869f01e629245de8bcf149629846f281050e760efc04a81ad89463fc2079c3ef005e050c66c8eef0d721d7c35b87370d3e1ad4394855109c213ac28e80c71dd2186c0d682d5198e03ca16aceab176d0a0e1f7820d040a044c270855105aa2c7c7ac813f090a1adc35c87370ebe119430d853709820f1c592420d9c1a044c2a88283030608345ab428382260a0c106852b18310b561f0855109c2085415682d519910a0e360820484c3106470f81e70e4e0a0c66442059586383413081130aa213840c1820515390986089826106fb12342ea426184c22c147348ad284e7326c26682c100e90986089820d8aa213841024113841a044c63d418387c63d1a089c20d17be044c1e68261041a09cc6378ecd0d4e10842a0855509ae07ec0c1855284e7159c2ac83d704e5044e1068c1106fa0f3402081128a6b31bc210c59307ba387a1e6c42106fa09841068491079a148422bc45707d631ba22bc04117923132210c20d1822330463743cd841a2d3a130c20d17be0834639837d0d1e0982139cc6f04d3387c134426186fa083429a8261093608342ac83f907c62d3a130c20d18e60df41068eef0d6a1b347088c10841b08345f88261041a0df41398e0d16c61254290802f1c021cc435284ed187e3152139c20d06fa09cc71d8c1c84e737246114261841a2fc4106852b191d0836210826102b608341be83cd00f22f9c01783eb17a23bfc1038a4d14a209ca1e6c3cd17ce37545e843cd892a14845934261841a1084130844f17ce01840278bd1177e0f342ba42618842083422b8be7091a14840278bd1177e09845fa4457841a2c9a1dcc4570779083610684210b461234700872f0e5a1e0c66a85a507c614845328da30a82169c2d083b91915169e2048c590bee24922d2c5a116ad168e1be8e3b18361686700872707d63f52210c42117d602cc1be459b89360fe41f18b268843383421043a5840e0e92210c4210b3638043938cb118a637ec642459b86fa10842cd855909360fe41f18b5e8b3738ec61045959e222d02210c3ef076a1082295c1431f210df61be8afc83b7076c344437d96260df42958239160d14ae1be8aed089f01dc04b437d960e2b0c1be852b15da013c26b81ef162e1c3c700437d960e2b0c54f852b1c9200e41f18aeb08120df4566849b1a7e113a1bec40906f914ae2ac8a9f07c60fe424683e30ab20fe42ca8abf160a39a4295459595860f8c02e85948a57126c24c852a8b2b00e41f5855907f20ed424c8c35077e1c9c3998ee9098212e409984d30e19164e2468edc8b1b135c26f900318b21d3c6ce458b87de04fc24289911d29083661a808d041a34aa2c4c13f1f39115e3aa84568b0f2b1c57283d115ed06ee731833b03750a2e7ae828b00e915d65b38c7f1c1a2fd227bc55109c213dc16a8cc9042615d22c2c55109c214dc68a8f788aeb0d2c64d8f231d7115b66b28c6a8ad717a405d8132889f31642fb844e8acf1564506455787d60edc38684d31c3d133e17b84ce897b04dc25e440d89ae10322a9c00518b114d66718c4c88c30f5c1f584610a6338741e3452f87d602e2296c1271da1013e2aa86250926013a295cad9156e2b2c56d84d7007212cc0fa85f709f9148e0fd8b2c84f3070413c45218ab23682287c3e10aa2138466483450a21142e2a884e105a913e62af8da0833f067c09944f787c2154427082d50a2101fe1f7855119621cfc03f8465044a186c74844ef849a23aa0ecc55509260762273cc3518e50026113813f07de01fc35a86ef1cde004411384d70011137e113813f07de01fc6eb86b4899f089c35d87aa80130fbc0048e8e88f71bf412f440f91b2233c12c88d287771e0466a8e76809f013c39083dd0e720eec23d416f827204146c3816f0006103c36e44cb848225e447c43df87be) (ReplayFast.packedGroup 6 0x2dc601812b00f6010c71b899b082a2efc07e8c1100820fc42048c211c0237b43938ed519621ccc7aa845d078e149c04040b7811a04ac56b80b71b9906be4d4851f135904ae0028c24819b396c73b407d8932243203dc07b025608b41f8807b019a116402789d900fa1ad435b869f0e6e2cc45ab83f100f62a7c51b8143169d0336066807b16bd050e39483b7005e0efc1e38ef1069a06bc1de84a101b60d5a066c0cd0082137411683f100f6050c04086bd1e1e2d3a0edc4d5044503ee37b85f4801703ec00583f1089603ee26a83f1098e28fc00386d51bc903860aa845280db0fc411684dd062637cc17b80fa809f01b42488005009e03840ed802f03c2115478f8bf283c303840ed802f1c021c9c3988cb10d4a37341ad84ec83b70ed40f080391c021c9c6578231161202447b783eb0092076c386423187e213741a941e19e3e2b0a070cf1f01c22b0c700872f0f0607845768ee1089a023458984c9162d07865328af11dc208c2070ca65076a010407081e1046213e46b48247185908c6118830f0ac508c620484bf089a3acc633808d13ca042c1e741e194ca150478f8bd3097e3b845ec8bf709fe2f32070cf1f14ca03840f084f90849078678f8bf11d66075c633839d097e158a070c3f1076a135439e86f90dea023204bc62119f60382027c005009e033404b86b503c20fc470c806c83c301ec095c00516c9013e002807b16ca3b8403d8b6309aa0fc4036807b00ee0d4c5938141009d033603d8a9e812f01ec79a406d80da01ec5a7406d80da12440028097019a13e462640cd98f631f463783c1189a1dec25f844d18ba02341fe8c7e812f025c57e8c7b0492115a04bc24900ee118c6b481d1048214fc16b8b0103c22bca036c06d00f704ac01484a5000a2c5463e8077012e322403d80cd191101ee5448a6f00f506a672f8d2e811730441c08c7e80f700a47ff86ab0d3e1a9c65881a907d60d34045807b1b71047e6d98ea6806300c408f8e08844f16d413a42238a86371a0efc005191107660028c5683530014706812b006231bc22d8c7c825700141ef8b148247001458a40f784623f2a063c3e9017102ce1f68ece802307b401483ed1c363c1c0088e0280cf0fbc09f81df1eb1008626b8eb080130fbc3c88f0e800b019c637800900ce00842a88c7b000a15646264067804215442a0800901661554643803500ce322a059c021001215042a885590aaa08e462a8c59006a019e2fb840c8043019c63780670042138400480b30936333c70f86a71b2e13c457440b38012019c01084e11c3e1a9c03fcc111d522bf2033c07f00420024033849b199e314458382fd0119019e010837d00fe008400480f907c2031c2ea82ad087210ac07980b300ce3212079c3e109c2142c66485110a1e3f02059cad314ae30640918c0880cf0ed4033407f80420024270826080cf019c350402180fe31bc010800900fe02cc57f80cd80520b42059c009000a00860108c4d00ff0084004807f050a321a03fc07f18a201be103806e80ff01fc50985570d4d01fe5358a6715da1d843e581a880cf1cfc658900309a6162a012c761011900860048077012e31bc010849b07f20f5c06380e90d3201dc004809700fe2bf45168d5e80430024010802500ce14d4353406780ce304c7548afe80cf018465c8ad10a46357a012c44f00110086004844f004a0fac033802080ff01844254067801200946088c73001207ec09f811b00cd015e1f580491a5100866098c7500422bfa012cc0d18da0e2457c4009818e0024012849b1e3e015c2a88ccf053601fc54f802f09da1a6c2108b5680ff0024063806d9e3e2d3a02bc009018e3c7c02b806d0ab201fa036c0570012031c78f806d00ff088c0e8829b07621b1449a89a680db031c004802509363c7c2b38a9f169e1da401783bf0e4e1ca4399846116ad015e063800901d2126c34c8f1f153e2d3c14d89d90ed20a62027c0b90e39009600480c71e3e0094027829b00ae2d4454d8b3909c2154401684ed1eae2d2a02bc0250012031c78f829b00ae13842a88a9f005e13b434d8e1f16ad015e00480c71e3e2d8c027c009018e009478f8a9f008216545af40258012126c0638f1f01d21564667869907f20f5c0128b6115422d6463383ef02220bdc0a180f70d9e1b4439b86b9009d0096004849b018e03a434c8ccf1e3e2d242978024809f14c438f402596aa0fbc235400980120df4004804f018e015c0368c0f165a2ffc0b6802480db0024063826900ae00241f0804f167e2d3409f848500fe1b640828589055a2d4a02bc0b30013013c608804f18f6002402b80f3009e01dc03683e300ba07642b58615075a06ac49783510ad901b6063803d025601b40f38c4d09ae089c0668105027211443b240cd95be38ac57c400980ae013c079823d0012303c5ff804f004b0334603400998f608f41398025001231ca139cc4b18920bec6dd423d818e08361f1856881e7013c5a74057809e031c0218b4e809f015c1be804f01e60ec40e8820d04e630fc01784ed0d3632c46118139047909ce61f838c841b315461a8c03027234cc62841d98aaa189410681d8847b089c3b2420d8ec6123c1ee823c81e72c4c576808d1c562c1a027c0c70086015c598855916ae1084027874f0419015e063805701e609a627083e100ba04cc0b685510566))) (q (ReplayFast.packedGroup 6 0xb60f0808d0246019c28e8241005a071c0f481d113450786114806683b7256c4ab851f12b1072e1cd82ce81af1b2c167402d842e035c78f802d051a312465d82b2805b035c78f82170446023461486f10dc6048c116802d038e0a4c0f8416f845a380408140d780ce023410b82291852336c091807b01ae088a0a4c1e1029100de01b81c701ba3a14015414980ce05bc08140a78932076a009c013011a05bc0ca80dd022e082c14980a700ee098c0ed81491fed029e6dd874f0ea6003c35f80a68333010c116416f802602342598199008613ac06a816f05aa0eec264416f82b618cc131849902de05541d8835e8333121424480d502df010c16a826305a1053661f825e8027072c0a680130bfa13ac0b7826105060bf45dc416f8396053400985fd1e3e1354105816f033208c20b7c1cb029a004c1e88102829b072c26a8245047a010c1da82cf01f6042c2048f67079e1c9c2fb8e59048e098c0b7401384463c7c25f82dd05660a340c580910812064c009814c83970e8403d81230216092427581cb044630fc1d941cb8396102408143b382520bf40e883b112f50e861168f1f00f5098607d8f1f04c107860f081028533011c14c439b82163d321c4c57f1df50da62b08d6c801f003c7e4435f827a26821adc5cd074107c60f88f2a86af1d647c540d78df6035a188c4d7152a354a07ac00f01e9000e0018940861f000c79d42fd800634d217dc00315610be60018ab2828b000c0a242f580062eaa16fc00317450b760018aa685af000c51e42d580062dda168c00316e10b3e0018b688567000c5b6429b80062e72146c00317110a160018aa88507000c5c6427580062e2a139c003154909860018b6a84b7000c551424780062e1a122c00316f508f60018b7e8473000c54c423180062dba116c00316e508ae0018b748447000c5cd41df80062e620eec00316f9076e0018ba683b3000c5d2419580062aaa0c5c003172505be0018b8282bb000c5cf414d80062e520a1c003175104fe0018b808273000c5d6412b80062eca091c003155d040e0018ba081f7000c5bc40e180062ad206fc003171d00161f68004819323cc1298904818b18741f684870eb9015e043823703ba129c0ca402b8056015a054c003176902560018b1c80fb000c5d8407b80062e1203bc003175d019e0018b96809f052c50684951efe236c0e6823f1f9610a40a6400987c20fe2002c5470621000e046800500f6000c021804f001231ec5898e3b17e10026004807b0006010c027806715fa12a45ef406780f6000c02180fb00761bd4033872f17ea1e0c2644067809e045c2048e3b07722c5a024c4d509ce2fac6498c730a8617dc1d94009801201ec001804f04c601245868e3b18e5012603d800304c6010c5f54009800a01ec001804301f6013c242804903163d6435e8bf109aa28fc00484990fbd0126002807b0006010c07d83f100922b1455e84d509660ed401d870d0e4e0efa024c04f0017121408b8ed515f9001603d8003008603ec1f883e3042a38dc2af80fd0016333c28b84810932134c0028009158637c457e400980f6000c02180fb009e062c03380090c3a2f92002c04f00f6000c10a800b199e010c2af84390a260f8c520859f000a266c24c85170aca01245f580dd1c7622e445b88bb0c6a31e2005c07b00060014027815b00ee002a024c0030083266c586400b8abe38dc10a80c9067a0f4a001c07b001603ec02780410f361adc39b86b50e521b34024809500fa0fc40ad83c51dd2130c0548a2b15fa3804561816d15ea334472682cf02060be4022800306ae0ef2054c43b0015010602780fb07e22c1c0208c6e812b038464380e100162c4c07d8dcd0d6e1cdc540804f0d3e1ad403e83f1028631ea049c48d0ac63682020c3b5008101b65768c4d0d822f4202bc0dd0151002e6268c5101f6013c02b800b18a9015e02b83b500f603ec1f8804f15da00bc360815d17a205b40368c4880af03ec1f8804f02b601ec0708c4d076a31440248c5514d62bb4533802f0d822f440b68c4919a204e426380c51c9a05bc76b805709b6136417a8093012a037c203847e8083010426e84c681c303ec005804e80fb013c03e80fb027e08ac22c800502b601dc070407d95da01dc0028241009e121407d80670c3a08b403e8c5881f7001463e8123025603ec0ec412b800a013c03d80431c762fca07dc1df07d6048c027800501f631f4017813919b103ee002835a81af071c12d40b78886178c09940818afe13a41a0404f8102013c07d8b0d00f63c7c05b808d160e091456140b7816e01ec5898d6915e902de1f780b700f6126c0028b15160e08ac1db80d71f3e1ad43c38af50e3e076c094813713ee2c5a05bcaed009e2a5c58680b7162503ee03d80811e3e013c21d812b044608c425f808d016e2fac63283d118e502de03d808d1e3e001407d823917e602dc5f3423980f6023400280fb07de12fc1e883d918fa001407d80b7011903ee1f7807b011a12fc6348c6309aa0edc07d87448463001403b8c5118ae0edc1f584d50e8a1bdc04681f50735088e0028c87192a31541db807b097e319c1af808c825701ec0028d69011a2a5c6288c4918ae02de1db835e810302dc040812b18222b5c1b48c0283c33ec404640b78256020426a83f100f6010c5df8353182102066118c1b15ae) (q (ReplayFast.packedGroup 6 0x40a065c0cb02890226137847a809f0a047bf8495034a02240a581af0892013a0dbc02f1bd900862fb8020834b06945148249057606be044814b11b626da0d2c14b092e3f747bf8393034a0dbc214847c834b125c0a58fdd11b6090a0ccc02f1f1212d41e4418981ca350a044c08907aa3a8c00a801b1d32052c6c2849507f23dfc2ea8fdd04ba0734214841f14c6063c0c483971b49022675180150036052c7ca8199092a02246d080e314c603b40c4c189031e3f6c1cb8da6833312440a5841f08f106562ce860e8317062c0a482f88317000417d4171872e06da0b6ce370a3605ec6e9415582a23e4a08ac001047103fe1f18569007a010c6d240278c56054401340f7896e142c66440e381c612344da8a29057a0ac41f182bb057e28e45178a73058a29e2071c0f701c629cc01a80ff0d563c1a07fc2bd05620aec15f869f145e29e407dccc70119038e12e80e3030628e2071ca3901ee0924071825d0b0215f42b982bb056236841f182ad086e18b41d78c9b09c2183c0be8a8e81ef160415e84cd14d2038c4e882d7046e09742be82bb1b8a14f41eb82ad0c59038e5148a8b057a092415d823f0aee092407182bb0afa18bc12e82bd0562075407d80ff01ee093c4f8851f13d903fe4e489c70a3e273a07dc25d01c636842bb8a7f057a0ac412481d50b060afc20d82bb0afa18bc1fc83e11c6608744bc81af138903de5088a170a5227ba071c2bb0afa18bc0718499151d038e51484990936097415d82b104920ebc068c4370631004e25f824901a2062c16f81d90026077a068c07d097e3c7c0a4829b1d6608aa055ce010e5e1cb43728619015502ee19989e30c8e27aa053c55904f9028e17b831080eb01e403e4055856a0a1a00bc36f00e900161f284eb00ba005c27281e500aa31940c280a30a3224dc10a878f0aa2001462440a39ef6005a02ac4e507ca085c3028f7b0a31005e02a84e1002e029c1f28c6915ea023424680a281673b841e940a7802e000402a84e118ca029c05d8485016631240218e3701fa317476a8bd68167138412481d105521f1463480b3011902ee63280bb03a20aa4605800109c235c40c1849b18d614142818483194e0bfc00a80f719bd02ee0218e370abe333c07e818309022efc76a8c10814f3ad4317802786de360a00bc00100aa138c27084d31ad23cdc00a8cdf06da021409b801705ca18bc15b82c701a239842af8ccf09a2120479b80271e0a03f40b68d69042e074c2ae827f086e0cf476185130956031413f83730176029c5f780d518ed029e0538ac101aa2bea053cbeb01ba029c64940bb81760fb400580e317be0efc67a872681c703740b881bf0db5002e0058ac2817731f47c88bf2802f000479b801519be0154182899b002d029e0ed832f014e147c31e8968814f25ac4b08d0512c9005e0008f37002a337c2708085026e0db40b68d69042e0f741f2805d050e0b2415e82b5014e005c2ad850300322c8c1a382a7013a31fc7c88bf4802f000479b8015010a005c10b83e51b42144c236860d08561002053c00109c23cdc00a8287056a02140b68d69042e14042838ceb19d234741a3405587ca017402a85710afe0d0405d80a701f6038c25d820481c70f9402e813300aa0d042b8857f0176029c07d8da103a20aa407140fb989231942ad8551000b31ac046800518d1037e143804b02ae26e205dc0011ad23cdc00a82e5058e037c2af80ba81bf085c1f284bb0a2902ee2a88286814f0f9402e81330abe3fac1e940a3999e0fe46248541014501561f2805d026602ec02a80df03a20aa405383f90ab631ac07d83ad181606ac24489ba81f700041f2804f0889038e62483f71fd6123424c84370c520eb4635835d0a8e31a206fc3e5042a157c66785150a2e12646854055800235a40b68f051e6e03f400a8027088a337c042813708d211c42398ccf1b42327c02a805881af2ffc7c88bb680b32f447c88c4c80ab04dc06b8da1199e07442ad805501be2f6c6188af918e203740e3848900b1037e06f8f91157d037e61f86c111d612245f44055876e037c0718c3f008e1b0447788f711d223ac02a83c309121a7c39e852517f1038e07184891f222b22071ced51585037e57e8c3f008e23ac02a84890d3a3dac5f240d7826e03167d98c1081771754053c3e500ba04cc2468444805b0ab41a584cd09710006016837d032a00b42a880a7013600040ad80c5017638dc2558e2101ae09cc06f828d1b1209d206bc15b02aa026c06b8115052625b40718953071d038e0ad8d93130a06ac0b18499130d035e0ad815518920a1463281c701ba03fc09e81a501c6095c4b840c5832a029c04d812e8177065401683e500ba13842a882048003065401683e500ba13840998551014e026c0628cc902ba02ec0c1825b03ba03ec187800105262142062c4ab032a00b4053809b018a0c3c06b823c832b00b42a880a70136085c6b484ad199217bc2558199032a029c0e5c6c1020506560168217199212ac2a884ad0bde35a4053825b022e3d340ca4199839608f20aec55109c2085c7288e21126d029e01680a702ba09a4168418b8462010c0c5415d86fa00b2062c5510305029e116845904d200b6095802d152e00b405381990059029e1f281f1047a0904053899b02b9029e06280a68483333c01641f18abe07867f1848107f1) (ReplayFast.packedGroup 6 0x329c00a8cdf044a3eac37986d119aa01246f387a517e9035e08881f9014503563a5815281970c9419480cb0ca6192c50140cb8652281432c8a1e817b00a41ab40498092324205dc001010a360c00a8267194d02ce63f85f916cd02a62fb80ba814f17e403f8c6f1d3a31f204cca750bf228ea049c16b118500c61c3803080f70b2c1c885cd0eb501b621b817c80d7088413d406796be30846428e9f17d501661f681a91aed01566088c21184a10c46bb403196ce309c7b98c7e8047004c1f180310046368c24684fb001607441d8805911da0e1c1d888eb11da12240de402380020154005801302aa08cc018814f01c612340118da101520b2c04a812f04220e546538277002a08940428137014e031202ccc3f00d6300a02ac0010062053c1f1801300ce026402a812f0016024c00981d100b20ec40de830911d901661d8805900d730fc03640598002124c67481d104ba053c00988eb00d6016466f8015009a008c65382cb068a0cfc19c85cd11ea0bcc223843311cd01ae00081511d7e233c0b188e480b300444768633060e08fc16482b5037203bc0ac88ad00d605ac46f88e5066a19f44718fad11e501560008031029e004c77280150016021466f836d050e04dc6c582b501de015424983b100f6016461f88ad117a059c475407b837a035c61f88ec80ab024c018c01100020f8c0098031000a01ec183812f01660eb42b58ee500e60c3400a8054812b00041f18094815300046d0826b04e23c5466f40a7811a0aac0538cd317bd029e6f386c10daa31f41898c6e812b3b944cb8072810302040004023857203bc0114081846e029a03ec001046e156429c406f80de304202ac15d00aa0a8203dc00107c2004c0028307025e3b9403980150a121434042808908d2368203bc8b511620964456406f8bf2308a033c0110af6020202fc55907f1017600081f700b900e6108812f1dc9004602f8000800704f46974001807202f408180a900060254000804300fa019c2a480390086019c000807d011a002c01d81c70755000e001806f00fa00440958551017a02a401c810300ce0df403b82030446032c03d80e901ee0a2407940cb80ce002c01c8103017a02a4037807d002204ac1be80770406088c2418551006a0e041ab81750806036407940118a3a004205ec0bd093201f42ea8010800700e412480430006025205ec06f012a05241f184991a7e04aa037c025020500e601c801300f6002c0e5822c8073040c01c80951c1a08b201cc01100ee08b41f18001081200e417a8e011cd21cb409f8cd51ae638e409c403987ce102401c83bd0e4e00047ea807c802301bc04a800300de004409584eb049208a42654011801604ac0378095017a004400140bd80fa01dc009806f012a04ac001807b0062061c05440919f2211747f1406f825600040a4807c805b05c4531400b80162a7c57e809115da01bc0168b12812300b40488b12812f0da41198559046e0fe46c18f5308de3a0a048c0cb0bf22bf2020cd7d07ae368a019c3e9019900b604680cb017a00b424c8cce805b002c54f802d0066025c5764033805a00cc54b8ad702362bf40f9806906ca0102016c02d15da024454b8ad6812300b457680330122035414280e105f2084c25885ef0eb212247cb40d581aa2c52016c249005a2c52048c09115f9035636f802c8197002c54f409180162a7c06580d50121032e0658aed152e0452065c0cb0211024656b8119008200b40488aec822b08240848aed199e12643618b16821309240168ad70232024206ac00b153e004c58680cb9ae2095458b40bd95da00b458a8097821e3812048ce05162900b6091819d00be13842a883e115da002c2ea8087055a123424d828b15ae3324288802d0376143c0e88a9f0236231a044c05f0265017601a80691aba1a9c1128caf097a360a005c05d15da02245898043152e266c56b800b1619022602e8aed01122bf4021809115ea0844653801519be021411281371f22334c55c40918086024457e83070b0e02f455c8097089a098c56b842d15c102f626a85fd007612cc10584fc812f2ae457381f90242150c051409181122bf402e809115ea025c64e8cdf010a089409b81f9017a2aec78f8427070902f626b8af503f204dc57a81090179025e02e8afd002a2bb41f1807103ce024457a80430a9a2ae401c8c3509ae3a6a048c08900ba024456e8c9d04223c52048c0890966024400a8cdf044a334a048c3e30ad201740388f8504222b5c06a8aba8113017400082fb05ba062c139855903ea064c57e84b30a9a334c6668af5044a09e203ac55b045d0176046805d16262bf401d84b31f421bd202ec24900ba018408a8afd000a0c1c1f2856b00ea001418383e50aa217541568183091a09a456b83ad025e262203ac2f703fa0ed408881a30e2a0c8c58a8b171d9e02d40188d74809f07b4114808880630f847af4013809e040c018804f000202540098091024501160e48045012d00c60098075009e040c02780311e3e0254048c2c5028500c6027807d009e056c22c8075028a02440a5809511f6081c3d8876f0d560d5435f81030812131401883a501961b5c245414b8216013c5328149020604ac0b784090aaa1cb40548cd51aa90516027822c80eb013c0914013809e019c7708495009e01d404a8521002501d60278ee100ea)))) (q (q (ReplayFast.packedGroup 6 0x1040868001008600cc020810701fa000c01880790466126c02b824914522f54538804a808700040198041020e03f4001803100f208cc24d8057049228a40a08a47117d01060008043000600cc0188079152e0124119849b00ae0924514800b0052018403486a718fa02641f684d51bee010467a4043800600cc0188079002631ca018c003152e004c6478003152e00c402480431929012e0738df6808700e41da8033001600a471e4041826e1e4a01cc003152e31ea018c10f0065007646280931155000e00e800300de00ca00ec00300620074019800300621584079803918f6323c1b18c948073029c019401d806601846ed80390d4e1aac356869f0df23354020801d0bf21214647404198e631ec3d28c7e803b00cc00e85f9191d007601983b50e7e1ccc0058029003a011c2fc83e71d9236e41de809f192e264c1e38413080e105c169861d1435007664387a51915000e00080310066002c36f83e106ce00740018c8918de287460d4003800200cc0308ddb0dbe333c24083e1003a002c1f3800318fa309402e872b13260dc463484d3095617bc10985188007000401980611bb61b7c2af801d00063044613805501e2152c2f78c0b0e4e084c107400387ce00e4353873f0082000c63f404186c600ca01cc03300c2376c6a3807e803b321464883e9006600746394031849228a401984590062266c24680411ab20d9c53a85f9152629ec01c8a5c80830004019899b029e055411982cb008231bc2fc8c8680831234018899b001600cc01480410202018c3538c7d078231ea020c0330bf2308c01985f9021e00c422c800b0052018c22f86a70d56100c399869f069a036464a80391f1217347f4403987d2002c01985f9008e00a4087806308be05fc4c986a70d561ab42cb87330d3e335478c8f89044e0d3464b84a107f63f4c16987488063000411b86df00660184071848d0ab201040aa823300be025c05880a507aa0f5c7bb847700fa088426683950ade020436382f1019600c2019c0010066010c36f8b630002010c64e80150dbe012401c40438096010c5af899b008600cc5b1404380b2010c02580330046323a02cc001008601ea025c0010096010c02c807b999e001471b816d060e04ba02cc04b008600cc02c80bb00d704dc15540598002012c021803300d601640428015030600e2035c3e317ee07846404059826e012c02183e300660fb40c18367018a2fc44df8c96809700cc0258b5900962d6c66784810abe0f841f683671e8e2d745978b4b09ba187409e83b51bb9012e5b283e7076e00cc5b183e1199e2a5c1b3848116622d9c26e813d01a900ce019805709d60124009804b0a821584147805904da099c03d84bf012a02ec30a80fd02f601ac1ed80a880d713ac6358c4700d501ee0198057009615845b3805909d600cc02484d7044a004c5a783b516ca3f5c5af4059800200cc02b804b19be0054051807b04e2329c02c40a38002360c0198057049228a4119839f02f237dc04a8a3a80f7000466f803f1b0600cc0098057009615842a0800b04ee079c02c8043097e025420a8165034e03f4035807b09ae36fa03dc4eb06a20864241893c80d7028c635405980d600cc03d819101fa00040198057009613ac02480131b0604dc07085f716be01645b2407b893600ca035c0011b0600cc02b804b049228a41198177012a28ec072405788460002025c0331e8e00040198249145208cc1f1804b147637da025c3e309d600cc02480c700020f8c019804b010a04dc0b883a3169d012e019839f009603b4000827d0106126c0c7404b800200cc27582b904660924514839f056e0f8c024801305e2126c03d828f062a2d9a024c001049228a42ac823701623274531801b002a0e7c04082ef1ff20f8c024852d00d501260008c9d0096092451482370ab202c4531823b002608cc7a383d700fa0334266857f0af20e2420d862d093e0622019c00109d608cc024803301c603d42f780b3046e02c40798f7702aa123402b80a504420e5404082f101962d9a059c0010066012405f8b5f091a03d42f7823302aa038c0a783f91ab20b2c1ad8b31169e2d940598b56818f2d245b280c716ad025e00082371b0603cc04b847507ae033207ac04900162d3c01784d7011a12cc0fa84fc819b03d400040b3876a13541f480cd016503d611b853a81ab18746ee40bf8002116401980bf044a337c6c1804b01aa055a05fc04916ae0124019845901e62d9459880bf07da012400583b707822d3c6ed8727005e39b473584f5077d02fe00080e30066116407980bf009208cc09b8d83010a08d4025813d146a2ccc24c807a81e700041198237193a360c0258e88817f18cc22c80be80670124070855916622d945ab84d5076e00ca070c56116cd02fe0248b5f16622d945b38ddb09aa0fb409e8df90f490126024808c81130004161838907fe13a40444049809200046d084810086008c0708039002a337c0428225026e3eac37986d1017e379c5dd40bf8072005405f80f28073010c01c8ca6817f000466f8085044a04dc05f40f38002010c01181f50326135c5ee810502c204f45ea8211194e005466f8c9d044a2f8c7d583ed0de6373c36880f481c300040fa819319a63ee411281c119be09f46c1804b0e95012600080bb026e025407e85590ac2010c011812f0422) (q (ReplayFast.packedGroup 6 0xf8400c88fd0cae19444828093120d006604280e1120a19541f989008023004404b862707f20064299847300ad02661f08011012e1752042c0e30c66004c010807b010a24242dd836b013e005c05780cb07c23ae44838351072e0d1c47e82e305ce193406440858c36126c0424091802604b2044c1ed1661021e19e8080810b2404484863f0c8e18e448288fd04ca241a039c01f16c501c600f8b3080df233463f8c730c3a31f2032cc3f0641017602c8c3f11c9012e0d881d2808b039403f402d81ca012a012c04905de36aa010c00b0936009400980450baa323c643804707ce00845f88d8d012206da010c49b0baa009454380e31e3e00b4010805d18cd0116005802502b6019464a83e1008a04940028eb317e501960058003004a004c0328a851502323c64383ed003e00840878e0f1a5901960ad800307c201140928005187e02340fe80ab016a2f9a010c15b0042002a012c02509d6056c005804f803e0082022c0210006011402784eb005e126c2ea8c891922383c0f68f0707ce13cc37580650d4e165c0e287330eda0f1a027c04f07c215047a3404f987e013a010c04500062cc40108b5f00d635c40508b6680d71374017803d16c615146df4021893600845b285d516c500865ab8b651476021c05784eb093600bc1da80e3019600f426b8b5f1eaa0f9c393873d00420ef439b8b6708063b2420880a2804315240104045808a004c598404580de004c757804500063e0403586a680df12342ea801300063e0435586f9005e1074611406b983630941e08c22808b026c009800303da13cc7c086ab0df21a7c3538733195e11642758ddb1836011c1a68db9008a02a2024c03903a5010e114854504be1bf437f86ef0d3e36dc0d9403b85ee17f404c8d950171007e0218049003e0f8c106803b055a002c02c8003187e0ec41c6807b076230fc02c8bdf18223dd447680c701de0bac15183868077083400f803d00de3684005849900061054046806b00760332037c03d0a82002c001841500d7135c6df84410119012600f83e3007a004c09280e30016060c24d80030a82135c0248415187e01646df801500aa01340628137044a29d4035812901ce021c04488dd0bde3efc3bd8caf19b63eac6f38bc480d7004c06b8c6518ba135c6318bd707ce0d4a024c3e300e23e140374043807a01bc0058003187e016446f401f87c6010c0928bf1003e319c7598c7a8087308c021800b0006007c63383e3007a0de4024806f11f90126072808501020ad41568000803f002c00f820d184604a403580ba803f000c106815b003e2fc406e81171156031c07782ef187e22f200fc20d004610541f180fd003e03745f08bed1b1a399a00fc003007a363400f808907120ab42d5801700b230fc47688df115a0e1c19c842f086a051a00fc00302b623fc4598339068a0cfc19680c7124e24cc48b891f01de0e042eb82ef003e071c473403d8016000c0f7804903ce329c0058003007a0f8c03981eb03d2319c61b8bcb0252308c6e48c3a809301240f6804903f60292024cb6303de012205bc95f12ba09644aa40a99c1e0662053c11b016d028e15c818880db01b41fc409982220c42045c08b00f5004600880f28127197440a403b99a607d42598193199a00ec26b8d7b049e018e001800a80970ba403f402781020272001c09300960f8c001856901aa018c04c81e3011900460088026812f119c23780bf00ad024e025800301fe175424682688097012402580038006024a025c04b012e004c05140978096025c087849b1ae2034c241801307c2005c03d802f1dae100c05380e9024e0e6414f80c11ce60cdc18b40a7815201ea04bc04b00c601ec053810f012e02a602e80d4812f025c074849b002628a40938399005a127420580a91da6034a053c10f07ce01ec01783b507950176086805c8097012c03180411d521aac34f8db902360f84053807501a5012e0208ea90d561be402540b79d521ab466a86a7035a3d52053c07b08be10146a386ab0d3e0d3416d86ad19aa35ac4c9859701f20b4c06d8489014e02340e184af0e861a4c1bb813b02e5027e6a48f3900ad012e03d808d0dea0292001c0b7000602dc031809b00f638346e4804b0046027a05bc0130146042c03d8eb303ae0b6406a839d01a5000e03d8e010e5a335472a80408003000c06f8000804f009c000402d805a0002008c011016d03de008856a81eb00440cf40f380220d82078c00303550066008801881db000c3e440e7917e0002072cebf00010386001829081ab000c62440d380063162066c0031245032e5318000818f034c00040c586da000205fc011033502ee7a880008167000c79240b180220612057c23b0001021e04380008153000c62d40a7800629aa052c00318a9028e0018c52813f000c60040998006315a04bc00314d9025600880ae8127000c5e8408381060002042c003074d020600183ac80ff000c1d7407d80060ea203dc003189901e6001821e80df000c10d40638006314202fc003039d016600181d080af360c0004055810a0002026ccdf0001012e0018b288093000c5a0404381fe008a020c003180500e6000804d0362337a019c003056a0b041d740178022000418e80171b0500c610e80038066000c54b8031007201e44fc81411c1a063201cc031006607ec01c40318066) (ReplayFast.packedGroup 6 0x7403b4025801e058c1b9840e803b02540da8e4a802f0dcc4634011801e002c00184991b420dcc0084015868a0072008c01502d20c9c00e8345002e094c008401d82b604c200dc00b0006003c24c83730035004e00580030026012c1b984990d0e003c00dc01902d610f403b401991d6096449c4015802a096412889ae802b27bc12689c8802701241b9800b069e000a008c24b04ae26c2002c0050932003c0058011002600543608b26802b0044007815b0016000c0098f810d4e1aac3568caf0d3e1afc66a801500ce0d64007815b1f1a0dcc5f3834d01b2024400e401587162944526801517cd004e6378b4f1d3e2f7a008c00f0016000c1bc8010800f319c0018059076230fc61c88ec800b000400780d306f2001c002801f00022d9a002c001000a2d9a003c0010026003c069837506f20dfc01a811b1dc61aac34f86bf0016001c0008bf4800f102406e80070056094c74240078002034c77186ab0d7e1a7c08d80351eca102469580dd1d3e00dc01580ad000e023c2cc8051052a07143818a7d0e15004e007815b0115003e00c800f0002008463f400f801600641b980251a2200640108d7118f6006400980211ae20dcc24f8025003600c409b80fd024e01ec0f68ca50d4e00cc7768007001e31f400c8021003635c407e8ca50d561a7c03d8025024e07b4030855500f2240c12c8d4e806701ec63a803b18c900c6074818e804b006424f8d71003601840108373108e32943538caf004a063c09b8f1b0032008400d8373093e01844238025031e04dc03d820719e5009600c801b194a1aac34f802901b200940bb8055007e014a012c019093e00c401288bc8063006c00c802100f61ef40148d7100260dcc0e08253118e01a42aa8c7b0d4e31f47e48c728037006400d8021005a35c400f402d800231fa00dc01900422d3a00cc019060e006c0088b3080373044005801b0081006600c8062804f0f8403a40198032126401140198002006461340238002309a00cc00b003236846088b3100373e04355869f01f6306a00cc5410ab61554605801b0032308a00dc0cf182630542a787850d62357c0384019805e3094785804e802f005c1c182590341005e4d589a304a2269200acea90d561be405e8029080a383c05383be8023001400f400985da01fa000c00b000618cc004803d07c200440008015002e00b40228064802f18cc004803d07c20044000809d086e025a00ac02100f600f400c81eb000900060058015002e00240018089000612240008059187e12344754001801200f41f080b10c6600440f38001022615442708585032e3322000c48900060e0400b8633003603940198000803718cc004803d07c2004449480230a82016a00ac009007a0f84058801703ce18cc6538f71000a00540438a83060e013470a830a802f00240f38633002e006c0948f7080370024010801980f607fc04640178026283c30a83e11e8e140c07a40098c660064013849b0062006c00b833b0011006e07180a3072e027a00bc0310c66009c00b80e91e3e006c093829f1ce6126c0108d25062d006e01880190c66039407680270936005c0748f1f0042004c03e8ce105da0c5c0bc805500360054061841f11aa31ca018c017004e126c00c8633073202a2013c0190c6600c41f08011004e015c286802280af009c319803107c2004403683f7012d009e319803107c200440058003003200b4022802700c900c600f8031003100e6380814c804f0cec04040178072006400b805f0c66028402b80270032005c02f806f0c660274059834880af009c00c801700be01bc319804500ae024c0968084812718cc01c8019002e017c05040578032005c02f806f1f19011617680448073009c00c801700be01bc319848d01223e3401c88c5008a0bb419840278032005c02f806f0c660cec1a28027091a3e3446188c50c8e196446688c90132024a013c01700320d1419d805f00de18cc02b802707ea3e341574027816218cc00c806f002e0cec02b80230a1a06541a2832b00be3e32011c0d107f1005e03780190c66020400b80091a1e123402b80d0802f18cc01380a507c6008c00b40a5804e18cc03780810032047409a8039002e0f8403c4039891a0d0a013c63300de0204013811d026a0212013c63300de020401382a50072007c005800307c600141bd80f7187e26ca013c633004e01be00c8633093601bc05280a98012028c04b40a580de008400980190c66017c42380a500ae0d1424d8191087a1642052c06f0936006402f80130c66025c050c01707c200c2037c0210936004c00c80e30c66028405283970676017c423809f062e16e4065806e813f004c2dd809e814b028400c863301ca126c03e800905da028c703802106060c6a051c013002e0f841f180788143004c01080a1090631ca050c49b0026060431980e500320ce403e82ed056e002469d802100f6002c050843f0586281c70340a18c66106c2bd8a07187e0c7a04fc0cb013d002668780090c29015e798830100ad025e04b8931125e18e44944097812e253c329893e812f18ec323893c810b2334461863b1195017e10b801e807300e4178805e80330064484808511fa19143238096810b006448480850c66011417689050c7a18fc04bc90307ee240200cc633003200460088016803300641fa89028033))) (q (ReplayFast.packedGroup 4 0x40038c7f011a0004002800b000e034c7078c8a800b0004002800f000e03c41068b66800f003c002800b0022156c0018379000e319c006820d16c50036008855b000e31ec007800b1dc61a9c65786af0d2201842aa8003192a00f46628015001a057c781400780260894005801100061504003800b040e23ec01c86ae800f003c002800b002215542ad800306f2002c001800716ca01ac5a74013801e001400580110aaa156c001837900260054003c00b041a001a00ac00b0006005463d8c8716c600bc08f834c802b002c00a8b4f16ca2d5c1da84d5069a0fa473e4015801600a475386ab0d3e005463e834d191100560058207187e010a009c013001e05ac24c890d009213ba009c00f01b200442ad800500160dcc2e6801305e60a740018379000d004e2e6800b05c6000c002800f02d6126404d837900350046002800b0006005c12c825709320dcc00885cd0d0e03ac00783791b42026c00e801902d222dc0098951002a02da009c2e3002622ba00cc01d000a03ac0078379013600644b382e30026258a00ec00f06f2001404d816b00320b8c00dc93b0026246200bc005002203ac0078499116a05ac49c401180b20042009c0011669004600980050016000c1b984990dd2038c007801b0d0a00441b7801902d205ac00b80250106) (q (ReplayFast.packedGroup 2 0x1e0018001000e23ec35586f9005e10740004007800213ac00f8003000208040018001187e30d414c8b3a800b0004275801e80030014013802d000a01640018c3f004e0084000808101ca002403f82eb05c20c1c47982cd115a238c762858f0f3e1c1414b80dd004500160398c8700060b1463d400180ba) (ReplayFast.packedGroup 0 0x2c0028001000e2d3a000c00700060004637804711f61aac34f8c3f1a9d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21918 : (runProg 6 (evenMask 217) (s21918,get4 s21918 0) p21918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h100 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s21918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5737,Z1108,Z1108⟩,⟨Z2112,Z7429,Z2112,Z2112⟩,Z3186⟩,⟨⟨(R Z326 u5 5),Z4620,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6689 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2435,(R Z7766 u98 98),Z2435,Z2435⟩,Z3313⟩,⟨⟨(R u13 Z673 13),(R (R Z4806 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R Z1496 u77 77),(R (R Z6846 u68 68) u98 98),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2780,Z3550⟩,⟨⟨Z815,Z5104,Z815,Z815⟩,⟨Z1626,(R Z7073 u99 99),Z1626,Z1626⟩,(R u121 Z2943 121),Z3814⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5870,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z2252 108),(R (R Z7479 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3234⟩,⟨⟨Z472,Z4716,Z472,Z472⟩,⟨(R Z1354 u82 82),(R Z6728 u68 68),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u57 Z2490 57),Z3355⟩,⟨⟨(R u46 Z690 46),(R (R Z4845 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1520,Z6906,Z1520,Z1520⟩,Z2813,Z3616⟩,⟨⟨Z901,Z5292,Z901,Z901⟩,⟨Z1650,(R (R (R Z7133 u52 52) u98 98) u116 116),Z1650,Z1650⟩,(R u121 Z2975 121),Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4360,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u85 85),(R (R Z6155 u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2313 101),(R (R (R Z7561 u52 52) u82 82) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨Z508,(R (R Z4756 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1387 91),(R Z6759 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2594,Z3417⟩,⟨⟨(R u13 Z738 13),(R (R Z4892 u8 8) u72 72),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1544,(R (R Z6978 u52 52) u116 116),Z1544,Z1544⟩,Z2859,Z3666⟩,⟨⟨Z989,Z5383,Z989,Z989⟩,⟨(R Z1737 u38 38),Z7199,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3052,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4472,Z247,Z247⟩,⟨(R Z1225 u8 8),(R (R (R Z6386 u52 52) u82 82) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2392,(R Z7696 u98 98),Z2392,Z2392⟩,Z3293⟩,⟨⟨(R Z588 u44 44),(R (R Z4785 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1421 91),(R (R Z6801 u68 68) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2729 101),Z3488⟩,⟨⟨Z784,Z4965,Z784,Z784⟩,⟨(R u91 Z1584 91),Z7028,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u104 Z2905 104),Z3756⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5460,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z7254 u98 98),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z3138 121),(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4160,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,Z5750,Z1112,Z1112⟩,⟨(R u46 Z2135 46),(R Z7435 u99 99),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3197⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4652,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6693 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2451 46),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3317⟩,⟨⟨(R u13 Z677 13),(R (R Z4812 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1501,(R (R Z6854 u68 68) u99 99),Z1501,Z1501⟩,Z2788,Z3570⟩,⟨⟨(R Z825 u72 72),Z5127,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1631,(R Z7083 u82 82),Z1631,Z1631⟩,(R u57 Z2947 57),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1152 21),(R (R Z5994 u68 68) u99 99),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R (R (R Z7508 u52 52) u82 82) u116 116),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3258⟩,⟨⟨Z481,Z4732,Z481,Z481⟩,⟨(R Z1358 u82 82),(R Z6737 u68 68),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R u121 Z2529 121),Z3373⟩,⟨⟨Z711,(R (R Z4852 u8 8) u72 72),Z711,Z711⟩,⟨Z1530,Z6934,Z1530,Z1530⟩,Z2824,Z3633⟩,⟨⟨Z936,Z5322,Z936,Z936⟩,⟨Z1654,(R (R (R Z7141 u52 52) u99 99) u116 116),Z1654,Z1654⟩,(R u121 Z2979 121),Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4396,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,(R Z6197 u99 99),Z1201,Z1201⟩,⟨(R u46 Z2342 46),(R (R Z7639 u52 52) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3275⟩,⟨⟨(R u27 Z515 27),(R (R Z4765 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1391 91),(R Z6763 u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2641 u99 99) u116 116),Z3439⟩,⟨⟨Z758,(R (R Z4900 u8 8) u72 72),Z758,Z758⟩,⟨Z1551,(R (R Z6988 u52 52) u116 116),Z1551,Z1551⟩,Z2874,Z3718⟩,⟨⟨Z1006,Z5399,Z1006,Z1006⟩,⟨(R Z1789 u36 36),(R (R (R Z7211 u52 52) u82 82) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3077 u44 44) u52 52),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4520,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1232,(R (R Z6478 u52 52) u116 116),Z1232,Z1232⟩,⟨Z2412,(R (R Z7728 u52 52) u116 116),Z2412,Z2412⟩,Z3298⟩,⟨⟨(R u108 Z604 108),(R (R Z4791 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),(R (R Z6819 u68 68) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2748 u85 85),Z3508⟩,⟨⟨Z793,Z5048,Z793,Z793⟩,⟨(R u91 Z1591 91),Z7038,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2929 57),Z3763⟩,⟨⟨(R u21 Z1096 21),Z5493,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1970 37),(R Z7264 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3149 121),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4176,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1135,Z5843,Z1135,Z1135⟩,⟨Z2170,(R (R (R Z7449 u52 52) u98 98) u116 116),Z2170,Z2170⟩,Z3206⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4668,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1307,(R (R Z6700 u52 52) u116 116),Z1307,Z1307⟩,⟨(R u108 Z2468 108),(R (R Z7844 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3326⟩,⟨⟨(R u46 (R u13 Z681 13) 46),(R (R Z4824 u8 8) u72 72),(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨Z1507,(R Z6877 u68 68),Z1507,Z1507⟩,Z2800,Z3578⟩,⟨⟨(R Z829 u72 72),Z5147,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1641,(R (R (R Z7091 u52 52) u82 82) u116 116),Z1641,Z1641⟩,(R u57 Z2951 57),Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,(R Z6022 u68 68),Z1173,Z1173⟩,⟨(R u108 (R u100 Z2263 100) 108),(R (R (R Z7522 u82 82) u98 98) u99 99),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,Z3263⟩,⟨⟨Z491,(R (R Z4740 u8 8) u72 72),Z491,Z491⟩,⟨(R u91 Z1378 91),(R Z6745 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2558,Z3380⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R (R Z4858 u8 8) u72 72),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1536,(R (R Z6942 u52 52) u116 116),Z1536,Z1536⟩,Z2839,Z3641⟩,⟨⟨(R u91 Z967 91),Z5336,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,(R (R Z7167 u52 52) u116 116),Z1658,Z1658⟩,(R u57 (R u27 Z3003 27) 57),Z3879⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4423,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1210,(R (R Z6219 u52 52) u116 116),Z1210,Z1210⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3279⟩,⟨⟨(R u91 Z544 91),(R (R Z4770 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R (R Z6783 u68 68) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2646 u99 99),Z3446⟩,⟨⟨Z770,Z4905,Z770,Z770⟩,⟨(R u27 Z1560 27),(R Z6998 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u104 Z2888 104),Z3743⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5404,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R Z7234 u52 52) u116 116),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,Z3105,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4536,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1240,(R Z6496 u98 98),Z1240,Z1240⟩,⟨Z2421,(R (R Z7740 u98 98) u99 99),Z2421,Z2421⟩,Z3302⟩,⟨⟨(R u13 Z621 13),(R (R Z4795 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1429 91),(R Z6827 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2764,Z3521⟩,⟨⟨Z800,Z5069,Z800,Z800⟩,⟨(R u91 Z1598 91),Z7048,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2933 121),Z3780⟩,⟨⟨(R u21 Z1100 21),Z5571,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1974 37),(R (R Z7287 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3160,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5850,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u108 Z2203 108),(R Z7456 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z455 u77 77),Z4692,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1331,(R Z6713 u68 68),Z1331,Z1331⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z7851 u52 52) u116 116),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3341⟩,⟨⟨Z685,(R (R Z4831 u8 8) u72 72),Z685,Z685⟩,⟨Z1512,(R Z6882 u68 68),Z1512,Z1512⟩,Z2804,Z3604⟩,⟨⟨Z887,Z5190,Z887,Z887⟩,⟨Z1646,(R Z7118 u98 98),Z1646,Z1646⟩,(R u57 Z2955 57),Z3839⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z6086 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u108 (R u100 Z2267 100) 108),(R (R (R (R Z7535 u52 52) u82 82) u99 99) u116 116),(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3267⟩,⟨⟨Z501,(R (R Z4749 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1382 91),(R (R Z6750 u68 68) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3386⟩,⟨⟨(R u13 Z726 13),(R (R Z4885 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1540,(R (R Z6949 u82 82) u98 98),Z1540,Z1540⟩,(R Z2855 u103 103),Z3651⟩,⟨⟨(R u91 Z979 91),Z5352,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7191,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 (R u91 Z3029 91) 121),Z3883⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4456,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1219,Z6332,Z1219,Z1219⟩,⟨Z2382,(R (R Z7684 u52 52) u116 116),Z2382,Z2382⟩,Z3283⟩,⟨⟨Z565,(R (R Z4780 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z6790 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2712 37),Z3469⟩,⟨⟨(R Z774 u77 77),Z4948,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1570 27),(R Z7006 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u104 Z2895 104),Z3749⟩,⟨⟨(R u21 Z1044 21),Z5417,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z7246,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z3118 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4552,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2430 u103 103),(R Z7762 u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3306⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R Z4799 u8 8) u72 72),(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R u13 Z1457 13),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u13 Z1457 13),(R u13 Z1457 13)⟩,(R Z2776 u38 38),Z3539⟩,⟨⟨Z806,Z5081,Z806,Z806⟩,⟨Z1620,(R Z7068 u82 82),Z1620,Z1620⟩,(R u121 Z2939 121),Z3789⟩,⟨⟨(R u21 Z1104 21),Z5732,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z7292,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,Z3173,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z5747,Z1109,Z1109⟩,⟨Z2117,(R (R Z7430 u52 52) u116 116),Z2117,Z2117⟩,Z3188⟩,⟨⟨Z343,Z4624,Z343,Z343⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6690 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2438 46),(R Z7768 u98 98),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3314⟩,⟨⟨(R u13 Z674 13),(R (R Z4809 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z6847 u68 68) u98 98),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,Z2781,Z3563⟩,⟨⟨Z816,Z5111,Z816,Z816⟩,⟨Z1628,Z7077,Z1628,Z1628⟩,(R u121 Z2944 121),Z3816⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1147 u82 82),Z5871,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 (R u100 Z2254 100) 108),(R (R Z7483 u52 52) u116 116),(R u108 (R u100 Z2254 100) 108),(R u108 (R u100 Z2254 100) 108)⟩,Z3236⟩,⟨⟨Z475,Z4720,Z475,Z475⟩,⟨(R Z1355 u82 82),(R Z6733 u68 68),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u57 Z2493 57),Z3357⟩,⟨⟨(R u46 Z691 46),(R (R Z4846 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1524,(R Z6907 u98 98),Z1524,Z1524⟩,Z2815,Z3619⟩,⟨⟨Z904,Z5313,Z904,Z904⟩,⟨Z1651,(R Z7134 u98 98),Z1651,Z1651⟩,(R u121 Z2976 121),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4364,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u85 85),(R (R Z6156 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2316 101),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3272⟩,⟨⟨Z509,(R (R Z4757 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1388 91),(R (R (R Z6760 u52 52) u68 68) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2606,Z3432⟩,⟨⟨(R u13 Z739 13),(R (R Z4896 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1545,Z6979,Z1545,Z1545⟩,Z2861,Z3668⟩,⟨⟨Z992,Z5388,Z992,Z992⟩,⟨Z1782,Z7201,Z1782,Z1782⟩,(R (R Z3073 u44 44) u52 52),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4500,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1228,(R (R (R Z6387 u52 52) u82 82) u116 116),Z1228,Z1228⟩,⟨Z2401,(R (R (R Z7701 u52 52) u99 99) u116 116),Z2401,Z2401⟩,Z3294⟩,⟨⟨(R u108 Z595 108),(R (R Z4786 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),(R (R (R (R Z6802 u52 52) u68 68) u82 82) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2732 101),Z3491⟩,⟨⟨Z787,Z4984,Z787,Z787⟩,⟨(R u91 Z1585 91),(R (R Z7031 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2907 u116 116),Z3757⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5462,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z7255 u98 98),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z3142 121),(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4164,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,Z5751,Z1113,Z1113⟩,⟨(R u108 Z2147 108),(R (R Z7440 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3199⟩,⟨⟨(R Z352 u103 103),Z4656,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6694 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R (R Z7793 u52 52) u99 99) u116 116),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3321⟩,⟨⟨(R u46 (R u13 Z678 13) 46),(R (R Z4815 u8 8) u72 72),(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1502,(R (R Z6855 u68 68) u99 99),Z1502,Z1502⟩,Z2790,Z3572⟩,⟨⟨Z826,Z5141,Z826,Z826⟩,⟨Z1632,(R Z7084 u82 82),Z1632,Z1632⟩,(R u57 Z2948 57),Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4300,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,(R (R (R Z6013 u52 52) u68 68) u116 116),Z1158,Z1158⟩,⟨(R u108 (R u100 Z2260 100) 108),(R Z7509 u82 82),(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3259⟩,⟨⟨Z484,(R (R Z4733 u8 8) u72 72),Z484,Z484⟩,⟨(R u27 Z1363 27),(R (R Z6738 u68 68) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2541,Z3375⟩,⟨⟨Z714,(R (R Z4855 u8 8) u72 72),Z714,Z714⟩,⟨Z1533,Z6935,Z1533,Z1533⟩,Z2830,Z3635⟩,⟨⟨(R u27 Z941 27),Z5323,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,(R Z7142 u99 99),Z1655,Z1655⟩,(R u121 Z2980 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4408,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R Z6199 u99 99),Z1203,Z1203⟩,⟨(R u46 Z2345 46),(R Z7647 u98 98),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3276⟩,⟨⟨(R u27 Z518 27),(R (R Z4766 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R (R Z6779 u68 68) u82 82),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2642 u116 116),Z3441⟩,⟨⟨Z759,(R (R Z4901 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1554 27),(R (R Z6992 u98 98) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2882 u40 40) u52 52),Z3722⟩,⟨⟨(R Z1011 u52 52),Z5400,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1791,(R Z7212 u82 82),Z1791,Z1791⟩,(R u108 Z3094 108),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,Z4524,Z290,Z290⟩,⟨Z1234,(R (R Z6479 u52 52) u116 116),Z1234,Z1234⟩,⟨Z2414,(R (R Z7729 u52 52) u116 116),Z2414,Z2414⟩,Z3299⟩,⟨⟨(R u108 Z607 108),(R (R Z4792 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1426 91),(R Z6824 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2753,Z3510⟩,⟨⟨Z796,Z5055,Z796,Z796⟩,⟨(R u91 Z1592 91),(R Z7039 u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2930 121),Z3764⟩,⟨⟨(R u21 Z1097 21),Z5508,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1971 37),(R (R Z7283 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3150 121),(R (R Z4043 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4180,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1136,Z5847,Z1136,Z1136⟩,⟨Z2181,(R Z7450 u98 98),Z2181,Z2181⟩,(R Z3207 u110 110)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4672,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1324,Z6704,Z1324,Z1324⟩,⟨(R u104 Z2469 104),(R (R Z7845 u52 52) u116 116),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3327⟩,⟨⟨Z682,(R (R Z4826 u8 8) u72 72),Z682,Z682⟩,⟨Z1509,(R (R (R Z6878 u52 52) u68 68) u116 116),Z1509,Z1509⟩,Z2801,Z3579⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5172,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1642,(R Z7108 u98 98),Z1642,Z1642⟩,(R u57 Z2952 57),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R Z6026 u68 68),Z1180,Z1180⟩,⟨(R u108 (R u100 Z2264 100) 108),(R (R Z7526 u82 82) u98 98),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3264⟩,⟨⟨Z496,(R (R Z4742 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1379 91),(R Z6746 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2560,Z3382⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R Z4874 u8 8) u72 72),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1537,Z6945,Z1537,Z1537⟩,Z2841,Z3642⟩,⟨⟨(R u91 Z971 91),Z5338,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,(R (R Z7168 u52 52) u116 116),Z1659,Z1659⟩,(R u57 (R u27 Z3012 27) 57),Z3880⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4428,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1212,Z6304,Z1212,Z1212⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R Z7678 u52 52) u116 116),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3280⟩,⟨⟨(R u91 Z546 91),(R (R Z4773 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R (R Z6784 u68 68) u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2700,Z3447⟩,⟨⟨(R Z771 u77 77),Z4908,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1564 27),(R Z7000 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2889,Z3745⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5412,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u101 Z1890 101),Z7236,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3106 57),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4540,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1242,(R (R (R Z6554 u52 52) u98 98) u116 116),Z1242,Z1242⟩,⟨Z2424,(R (R (R Z7759 u52 52) u98 98) u116 116),Z2424,Z2424⟩,Z3303⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4796 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1446,(R (R Z6829 u68 68) u98 98),Z1446,Z1446⟩,Z2768,Z3522⟩,⟨⟨(R Z801 u8 8),Z5074,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,(R (R Z7049 u52 52) u116 116),Z1606,Z1606⟩,(R u121 Z2934 121),Z3784⟩,⟨⟨(R u21 Z1101 21),Z5632,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u104 (R u100 Z2048 100) 104),(R (R Z7288 u52 52) u116 116),(R u104 (R u100 Z2048 100) 104),(R u104 (R u100 Z2048 100) 104)⟩,(R u46 Z3161 46),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5851,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2222 u99 99),(R (R (R Z7457 u52 52) u99 99) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3211⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨Z1332,(R (R Z6721 u68 68) u98 98),Z1332,Z1332⟩,(R u108 (R u104 Z2479 104) 108),Z3351⟩,⟨⟨(R u46 Z686 46),(R (R Z4836 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1513,(R Z6883 u68 68),Z1513,Z1513⟩,Z2805,Z3613⟩,⟨⟨Z894,Z5191,Z894,Z894⟩,⟨Z1647,(R (R Z7124 u52 52) u116 116),Z1647,Z1647⟩,(R u57 Z2956 57),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4348,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,(R (R Z6088 u52 52) u116 116),Z1194,Z1194⟩,⟨(R u108 Z2268 108),(R (R Z7536 u82 82) u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3268⟩,⟨⟨Z504,(R (R Z4750 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1383 91),(R Z6752 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3388⟩,⟨⟨(R u13 Z727 13),(R (R Z4886 u8 8) u72 72),(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1541,(R (R Z6950 u82 82) u99 99),Z1541,Z1541⟩,(R Z2856 u103 103),Z3661⟩,⟨⟨(R u91 Z980 91),Z5366,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7192 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4460,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R (R Z6334 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2388,Z7685,Z2388,Z2388⟩,Z3284⟩,⟨⟨Z570,(R (R Z4782 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1402 27),(R Z6792 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u37 Z2714 37),Z3470⟩,⟨⟨Z777,Z4951,Z777,Z777⟩,⟨(R u27 Z1571 27),(R Z7007 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u104 Z2899 104),Z3750⟩,⟨⟨(R u21 Z1060 21),Z5420,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1899 101),(R (R Z7248 u98 98) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3132 121),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4596,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1251 u72 72),(R Z6592 u99 99),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2432 u103 103),(R (R (R Z7763 u52 52) u98 98) u116 116),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3307⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R Z4801 u8 8) u72 72),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u13 Z1463 13),(R (R Z6843 u68 68) u98 98),(R u13 Z1463 13),(R u13 Z1463 13)⟩,(R Z2777 u38 38),Z3545⟩,⟨⟨Z807,Z5082,Z807,Z807⟩,⟨Z1621,Z7070,Z1621,Z1621⟩,(R u121 Z2940 121),Z3810⟩,⟨⟨(R u21 Z1105 21),Z5734,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2067 57),(R (R (R Z7407 u52 52) u82 82) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u46 Z3174 46),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z5748,Z1110,Z1110⟩,⟨(R u46 Z2122 46),Z7431,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3193⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4644,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6691 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2439 46),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3315⟩,⟨⟨(R u46 (R u13 Z675 13) 46),(R (R Z4810 u8 8) u72 72),(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6851 u68 68) u99 99),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,Z2783,Z3564⟩,⟨⟨Z819,Z5116,Z819,Z819⟩,⟨Z1629,(R (R Z7078 u52 52) u116 116),Z1629,Z1629⟩,(R u121 Z2945 121),Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4272,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5872,Z1148,Z1148⟩,⟨(R u108 Z2255 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3245⟩,⟨⟨Z478,Z4724,Z478,Z478⟩,⟨Z1356,(R (R Z6734 u68 68) u82 82),Z1356,Z1356⟩,(R u121 Z2516 121),Z3359⟩,⟨⟨Z708,(R (R Z4847 u8 8) u72 72),Z708,Z708⟩,⟨Z1526,(R Z6908 u99 99),Z1526,Z1526⟩,Z2817,Z3620⟩,⟨⟨Z906,Z5316,Z906,Z906⟩,⟨Z1652,(R Z7135 u98 98),Z1652,Z1652⟩,(R u121 Z2977 121),Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6174,Z1199,Z1199⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R (R Z7563 u52 52) u82 82) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3273⟩,⟨⟨Z510,(R (R Z4761 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1389 91),(R Z6761 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2613,Z3433⟩,⟨⟨Z749,(R (R Z4898 u8 8) u72 72),Z749,Z749⟩,⟨Z1546,(R Z6982 u98 98),Z1546,Z1546⟩,Z2863,Z3670⟩,⟨⟨Z995,Z5393,Z995,Z995⟩,⟨(R Z1787 u36 36),(R (R Z7205 u82 82) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3074 u52 52),(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4504,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1229,(R (R (R Z6388 u52 52) u82 82) u116 116),Z1229,Z1229⟩,⟨(R Z2406 u45 45),(R (R Z7723 u52 52) u116 116),(R Z2406 u45 45),(R Z2406 u45 45)⟩,Z3295⟩,⟨⟨(R u108 Z598 108),(R (R Z4788 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1423 91),(R (R Z6804 u68 68) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2734 101),Z3495⟩,⟨⟨Z789,Z4990,Z789,Z789⟩,⟨(R u91 Z1586 91),(R (R Z7032 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2916 57),Z3759⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5488,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z7256 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z3143 121),(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4168,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5752,Z1114,Z1114⟩,⟨(R u108 Z2159 108),(R (R Z7444 u98 98) u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3202⟩,⟨⟨Z406,Z4660,Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6696 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z7796 u99 99),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3322⟩,⟨⟨(R u13 Z679 13),(R (R Z4819 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1504,(R (R (R Z6874 u52 52) u68 68) u116 116),Z1504,Z1504⟩,Z2794,Z3574⟩,⟨⟨(R Z827 u72 72),Z5144,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1635,(R (R Z7085 u82 82) u98 98),Z1635,Z1635⟩,(R u57 Z2949 57),Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1164 21),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2261 108),(R Z7510 u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3260⟩,⟨⟨Z485,(R (R Z4735 u8 8) u72 72),Z485,Z485⟩,⟨(R u27 Z1371 27),(R Z6743 u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2547,Z3376⟩,⟨⟨(R (R Z719 u77 77) u110 110),(R (R Z4856 u8 8) u72 72),(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1534,(R Z6936 u98 98),Z1534,Z1534⟩,Z2834,Z3637⟩,⟨⟨(R u27 Z945 27),Z5326,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R Z7144 u99 99),Z1656,Z1656⟩,(R u121 Z2981 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z6217 u52 52) u116 116),Z1206,Z1206⟩,⟨(R u46 Z2348 46),(R (R (R Z7648 u52 52) u98 98) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3277⟩,⟨⟨(R u27 Z522 27),(R (R Z4767 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R Z6781 u68 68),Z1394,Z1394⟩,(R (R Z2644 u99 99) u116 116),Z3443⟩,⟨⟨Z760,(R (R Z4902 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1558 27),(R Z6996 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2884 u40 40) u52 52),Z3724⟩,⟨⟨(R Z1014 u52 52),Z5401,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1880 37),(R Z7213 u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u108 Z3097 108),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4528,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,Z6484,Z1236,Z1236⟩,⟨Z2415,(R (R Z7736 u98 98) u99 99),Z2415,Z2415⟩,Z3300⟩,⟨⟨(R u108 Z610 108),(R (R Z4793 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),(R (R (R Z6825 u52 52) u68 68) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2755,Z3517⟩,⟨⟨(R Z798 u8 8),Z5060,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),Z7041,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2931 121),Z3775⟩,⟨⟨(R u21 Z1098 21),Z5567,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1972 37),Z7284,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3155,(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z5848,Z1137,Z1137⟩,⟨(R Z2193 u44 44),(R Z7451 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4680,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1329,Z6710,Z1329,Z1329⟩,⟨(R u104 Z2470 104),(R (R Z7849 u52 52) u116 116),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3337⟩,⟨⟨Z683,(R (R Z4827 u8 8) u72 72),Z683,Z683⟩,⟨Z1510,(R (R (R Z6879 u52 52) u68 68) u116 116),Z1510,Z1510⟩,Z2802,Z3598⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5175,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1643,(R Z7109 u99 99),Z1643,Z1643⟩,(R u57 Z2953 57),Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4336,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6044,Z1182,Z1182⟩,⟨(R u108 Z2265 108),(R (R (R (R Z7527 u52 52) u82 82) u98 98) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3265⟩,⟨⟨Z497,(R (R Z4747 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1380 91),(R Z6747 u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2563 u52 52),Z3384⟩,⟨⟨(R Z723 u110 110),(R (R Z4876 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1538,(R Z6947 u82 82),Z1538,Z1538⟩,Z2847,Z3644⟩,⟨⟨(R u91 Z973 91),Z5339,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7169 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 (R u27 Z3014 27) 57),Z3881⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4444,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1214,(R Z6312 u98 98),Z1214,Z1214⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R (R Z7682 u52 52) u116 116),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3281⟩,⟨⟨(R u91 Z557 91),(R (R Z4776 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z6788 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 Z2703 37),Z3449⟩,⟨⟨(R Z772 u77 77),Z4937,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1565 27),(R Z7004 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u104 Z2893 104),Z3746⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5414,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1891 101),(R Z7238 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3110 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z298,Z4544,Z298,Z298⟩,⟨Z1245,(R (R (R Z6556 u52 52) u98 98) u116 116),Z1245,Z1245⟩,⟨Z2427,(R Z7760 u98 98),Z2427,Z2427⟩,Z3304⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R Z4797 u8 8) u72 72),(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R u13 Z1450 13),(R (R (R Z6835 u52 52) u68 68) u116 116),(R u13 Z1450 13),(R u13 Z1450 13)⟩,Z2771,Z3524⟩,⟨⟨(R Z803 u8 8),Z5077,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1614,Z7051,Z1614,Z1614⟩,(R u121 Z2937 121),Z3786⟩,⟨⟨(R u21 Z1102 21),Z5639,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 (R u100 Z2049 100) 104),(R (R Z7289 u52 52) u116 116),(R u104 (R u100 Z2049 100) 104),(R u104 (R u100 Z2049 100) 104)⟩,(R u46 Z3166 46),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5857,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z2250 108),(R Z7458 u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3219⟩,⟨⟨Z463,Z4704,Z463,Z463⟩,⟨Z1345,(R (R Z6722 u68 68) u99 99),Z1345,Z1345⟩,(R u108 Z2480 108),Z3352⟩,⟨⟨(R u46 Z687 46),(R (R Z4838 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1516,(R (R Z6897 u52 52) u116 116),Z1516,Z1516⟩,Z2806,Z3614⟩,⟨⟨Z896,Z5192,Z896,Z896⟩,⟨Z1648,Z7126,Z1648,Z1648⟩,(R u121 Z2973 121),Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u85 85),(R Z6130 u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R (R Z7538 u82 82) u99 99),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,Z3269⟩,⟨⟨Z506,(R (R Z4752 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1384 91),(R (R Z6754 u68 68) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2592 u82 82) u98 98),Z3390⟩,⟨⟨(R u13 Z728 13),(R (R Z4887 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1542,(R (R (R Z6955 u52 52) u82 82) u116 116),Z1542,Z1542⟩,(R Z2857 u103 103),Z3663⟩,⟨⟨(R u91 Z982 91),Z5369,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7193 u99 99),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4464,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1223,Z6340,Z1223,Z1223⟩,⟨Z2389,(R (R (R Z7693 u52 52) u98 98) u116 116),Z2389,Z2389⟩,Z3291⟩,⟨⟨Z576,(R (R Z4783 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1403 27),(R (R Z6794 u68 68) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3471⟩,⟨⟨Z781,Z4955,Z781,Z781⟩,⟨(R u27 Z1572 27),(R Z7008 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2900,Z3752⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5427,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z7252 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3136 121),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4608,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R Z6599 u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2433 u103 103),(R (R (R Z7764 u52 52) u98 98) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3308⟩,⟨⟨Z671,(R (R Z4802 u8 8) u72 72),Z671,Z671⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R (R (R Z6844 u52 52) u68 68) u98 98) u116 116),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,(R Z2778 u38 38),Z3546⟩,⟨⟨Z809,Z5084,Z809,Z809⟩,⟨Z1622,Z7071,Z1622,Z1622⟩,(R u121 Z2941 121),Z3811⟩,⟨⟨Z1106,Z5735,Z1106,Z1106⟩,⟨(R u57 Z2074 57),(R Z7410 u82 82),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u46 Z3178 46),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z5749,Z1111,Z1111⟩,⟨(R u46 Z2134 46),(R Z7434 u98 98),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3195⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4648,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6692 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2445,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2445,Z2445⟩,Z3316⟩,⟨⟨(R u13 Z676 13),(R (R Z4811 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1500,(R (R (R (R Z6852 u52 52) u68 68) u99 99) u116 116),Z1500,Z1500⟩,Z2784,Z3568⟩,⟨⟨Z822,Z5120,Z822,Z822⟩,⟨Z1630,Z7081,Z1630,Z1630⟩,Z2946,Z3820⟩⟩,⟨⟨⟨Z35,Z4288,Z35,Z35⟩,⟨(R u21 Z1151 21),(R Z5962 u68 68),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 (R u100 Z2257 100) 108),(R (R Z7485 u52 52) u116 116),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,Z3257⟩,⟨⟨Z480,Z4728,Z480,Z480⟩,⟨(R Z1357 u82 82),(R Z6736 u68 68),(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R u121 Z2525 121),Z3372⟩,⟨⟨Z709,(R (R Z4850 u8 8) u72 72),Z709,Z709⟩,⟨Z1528,(R (R Z6913 u52 52) u116 116),Z1528,Z1528⟩,Z2819,Z3632⟩,⟨⟨Z908,Z5321,Z908,Z908⟩,⟨Z1653,(R Z7136 u98 98),Z1653,Z1653⟩,(R u121 Z2978 121),Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4380,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1200 u85 85),(R Z6196 u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 Z2341 46),(R Z7565 u82 82),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3274⟩,⟨⟨Z511,(R (R Z4764 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1390 91),(R Z6762 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2616 u52 52),Z3437⟩,⟨⟨Z755,(R (R Z4899 u8 8) u72 72),Z755,Z755⟩,⟨Z1548,(R Z6983 u99 99),Z1548,Z1548⟩,Z2868,Z3716⟩,⟨⟨Z1001,Z5398,Z1001,Z1001⟩,⟨(R Z1788 u36 36),(R Z7210 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3076 u44 44) u52 52),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4512,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1231,(R (R Z6477 u52 52) u116 116),Z1231,Z1231⟩,⟨Z2411,(R (R Z7727 u52 52) u116 116),Z2411,Z2411⟩,Z3297⟩,⟨⟨Z603,(R (R Z4790 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1424 91),(R (R Z6805 u68 68) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2740 101),Z3496⟩,⟨⟨Z790,Z5039,Z790,Z790⟩,⟨(R u91 Z1590 91),(R (R Z7033 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2923 57),Z3760⟩,⟨⟨Z1095,Z5492,Z1095,Z1095⟩,⟨(R u37 Z1969 37),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3144 121),(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4172,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5796,Z1115,Z1115⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z7448 u98 98),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u1 Z408 1),Z4664,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6698 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2467 108),(R (R Z7843 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3325⟩,⟨⟨(R u46 (R u13 Z680 13) 46),(R (R Z4822 u8 8) u72 72),(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨Z1505,(R Z6875 u68 68),Z1505,Z1505⟩,Z2797,Z3575⟩,⟨⟨(R Z828 u72 72),Z5145,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1640,(R Z7090 u82 82),Z1640,Z1640⟩,(R u57 Z2950 57),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R (R Z6016 u52 52) u68 68) u116 116),Z1167,Z1167⟩,⟨(R u108 Z2262 108),(R (R (R Z7518 u52 52) u82 82) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3262⟩,⟨⟨Z486,(R (R Z4738 u8 8) u72 72),Z486,Z486⟩,⟨(R u27 Z1377 27),(R (R (R Z6744 u52 52) u68 68) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2551,Z3378⟩,⟨⟨(R (R Z720 u77 77) u110 110),(R (R Z4857 u8 8) u72 72),(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1535,(R Z6937 u99 99),Z1535,Z1535⟩,Z2837,Z3639⟩,⟨⟨(R u27 Z954 27),Z5333,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,(R (R Z7163 u52 52) u116 116),Z1657,Z1657⟩,(R u121 Z2982 121),Z3875⟩⟩,⟨⟨⟨Z149,Z4416,Z149,Z149⟩,⟨Z1208,(R (R Z6218 u52 52) u116 116),Z1208,Z1208⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z7650 u98 98),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3278⟩,⟨⟨(R u27 Z531 27),(R (R Z4768 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),(R Z6782 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2645 u99 99) u116 116),Z3445⟩,⟨⟨Z768,(R (R Z4903 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1559 27),(R (R (R Z6997 u52 52) u98 98) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2887,Z3742⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5402,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1883 37),(R Z7229 u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z3100 u116 116),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4532,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1238,Z6487,Z1238,Z1238⟩,⟨Z2418,(R (R (R (R Z7737 u52 52) u98 98) u99 99) u116 116),Z2418,Z2418⟩,Z3301⟩,⟨⟨(R Z612 u68 68),(R (R Z4794 u8 8) u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1428 91),(R Z6826 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2758,Z3519⟩,⟨⟨(R Z799 u8 8),Z5066,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R Z7043 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2932 121),Z3776⟩,⟨⟨(R u21 Z1099 21),Z5568,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1973 37),Z7285,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3158,(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5849,Z1141,Z1141⟩,⟨(R u108 Z2197 108),(R Z7452 u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z441 65),Z4684,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z6712,Z1330,Z1330⟩,⟨Z2471,(R (R Z7850 u52 52) u116 116),Z2471,Z2471⟩,Z3339⟩,⟨⟨(R u46 Z684 46),(R (R Z4829 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1511,(R (R (R Z6880 u52 52) u68 68) u116 116),Z1511,Z1511⟩,Z2803,Z3603⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5177,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1644,(R (R Z7114 u52 52) u116 116),Z1644,Z1644⟩,(R u57 Z2954 57),Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R (R Z6085 u52 52) u116 116),Z1184,Z1184⟩,⟨(R u108 (R u100 Z2266 100) 108),(R (R Z7528 u82 82) u98 98),(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,Z3266⟩,⟨⟨Z498,(R (R Z4748 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1381 91),(R Z6749 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2588 u98 98) u116 116),Z3385⟩,⟨⟨Z724,(R (R Z4882 u8 8) u72 72),Z724,Z724⟩,⟨Z1539,(R Z6948 u82 82),Z1539,Z1539⟩,(R Z2853 u103 103),Z3645⟩,⟨⟨(R u91 Z977 91),Z5341,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7190,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 (R u27 Z3015 27) 57),Z3882⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4448,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1216,(R Z6315 u99 99),Z1216,Z1216⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z7683 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3282⟩,⟨⟨Z560,(R (R Z4777 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1400 27),(R (R (R Z6789 u52 52) u68 68) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3467⟩,⟨⟨(R Z773 u77 77),Z4947,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1566 27),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2894,Z3747⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5415,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u101 Z1892 101),(R (R Z7244 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3112 57),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R Z1248 u72 72),(R Z6558 u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2429 u103 103),(R Z7761 u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3305⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R Z4798 u8 8) u72 72),(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R Z6837 u68 68),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,(R Z2774 u38 38),Z3525⟩,⟨⟨Z804,Z5079,Z804,Z804⟩,⟨Z1616,Z7052,Z1616,Z1616⟩,(R u121 Z2938 121),Z3787⟩,⟨⟨(R u21 Z1103 21),Z5687,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u104 (R u100 Z2054 100) 104),Z7290,(R u104 (R u100 Z2054 100) 104),(R u104 (R u100 Z2054 100) 104)⟩,(R u46 Z3172 46),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u85 85),Z5869,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R Z7460 u99 99),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3233⟩,⟨⟨Z471,Z4712,Z471,Z471⟩,⟨Z1352,(R (R (R Z6727 u52 52) u68 68) u116 116),Z1352,Z1352⟩,(R u104 Z2481 104),Z3353⟩,⟨⟨(R u46 Z689 46),(R (R Z4840 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1518,Z6902,Z1518,Z1518⟩,Z2811,Z3615⟩,⟨⟨Z898,Z5202,Z898,Z898⟩,⟨Z1649,(R Z7132 u98 98),Z1649,Z1649⟩,(R u121 Z2974 121),Z3859⟩⟩,⟨⟨⟨Z88,Z4356,Z88,Z88⟩,⟨(R Z1196 u85 85),(R (R Z6154 u52 52) u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2272 108),(R (R (R Z7557 u52 52) u82 82) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3270⟩,⟨⟨Z507,(R (R Z4753 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1385 91),(R (R Z6755 u68 68) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3415⟩,⟨⟨Z733,(R (R Z4888 u8 8) u72 72),Z733,Z733⟩,⟨Z1543,(R Z6972 u98 98),Z1543,Z1543⟩,(R Z2858 u103 103),Z3665⟩,⟨⟨Z985,Z5371,Z985,Z985⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7198 u52 52) u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4468,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1224 u8 8),(R (R (R Z6385 u52 52) u82 82) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2391,(R Z7694 u98 98),Z2391,Z2391⟩,Z3292⟩,⟨⟨Z582,(R (R Z4784 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1404 27),(R (R (R Z6796 u68 68) u82 82) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3472⟩,⟨⟨Z783,Z4962,Z783,Z783⟩,⟨(R u91 Z1580 91),(R (R Z7027 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u104 Z2901 104),Z3754⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5457,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R (R Z7253 u52 52) u98 98) u116 116),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z3137 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4616,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R (R Z6674 u52 52) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2434 u103 103),(R (R (R Z7765 u52 52) u98 98) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3310⟩,⟨⟨(R u13 Z672 13),(R (R Z4804 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R Z1495 u85 85),(R (R Z6845 u68 68) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2779 u38 38),Z3547⟩,⟨⟨Z813,Z5086,Z813,Z813⟩,⟨Z1623,(R Z7072 u98 98),Z1623,Z1623⟩,(R u121 Z2942 121),Z3813⟩,⟨⟨Z1107,Z5736,Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R Z7424 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3180,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21918 ok21918)
