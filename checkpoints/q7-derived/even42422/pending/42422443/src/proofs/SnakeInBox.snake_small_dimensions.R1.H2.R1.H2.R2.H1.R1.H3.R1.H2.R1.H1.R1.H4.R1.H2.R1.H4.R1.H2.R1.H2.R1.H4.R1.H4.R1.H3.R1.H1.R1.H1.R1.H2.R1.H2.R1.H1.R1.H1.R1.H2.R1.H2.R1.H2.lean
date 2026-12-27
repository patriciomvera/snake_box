import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 1062957271447371844) (lf 57349)) (node (lf 55528894275619) (lf 1135030264486920288) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 9150611983537613340730) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664420122824) (lf 7231817309306648477710) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7379454317793767399558) (lf 3309935) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524425) (lf 7379400274593406222360) (lf 12416524425) (lf 12416524425)) (node (lf 6107586579) (lf 1112518859862933518) (lf 6107586579) (lf 6107586579)) (node (lf 16175177905) (lf 738675005982015514) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 878288799225069596) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 9371729701549977747484) (lf 1466419) (lf 1466419)) (node (lf 6107586587) (lf 16577691740) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 8707655924293503942688) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326811) (lf 1026927929101942830) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074669) (lf 9371846801737359360040) (lf 16980074669) (lf 16980074669)) (node (lf 12987084341976450695200) (lf 8707502788712033533960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293455) (lf 8781713118765142343716) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3293515) (lf 999920069864292422) (lf 1597587)) (node (lf 6641602578041397330052) (lf 1144052856904466556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 8412724220483030745172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 738668408912248846) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598986) (lf 3219847) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 34637904994319) (lf 7896044216647034552344) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 10737836064) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 792718201510559770) (lf 2056371) (lf 2056371))) (node (node (lf 828750302635278472) (lf 1144021518205829148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93696104730989123072213014) (lf 9150485866255372320796) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 990890336124108848) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549853) (lf 1062937480238071840) (lf 16980549853) (lf 16980549853))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 1135009372759752860) (lf 9297996777246626889772) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930162520101) (lf 738665110377365512) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326235) (lf 13154385988) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3539291) (lf 8707863122861712195676) (lf 1105927)) (node (lf 15503532199) (lf 1134993977180651550) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 9298276031209849946212) (lf 1925327) (lf 1925327)) (node (lf 132507057627309) (lf 792711605111881742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97317584773257) (lf 107213659177000) (lf 97317584773257) (lf 97317584773257)) (node (lf 1071961176731410598) (lf 1080950782456741916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255893) (lf 135800424497184) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 1062934181703106586) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521691) (lf 878297596123529256) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 135802840416324) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555360443547838) (lf 129753378816036) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357598865) (lf 1035935129564659776) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819325103) (lf 9371954890327439704108) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 792708306576998408) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 129757271130206) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205143286557491204) (lf 3457381) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724719606218145800) (lf 131955623592020) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989319) (lf 98415418064904) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 8191345238716696985614) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046451145162756) (lf 878287699444989976) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783057) (lf 6862963500321660567580) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950537) (lf 990882085961695268) (lf 16711950537) (lf 16711950537)) (node (lf 2023639) (lf 8117306070738196004896) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 878307491996762156) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 135805658841168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162371) (lf 90165322760228) (lf 3162371) (lf 3162371))) (node (node (lf 7084274890716363292816) (lf 1026937276360065108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953526433) (lf 1080981569990737966) (lf 12953526433) (lf 12953526433)) (node (lf 15504023721) (lf 999873890375827464) (lf 15504023721) (lf 15504023721)) (node (lf 3473717) (lf 96765613752368) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 8781641078763290329156) (lf 286727)) (node (lf 55528088969221) (lf 1117018065000661092) (lf 55528088969221) (lf 55528088969221)) (node (lf 8412670170696942895236) (lf 1144046259633373248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664419893416) (lf 693632416530776078) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 11611021445) (lf 3424627) (lf 11611021445) (lf 11611021445)) (node (lf 164929965760548) (lf 9150287705672744402968) (lf 164929965760548) (lf 164929965760548)) (node (lf 8043744303020015894674) (lf 1112479278249050138) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 8707601877799440515098) (lf 1007715) (lf 1007715))) (node (node (lf 2214797321) (lf 878300893853155356) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 9150395794262824747036) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 15838666860) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 8117450185926272122912) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326799) (lf 1135014320159031342) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980123829) (lf 8412724196293774934056) (lf 16980123829) (lf 16980123829)) (node (lf 15101321377) (lf 6493947543058389352456) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 11811815472) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73733) (lf 3244369) (lf 1062971565098647622) (lf 73733)) (node (lf 8412526040113556504708) (lf 774704907478728732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646729) (lf 1135039061720793172) (lf 1646729) (lf 1646729)) (node (lf 59930565189677) (lf 8707601871202370748430) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 927828394321764486) (lf 3473789) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61027123585039) (lf 9150422813661565763608) (lf 61027123585039) (lf 61027123585039)) (node (lf 134705007206597) (lf 1112485875721568288) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389599349) (lf 8707655920994969059354) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859659795) (lf 878300893987373086) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515671) (lf 8412670146501176623132) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 135802839941188) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023824991) (lf 8781641058972081029152) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 35736342749209) (lf 954870335869190202) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 9371846803936382615596) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 8707601867903835865096) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490079) (lf 15838576710) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 1062970466929311836) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 954857688666898476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398220994) (lf 98418102820912) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855504637150434525356) (lf 8781442890692871716878) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 221203) (lf 107214867136570) (lf 221203) (lf 221203)) (node (lf 1450033) (lf 6420223628153316507676) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 16577232932) (lf 15101255881) (lf 15101255881)) (node (lf 16980549813) (lf 999883785980477466) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813403) (lf 900827139132686376) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 1080990364875931676) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 135804450734150) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 792723699068698660) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954577) (lf 1144021520621748288) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 1080990365949673516) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 882780298453483528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 15972958318) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152083657170948) (lf 3457383) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318121824393) (lf 1144031962760986710) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989263) (lf 1112510063367127048) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 8707863079980758712334) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 878297595049787416) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 9297933718055750565916) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227720) (lf 13153894451) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693419988264583224) (lf 10737991712) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 34636831121423) (lf 1026927928967725100) (lf 34636831121423) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 9298113863140357341214) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371950412022486253726) (lf 1112518865097424988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3514795) (lf 90168543985700) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624741008) (lf 1135023667417153620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 9298185929530488422446) (lf 1597507) (lf 1597507)) (node (lf 16711999657) (lf 8191345235418162102280) (lf 16711999657) (lf 16711999657)) (node (lf 3424567) (lf 1071953475720052784) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 999906878006476868) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1117019164512288870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56629748359175) (lf 9371954905720602493000) (lf 56629748359175) (lf 56629748359175)) (node (lf 7315742819) (lf 720654010402734094) (lf 7315742819) (lf 7315742819))) (node (node (lf 112160656195716) (lf 3375481) (lf 112160656195716) (lf 112160656195716)) (node (lf 15906250925) (lf 7379409281792660979736) (lf 15906250925) (lf 15906250925)) (node (lf 5704933445) (lf 882803943590625306) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 10335338522) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330428900450345598984) (lf 954870333855924252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 7896044218846057807900) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 882802288551682096) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227619436) (lf 882793496485330976) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 122606218076303) (lf 900827139937992756) (lf 122606218076303) (lf 122606218076303)) (node (lf 12148121757) (lf 1135039058768003112) (lf 12148121757) (lf 12148121757)) (node (lf 7181475939) (lf 8707556831907562078216) (lf 7181475939) (lf 7181475939)) (node (lf 3375385) (lf 130853695766576) (lf 3375385) (lf 3375385)))) (node (node (node (lf 565253) (lf 3391829) (lf 129750962896966) (lf 565253)) (node (lf 6912548903) (lf 1008892088102420508) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 9150621006130030886998) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 9530114062) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731956873) (lf 3408255) (lf 9731956873) (lf 9731956873)) (node (lf 97318524477583) (lf 1080980469002698776) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834326425623) (lf 1112496870838009888) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 8117450182627737239578) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957988797898440714) (lf 963877533244899358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 9371900838335818137628) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 1112510067393658948) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711704186634747966) (lf 1062937481580478496) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293657) (lf 1116999922454822970) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 9298113870836938735660) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 9127378952) (lf 15906676963) (lf 15906676963)) (node (lf 3326241) (lf 14898937936) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 1144013271063314484) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611405) (lf 1112479277041090568) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 8707745986390446866446) (lf 1957999) (lf 1957999))) (node (node (lf 945853788618670227) (lf 117660831580246) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416605737) (lf 7895963154052764991516) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430052505) (lf 882803944261713956) (lf 14430052505) (lf 14430052505)) (node (lf 9298276040562678857908) (lf 8191345245313766752282) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345243) (lf 1026927928699289640) (lf 14832345243) (lf 14832345243)) (node (lf 3825541145) (lf 1144046257217454108) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 16576938054) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023611969) (lf 8781442902787499622436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863938201) (lf 1026930679290298440) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862583857) (lf 6862999539014284247086) (lf 70922862583857) (lf 70922862583857)) (node (lf 13208400242012121219110) (lf 8707745983091911983112) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178801) (lf 8191237171017337569328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 1144037460319125600) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714383) (lf 12013649934) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762366017710) (lf 6493974574551758274586) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 132503030800529) (lf 7822203199355556839452) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867253129368) (lf 573491) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523849851) (lf 129753110380576) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696870927) (lf 1144021519279570988) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325083) (lf 8412490009113151242280) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 6051171642093026263048) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211529) (lf 1071946878650286116) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 131955758227542) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 8264979113515059462196) (lf 1728707) (lf 1728707)) (node (lf 16175112361) (lf 8707863076682223829000) (lf 16175112361) (lf 16175112361)) (node (lf 3359035) (lf 8707863098672456384560) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 120952453726278) (lf 1204359)) (node (lf 125906229436579) (lf 138554572824700) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1144046260170244168) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 720654014295048206) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 6862999526919656341528) (lf 15906218149) (lf 15906218149)) (node (lf 7852433477) (lf 1112511164086730778) (lf 7852433477) (lf 7852433477)) (node (lf 2023651) (lf 129752707727386) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349897) (lf 1035935127148740636) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443154597) (lf 9150422815860589019164) (lf 16443154597) (lf 16443154597)) (node (lf 53332555767837) (lf 98418102419504) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599021) (lf 1071944679626948640) (lf 16980599021) (lf 16980599021))) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864793395117523100) (lf 8264925065921484406828) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15369789603) (lf 720650715760164872) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 120959433146436) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 120954869743696) (lf 13221568645)) (node (lf 6912598055) (lf 774706006990356510) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 1117024664016584800) (lf 1794253) (lf 1794253)) (node (lf 139104396091627) (lf 130851414065166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97317584773263) (lf 107215269134347) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221903) (lf 6862900449926877265948) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248573974) (lf 990879885126164512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564533) (lf 882790197950447642) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983818403986) (lf 1116999920575774750) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1368215) (lf 9371909845535072895004) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 1062957272185798724) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578824383) (lf 11006427172) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10625756967207516209176) (lf 954870336271843392) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 8412724198492798189612) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 122060555403356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 747680011046158471) (lf 3514795) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 31339370061833) (lf 1008916277358231624) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465223) (lf 882780298319126536) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 999877188910628878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704491033) (lf 16107724944) (lf 5704491033) (lf 5704491033)) (node (lf 1369129474381414440) (lf 1080956280014962716) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101239449) (lf 135800692457508) (lf 15101239449) (lf 15101239449)) (node (lf 974935) (lf 90170691190816) (lf 974935) (lf 974935))) (node (node (lf 14832378013) (lf 1135014319756378152) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 7895981169550786134046) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612319) (lf 129749620490291) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 8117450188125295378468) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 106113677861009) (lf 1135017070347386952) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575601) (lf 9298059828740921819182) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 990866690986786824) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 990888681219342384) (lf 3326257) (lf 3326257)))) (node (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 6198808653873847435288) (lf 11342749833) (lf 11342749833)) (node (lf 184724396580942) (lf 98415820718094) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 720660611364814874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 131954482806808) (lf 14429642899) (lf 14429642899)) (node (lf 8855234388183685070992) (lf 8486285986010308657180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869907) (lf 2023504) (lf 6241869907) (lf 6241869907)) (node (lf 8523833403) (lf 792721500045443104) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 900827139535339566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953542829) (lf 8412553059507934543912) (lf 12953542829) (lf 12953542829)) (node (lf 70925010313297) (lf 639585918575034376) (lf 70925010313297) (lf 70925010313297)) (node (lf 3162383) (lf 990882086565675044) (lf 3162383) (lf 3162383))) (node (node (lf 24741763391523) (lf 1026943873429831776) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953868501719538221060) (lf 9297996781644673400884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712081609) (lf 1062924287440945160) (lf 16712081609) (lf 16712081609)) (node (lf 3506491) (lf 1062957271447289924) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1071964470836330564) (lf 286725)) (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 9298185936127558189114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117024664420122792) (lf 693632412638461966) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 7895909108658213191704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698586323) (lf 738675004706947098) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 738675006653104154) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214797335) (lf 878294296783290396) (lf 2214797335) (lf 2214797335)) (node (lf 434227) (lf 6862999529118679597084) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 14899634270) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 8781442900588476366880) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357582479) (lf 1035935128356700206) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980074653) (lf 8265096200508301541416) (lf 16980074653) (lf 16980074653)) (node (lf 12987084341976450596896) (lf 8781289765007005958152) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326223) (lf 1062939680603734052) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3342667) (lf 1062970465587003462) (lf 1597603)) (node (lf 8412526040113757855906) (lf 756688309945958424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646789) (lf 9298167936022699835476) (lf 1646789) (lf 1646789)) (node (lf 1126030764565946594) (lf 738668409583337486) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123601455) (lf 8264979098121896673304) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804037) (lf 12013797408) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 792718202181648410) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 1515699) (lf 9298059818845317169180) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 990888683031461936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980484317) (lf 87969520812064) (lf 16980484317) (lf 16980484317))) (node (node (lf 18144022470681) (lf 1144021519816441908) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671294636188) (lf 9371783753541599313964) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 55531981545509) (lf 738665111048454152) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490077) (lf 655430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 8781650099156684619868) (lf 1006706695)) (node (lf 11745419427) (lf 1144001176435408926) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 9372063007504822370404) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 8117360104038119899150) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 792721505079378056) (lf 107213927612460) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150857) (lf 11006271524) (lf 14430150857) (lf 14430150857)) (node (lf 16712114357) (lf 1071941381092065306) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 878300894658461736) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 9150611967044938924060) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 12013142086) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 130852890460196) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 131954483134528) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 9150611975841031946284) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 8117360100739585015816) (lf 15369543845) (lf 15369543845)) (node (lf 3457321) (lf 130856782774366) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152082650513412) (lf 3359079) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 1135023663994601556) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 98415418146824) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 8707854072781503954958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645553131524) (lf 878288798956634136) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132504104607919) (lf 7822194192156302082076) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101141145) (lf 1112510065246175268) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 738678308409212960) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 900827139401121836) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 1080959578684112926) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 16576938064) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195139) (lf 990882084149575716) (lf 3195139) (lf 3195139))) (node (node (lf 8264866511433774596240) (lf 1035944475614822484) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953460897) (lf 8412724199592309817390) (lf 12953460897) (lf 12953460897)) (node (lf 16712081639) (lf 1062924286098538504) (lf 16712081639) (lf 16712081639)) (node (lf 3522869) (lf 990888681219424304) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 990899678751719492) (lf 548871)) (node (lf 55528894341157) (lf 1135032463510175844) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9371900862525073948744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664285675688) (lf 87970459942926) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 11611119761) (lf 3473779) (lf 11611119761) (lf 11611119761)) (node (lf 11879686309) (lf 9297861658262689251352) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 12013748250) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 8781388854094412939290) (lf 1007699) (lf 1007699))) (node (node (lf 3825475609) (lf 878304192388087836) (lf 3825475609) (lf 3825475609)) (node (lf 1482931) (lf 9297969746852769595420) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 16577822828) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 8191237162221244547104) (lf 2072701) (lf 2072701))) (node (node (lf 122608365609119) (lf 1144021519413788718) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953428125) (lf 1080987067146305576) (lf 12953428125) (lf 12953428125)) (node (lf 15101304993) (lf 7231817306008113594376) (lf 15101304993) (lf 15101304993)) (node (lf 3277077) (lf 120958090969136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 1071978764487606342) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 783712106733486108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 9298276022413756923988) (lf 745551) (lf 745551)) (node (lf 68726792478765) (lf 96766553096206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927837190414786694) (lf 3539325) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11142112670088899641358) (lf 9297996766251510611992) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1098999269653364932) (lf 882793492458659872) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131109) (lf 8781442897289941483546) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738740763) (lf 878304192522305566) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023609) (lf 1080980469271134236) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 107764152664132) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 990879887542419488) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793625) (lf 1008913531397734458) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426180) (lf 8781388844198808289288) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522847) (lf 15972810822) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 1062971566440939614) (lf 4764852231)) (node (lf 1384489) (lf 1026915282704957484) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 806229004821676040) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368015970476) (lf 882783596988366862) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1812127763) (lf 107215269789760) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 6641584557038233780252) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950551) (lf 792723697793630244) (lf 16711950551) (lf 16711950551)) (node (lf 16443547861) (lf 1062934181703188506) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805813403) (lf 954870334661230632) (lf 10805813403) (lf 10805813403)) (node (lf 4362543145) (lf 9150620974244193681436) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 122052099489843) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 792723699739787300) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454623) (lf 954873085252239432) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1144046258291195948) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 882802288686039088) (lf 3408175) (lf 3408175)))) (node (node (node (lf 84122371432583) (lf 3506535) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653543) (lf 1035951069262037088) (lf 11879653543) (lf 11879653543)) (node (lf 7449731087) (lf 1112511162878771208) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 999877191192526862) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833297) (lf 9371720694350722990108) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008923978503880856) (lf 13154803780) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2040053) (lf 10738073632) (lf 2040053) (lf 2040053))) (node (node (lf 52229017165839) (lf 131954482970668) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 1080987066475216926) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 135804451029084) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 990882084149657636) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671490523280) (lf 1144030866671910996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 565315) (lf 9298276001523035996206) (lf 565315) (lf 565315)) (node (lf 15503794345) (lf 8707854069482969071624) (lf 15503794345) (lf 15503794345)) (node (lf 3473719) (lf 8191345257408394657840) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8781713136357328388164) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1135033563021803622) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 9371972920119112007752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 8117288046444081840142) (lf 8255283307) (lf 8255283307))) (node (node (lf 112161729937540) (lf 3408249) (lf 112161729937540) (lf 112161729937540)) (node (lf 15906250925) (lf 6346436649659320827928) (lf 15906250925) (lf 15906250925)) (node (lf 64327672045637) (lf 1112496870435356698) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 10335420442) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929289) (lf 963877533110681628) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 8264979100320919928860) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 882803945067020336) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619420) (lf 87966299504672) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 122606218043535) (lf 954870335466537012) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980025517) (lf 1144046258022760488) (lf 16980025517) (lf 16980025517)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (node (lf 3408153) (lf 11812208688) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 999920069864292432) (lf 4630814725)) (node (lf 3154436131) (lf 131951865495580) (lf 3154436131) (lf 3154436131)) (node (lf 12175328519692063621130) (lf 9150612004428334268512) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517228) (lf 120955809267726) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805715087) (lf 3441023) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221927) (lf 6198817663272125448220) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 98417028677664) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 8191237158922709663770) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402579759250) (lf 1008913529518686238) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 8265105201110486532124) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 999906881429028932) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634616894) (lf 1071944680835235872) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756950164884652056) (lf 1135014320964337722) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 9371900847131911159852) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 9127460872) (lf 15369789637) (lf 15369789637)) (node (lf 3391779) (lf 15838576720) (lf 3391779) (lf 3391779)))) (node (node (node (lf 11208302727) (lf 3342687) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 1008908580776837178) (lf 31339370061861) (lf 31339370061861)) (node (lf 1810637) (lf 12013600776) (lf 1810637) (lf 1810637)) (node (lf 61030076833839) (lf 8781532962685419290638) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1946361875) (lf 123158389719136) (lf 1946361875) (lf 1946361875)) (node (lf 1369121227842879528) (lf 8264898035527627112476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868569) (lf 1112496871106445348) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 8707854079378573721626) (lf 991351) (lf 991351))) (node (node (lf 14832345243) (lf 1035935127954047016) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 9298275991627431346204) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 120958292295760) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889590881) (lf 792723702961012772) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677893777) (lf 1035937878545055816) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862534689) (lf 8412553062806469427246) (lf 70922862534689) (lf 70922862534689)) (node (lf 13208400238163494748198) (lf 8781532959386884407304) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211569) (lf 8707746005082144538672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653541) (lf 131956831551590) (lf 11879653541) (lf 11879653541)) (node (lf 1513262256791076936) (lf 806241099852414990) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8855513644349823500462) (lf 7231844337501482516506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607889) (lf 7895990175650529263644) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867118911640) (lf 1466438) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615707) (lf 130852622024736) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 9371720700947792756776) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329681) (lf 78074452492296) (lf 70925010329681) (lf 70925010329681)) (node (lf 3227913) (lf 90168544067620) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8412553066105004310580) (lf 1859779) (lf 1859779)) (node (lf 16711983305) (lf 8781650052977196253192) (lf 16711983305) (lf 16711983305)) (node (lf 3391803) (lf 8781650074967428808752) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 122052099571782) (lf 1335431)) (node (lf 99517145063557) (lf 139654084452478) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 9298276015816687157320) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 90169483231246) (lf 15906726115) (lf 15906726115))) (node (node (lf 25840603750407) (lf 3506553) (lf 25840603750407) (lf 25840603750407)) (node (lf 1941677) (lf 9150395792063801491480) (lf 1941677) (lf 1941677)) (node (lf 12544308438262509879364) (lf 738678303241830432) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 130852219371546) (lf 2023635) (lf 2023635))) (node (node (lf 10805780617) (lf 131954482839580) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 9297996768450533867548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 96762392371248) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 87969520730144) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671697354924) (lf 1080962878158569516) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8634112179769926238370) (lf 90169080578056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 122058944790596) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1062971565098647632) (lf 1351813)) (node (lf 11342766243) (lf 963857191340261406) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 1135039062526099552) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 9530507278) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805715081) (lf 107212585435160) (lf 10805715081) (lf 10805715081)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038163) (lf 1071944679626792992) (lf 14967038163) (lf 14967038163)) (node (lf 7852433461) (lf 84667764621338) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621714) (lf 1135014319085289502) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023591) (lf 8412724189696705167388) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 1112518863486812228) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140203773386943) (lf 11006509092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357631641) (lf 963877535526600768) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 1080987067414741036) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 129757136912476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145828) (lf 131954818285640) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6376005711) (lf 882803942382665736) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 1062927584633339918) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5704687641) (lf 136352529252472) (lf 5704687641) (lf 5704687641)) (node (lf 132503030849709) (lf 9297915703657241051164) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711852233) (lf 98417297195044) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 6493992592248802672672) (lf 2040055) (lf 2040055))) (node (node (lf 1810589) (lf 1144021519011135528) (lf 1810589) (lf 1810589)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 129754385449040) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421467232) (lf 8191237164420267802660) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 123705863905425) (lf 1144024269602144328) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575585) (lf 9371846805035894243374) (lf 12953575585) (lf 12953575585)) (node (lf 1108016365720846502) (lf 999873890375745544) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375413) (lf 999895880608301104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 6420169582758764707864) (lf 101716705222793) (lf 101716705222793)) (node (lf 184724396580936) (lf 135799216062478) (lf 184724396580936) (lf 184724396580936)) (node (lf 16175194349) (lf 90170288537626) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320592) (lf 1080959578549895196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255152219) (lf 14764703795) (lf 8255152219) (lf 8255152219)) (node (lf 17114833147) (lf 792721500716531744) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 954870335063883822) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953542813) (lf 1080966176425066536) (lf 12953542813) (lf 12953542813)) (node (lf 53332555735073) (lf 639585919246123016) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211535) (lf 8707863092075386617892) (lf 3211535) (lf 3211535))) (node (node (lf 29139809902627) (lf 1035951072684589152) (lf 29139809902627) (lf 29139809902627)) (node (lf 11953940559313576148996) (lf 9371846808334429126708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081577) (lf 6051225688587089690638) (lf 16712081577) (lf 16712081577)) (node (lf 3522875) (lf 1071964470836248644) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8191345268403510935620) (lf 90119)) (node (lf 55528357437477) (lf 1035953271707844708) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 1080987068756918336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080990369708572840) (lf 8117261024846317568014) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 122891) (lf 3359091) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 8412417942723020161048) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 806234503587856410) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 8117306067439661121562) (lf 1007733) (lf 1007733))) (node (node (lf 1677910025) (lf 783712101566103580) (lf 1677910025) (lf 1677910025)) (node (lf 483379) (lf 8412526031313100505116) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 15838576691) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 882793492593016864) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326807) (lf 131954482987054) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953493677) (lf 9298113868637915480104) (lf 12953493677) (lf 12953493677)) (node (lf 15101321437) (lf 6051225685288554807304) (lf 15101321437) (lf 15101321437)) (node (lf 3178773) (lf 107763951239216) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873787397950718084) (lf 3178833) (lf 1071977664975962182) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 810731505474502680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 9150611997831264501844) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 8117306060842591354894) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060943) (lf 8412553050711841521688) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 10738393120) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 8117360110635189665818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 878296495940796446) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 9371846795140289593372) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 999895880608145456) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703836) (lf 8191345248612301635616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 35736342749213) (lf 878307492936286266) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 8117306057544056471560) (lf 64328745918533) (lf 64328745918533)) (node (lf 3408159) (lf 14764703814) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 999920072146010204) (lf 4764803079)) (node (lf 11745419399) (lf 837764098355052588) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 9372081021903331885156) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167116) (lf 8191147080333092323342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1204243) (lf 107214061830190) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868629) (lf 12013830180) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 84670985846810) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241394717) (lf 878304193193394216) (lf 6241394717) (lf 6241394717)) (node (lf 3825639465) (lf 9298185919634883772444) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938719) (lf 16576544838) (lf 52232909938719) (lf 52232909938719)) (node (lf 9408965512754617893054) (lf 11006902308) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 1116999922857476160) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 9298185928430976794668) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 8191147077034557440008) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522857) (lf 14899216478) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605869319544422404) (lf 3408231) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 1008923973939626070) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 135798813491208) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 8781641049076476379150) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645553180676) (lf 878294296514854936) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132503030849681) (lf 8264916049926136627228) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950489) (lf 12013928496) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756623476) (lf 96767761055776) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 18144022421519) (lf 954870334929666092) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 6862999530218191224862) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161129118) (lf 1112511168515915868) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227907) (lf 999889283538534436) (lf 3227907) (lf 3227907))) (node (node (lf 8265006124671624773784) (lf 131955624009812) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115288670369) (lf 1080987067548958766) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175128777) (lf 1071931485487497224) (lf 16175128777) (lf 16175128777)) (node (lf 3359031) (lf 999895880608383024) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 8707863109667572662340) (lf 548883)) (node (lf 55528894275589) (lf 1144039662764933220) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 9371909869724328706120) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 6493974567954688507918) (lf 1925227) (lf 1925227))) (node (node (lf 13758734481) (lf 3539315) (lf 13758734481) (lf 13758734481)) (node (lf 11879686309) (lf 6198817661073102192664) (lf 11879686309) (lf 11879686309)) (node (lf 51132995625029) (lf 806241100657721370) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007667) (lf 96767358402586) (lf 1007667) (lf 1007667))) (node (node (lf 3825410057) (lf 878307490923020316) (lf 3825410057) (lf 3825410057)) (node (lf 1532083) (lf 7379535384781250838556) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 15973376110) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607277) (lf 8707745996286051516448) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 87421577519247) (lf 878304193998700596) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123821) (lf 9298167911833444024360) (lf 16980123821) (lf 16980123821)) (node (lf 123709958095008) (lf 693629114774667272) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326229) (lf 122057602613296) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 122054381387846) (lf 4630585349)) (node (lf 1368103) (lf 900805697045331996) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 9372081013107238862932) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 107761669537806) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354318991) (lf 3359103) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11142328850567662002214) (lf 8265042148516679974936) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1761367) (lf 882803943993278496) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 882790194058133530) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590831888008332066826) (lf 878307491057238046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 9150539909450900865052) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 135802840023108) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023726655) (lf 8781650066171335786528) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 35736342732825) (lf 1026927929907249210) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 8412670155297269645356) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426148) (lf 96766150443016) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178785) (lf 1048646) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764917767) (lf 3162463) (lf 1071986462277091436) (lf 4764917767)) (node (lf 26940786663461) (lf 810743600102408238) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480325) (lf 806232303356608520) (lf 15906480325) (lf 15906480325)) (node (lf 9298226494919463764140) (lf 8117450176030667472910) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 109964250185800) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 6862945485923151052828) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 792723702357032996) (lf 15101255833) (lf 15101255833)) (node (lf 16443547829) (lf 1071941381092147226) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506840682651) (lf 963877533915988008) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 9298194926834138529820) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 122053777408070) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 8117360116132747804708) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521223381137) (lf 963880284506996808) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 8117450172732132589576) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440943) (lf 882802289357127728) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 131956428898400) (lf 11342766217) (lf 11342766217)) (node (lf 16040845519) (lf 98415418540040) (lf 16040845519) (lf 16040845519)) (node (lf 140203773255855) (lf 1062927585975828494) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 106114751733905) (lf 6641611578635998052380) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253227672) (lf 13154312260) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039993) (lf 120957017227296) (lf 2039993) (lf 2039993))) (node (node (lf 52231030448159) (lf 1116999921515298860) (lf 52231030448159) (lf 52231030448159)) (node (lf 1414197357364863026) (lf 1135039058096914462) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332690051153) (lf 135804585246814) (lf 53332690051153) (lf 53332690051153)) (node (lf 3383707) (lf 999889283538616356) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1008923977362178134) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 7379535397975390371892) (lf 581699) (lf 581699)) (node (lf 16712081637) (lf 8781641045777941495816) (lf 16712081637) (lf 16712081637)) (node (lf 3506487) (lf 8707854091473201627184) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1062957272789778500) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1144040762276560998) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 9371981927318366765128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 8191075022739054264334) (lf 7449960547) (lf 7449960547))) (node (node (lf 112161730035856) (lf 3424633) (lf 112161730035856) (lf 112161730035856)) (node (lf 1417381) (lf 6862945483724127797272) (lf 1417381) (lf 1417381)) (node (lf 6241820741) (lf 98416626106394) (lf 6241820741) (lf 6241820741)) (node (lf 2056437) (lf 120956614574106) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 1008913529384468508) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 8412553052910864777244) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810525) (lf 882802291974373424) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 990879885126320160) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122608365592719) (lf 963877534721294388) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980025501) (lf 9298275998224501112872) (lf 16980025501) (lf 16980025501)) (node (lf 6913024035) (lf 720650712538939400) (lf 6913024035) (lf 6913024035)) (node (lf 3473689) (lf 13153910852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122437) (lf 3408215) (lf 1062970465587003472) (lf 1122437)) (node (lf 6912532515) (lf 1116978479159509020) (lf 6912532515) (lf 6912532515)) (node (lf 1695949) (lf 9298185957018279116896) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 122055320911886) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11879456911) (lf 3539327) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 6420178592157042720796) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 98417028759584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 8707745992987516633114) (lf 8389566517) (lf 8389566517))) (node (node (lf 981871590655615122) (lf 1026927928028200990) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564823) (lf 8486466129995403804700) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 1112511166905303108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457101795695841518534718) (lf 96768029491236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625756967207516225564) (lf 1144021520219095098) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 8265105209906579554348) (lf 4228243487) (lf 4228243487)) (node (lf 15369789605) (lf 120955406614536) (lf 15369789605) (lf 15369789605)) (node (lf 3457315) (lf 15972810832) (lf 3457315) (lf 3457315)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 1116994971833925690) (lf 26940786647049) (lf 26940786647049)) (node (lf 1941709) (lf 16577003528) (lf 1941709) (lf 1941709)) (node (lf 69826438291503) (lf 882783600880680974) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704458259) (lf 125357412974692) (lf 5704458259) (lf 5704458259)) (node (lf 1369129474381430828) (lf 8412471988117571960860) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101239497) (lf 90164651515940) (lf 15101239497) (lf 15101239497)) (node (lf 1040503) (lf 8781641055673546145818) (lf 1040503) (lf 1040503))) (node (node (lf 1319069) (lf 131954482937896) (lf 1319069) (lf 1319069)) (node (lf 8120639513) (lf 9372080982320913285148) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 135804450734160) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 882795691616272420) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863938193) (lf 131954818703432) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862469153) (lf 1080966176827719726) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400242012120989734) (lf 882780302345797640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244337) (lf 8781532981377116962864) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187435657) (lf 3260781) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168319113) (lf 136355549151352) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076936) (lf 1112485874513608718) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 8191075029336124031002) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 7084346957107568115856) (lf 8264925057125391384604) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1794139) (lf 2023494) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 10738466848) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882882575) (lf 878304193596047406) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004372998078618) (lf 6862999535715749363752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 6493893499862860808200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 8191345250811324891172) (lf 3260681) (lf 3260681))) (node (node (lf 1017911383462019235) (lf 1135024766928781398) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1613893) (lf 8486340042399976734772) (lf 1613893) (lf 1613893)) (node (lf 16711983273) (lf 999873892657643528) (lf 16711983273) (lf 16711983273)) (node (lf 3440955) (lf 990899676335620164) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 129749620490310) (lf 1597575)) (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 6493992582353198022670) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1433647) (lf 7379535382582227583000) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 806234503990509600) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 10335813658) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 1116999920441557020) (lf 12416458905) (lf 12416458905)) (node (lf 466983) (lf 7822320292945868685340) (lf 466983) (lf 466983)) (node (lf 68725718556701) (lf 96765009854512) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 990879885126402080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 131954483036212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671697354908) (lf 7822257251347178405932) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 129755526299716) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3539287) (lf 1071978764487606352) (lf 1613957)) (node (lf 11745435815) (lf 1008893187614048286) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 1144046261780856928) (lf 1695939) (lf 1695939)) (node (lf 132507057823917) (lf 7231916388498450808846) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456905) (lf 107212853870620) (lf 11879456905) (lf 11879456905)) (node (lf 131404458745999) (lf 8264852999531353325596) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 1071944680231256096) (lf 14967038103) (lf 14967038103)) (node (lf 16980582645) (lf 990876586591436826) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 1080987066340999196) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 1112519962998456388) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678942) (lf 120957285662756) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88521357631633) (lf 1008913531800387648) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 9127854088) (lf 15906676901) (lf 15906676901)) (node (lf 3375401) (lf 130856648556636) (lf 3375401) (lf 3375401)))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920688686960707141640) (lf 1144024266179592264) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449747535) (lf 1112496869227397128) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 78073916080142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704687645) (lf 138551552508028) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783081) (lf 9371702679952213475356) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295834777) (lf 135800692539428) (lf 14295834777) (lf 14295834777)) (node (lf 2089207) (lf 7231862355198526914592) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 878297596391964716) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 9150359766565317345310) (lf 16711622837) (lf 16711622837)) (node (lf 140202699514015) (lf 129750358917200) (lf 140202699514015) (lf 140202699514015)) (node (lf 14167680482238421270592) (lf 8707745998485074772004) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 123708011454617) (lf 963886881576763476) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 8265096203806836424750) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175128805) (lf 74775381196808) (lf 16175128805) (lf 16175128805)) (node (lf 3391797) (lf 1062946276331012144) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416589993) (lf 6641530511643681980440) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 1062927584633184270) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 6493992588950267789338) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497287824) (lf 9150368772665060474908) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869851) (lf 14765416540) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 8117360113933724549152) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521357615247) (lf 963877534318641198) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550840493) (lf 9297996775047603634216) (lf 12550840493) (lf 12550840493)) (node (lf 70925010313249) (lf 8117206978352254140424) (lf 70925010313249) (lf 70925010313249)) (node (lf 3244303) (lf 8781650068370359042084) (lf 3244303) (lf 3244303))) (node (node (lf 55528088969251) (lf 131956429316192) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926681115941660810297348) (lf 9371846811632964010042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16174882985) (lf 84671925010446) (lf 16174882985) (lf 16174882985)) (node (lf 3350935) (lf 990899676335702084) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 8707854102468317904964) (lf 155655)) (node (lf 55528894308389) (lf 131956697751652) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 1117024661869101120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117019166727536808) (lf 8707556835206096961550) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 8486204919017992585240) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 738675009270349850) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8191093043734633545754) (lf 958563) (lf 958563))) (node (node (lf 18143619768329) (lf 878297595318222876) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 8486313007608072929308) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 15839158380) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 882793493264105504) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282383) (lf 1116999921649516590) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953493661) (lf 1080981569588084776) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212065) (lf 84671522357256) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195157) (lf 11811733552) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3211601) (lf 120954869743686) (lf 1089541)) (node (lf 8412526037914533249156) (lf 131951597060120) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 9298185950421209350228) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478821) (lf 8191093037137563779086) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 8486340027006813945880) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416773) (lf 16577200160) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 8191147086930162090010) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615379) (lf 878297595452440606) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515687) (lf 8265096193911231774748) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 107764152582212) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 8707854082677108604960) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793629) (lf 900827140340645946) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592315) (lf 9298059827641410191404) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918501) (lf 8191093033839028895752) (lf 64328745918501) (lf 64328745918501)) (node (lf 3440927) (lf 14898937926) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3244381) (lf 8781713149551467921500) (lf 1543626759)) (node (lf 15503581351) (lf 900814493138354220) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 1144050660901109880) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 8707655914397899292686) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 188435) (lf 107214464483380) (lf 188435) (lf 188435)) (node (lf 8781505959783715618958) (lf 6346436651858344083484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 11006828580) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 990876586591518746) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279072873855819802) (lf 878307491728326696) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 3825639449) (lf 9371972895929856196636) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 120958292295750) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841401) (lf 7231916400593078714404) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910161) (lf 1135014321366990912) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819226783) (lf 9371972904725949218860) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 8707655911099364409352) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391789) (lf 130857722298476) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205152083657170950) (lf 3424615) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766245) (lf 131955757809750) (lf 11342766245) (lf 11342766245)) (node (lf 7449862223) (lf 990890333439754248) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 990869991937769486) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 878296495538143256) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 9150359765465805717532) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711753881) (lf 16577331248) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 107762877497376) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52229017165847) (lf 1008913530458210348) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622825) (lf 9371846796239801221150) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918370892693662) (lf 1062970470351863900) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326211) (lf 1062939679261245476) (lf 3326211) (lf 3326211))) (node (node (lf 8265006124671624773776) (lf 1117009268907638868) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194036617376) (lf 9298167915131978907694) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175128745) (lf 74775381278728) (lf 16175128745) (lf 16175128745)) (node (lf 3408183) (lf 1062946276331094064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8781650085962545086532) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 131956831969382) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687899719) (lf 9298167929425630068808) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 7231844330904412749838) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470151300) (lf 3252619) (lf 94568470151300) (lf 94568470151300)) (node (lf 1450157) (lf 6862900447727854010392) (lf 1450157) (lf 1450157)) (node (lf 6241820755) (lf 1112485875318915098) (lf 6241820755) (lf 6241820755)) (node (lf 811091) (lf 107762474844186) (lf 811091) (lf 811091))) (node (node (lf 31338296188937) (lf 900827138327379996) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 1466496) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 8781532972581023940640) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014032031887) (lf 878307492533633076) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980123805) (lf 9298185926231953539112) (lf 16980123805) (lf 16980123805)) (node (lf 6913040483) (lf 8191047997842755108872) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 129754184122416) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3342673) (lf 1071986461069115462) (lf 303109)) (node (lf 3154452519) (lf 954848892573876252) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 9298167937122211463254) (lf 647179) (lf 647179)) (node (lf 1639378441399517284) (lf 9530032142) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 91277957943850287122137102) (lf 9371846792941266337816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232641470535) (lf 882793495881351200) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 882790194729222170) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897477251082) (lf 954870333990141982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 9298113862040845713436) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 990899682174271556) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023595583) (lf 999887086797176864) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 53328528777241) (lf 131954483085370) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 9150539918246993887276) (lf 4228341807) (lf 4228341807)) (node (lf 13134604253569890156580) (lf 107761266884616) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277089) (lf 14764703824) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9597689991) (lf 3277151) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 131953476108340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679557) (lf 806234502379896840) (lf 1679557) (lf 1679557)) (node (lf 9298240007367613317292) (lf 8191237152325639897102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 116561319952468) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7822176177757792567324) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868617) (lf 1112485875990003748) (lf 16711868617) (lf 16711868617)) (node (lf 16443416757) (lf 84670985928730) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286299) (lf 1008913530189774888) (lf 1286299) (lf 1286299)) (node (lf 8120705081) (lf 1135039057962696732) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862875) (lf 129754385449030) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808577) (lf 8191147092427720228900) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677893785) (lf 1008916280780783688) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 9372080991117006307372) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 8191237149027105013768) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457327) (lf 8117450194722365145136) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222821) (lf 1135030261064368224) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 806234502782550030) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017742) (lf 87971265249306) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517438318590189256710) (lf 878307490654584856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607913) (lf 6862972507520915324956) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 16577495108) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056315) (lf 122056528871456) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 1135014320024813612) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751532957909018) (lf 8264916056523206393896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329693) (lf 5682236760618164142088) (lf 70925010329693) (lf 70925010329693)) (node (lf 3178761) (lf 1062939679261327396) (lf 3178761) (lf 3178761))) (node (node (lf 10699552943005363372067) (lf 1026938375871692886) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1614019) (lf 7822257255745224917044) (lf 1614019) (lf 1614019)) (node (lf 16175112393) (lf 990866693402886152) (lf 16175112393) (lf 16175112393)) (node (lf 3522871) (lf 8781641067768174051376) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1071964472044535876) (lf 1597573)) (node (lf 99517145063587) (lf 136355549569144) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1135039060915486792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 8781370833098833657870) (lf 8255299691) (lf 8255299691))) (node (node (lf 112161730035844) (lf 3449251) (lf 112161730035844) (lf 112161730035844)) (node (lf 15906218149) (lf 6862972505321892069400) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 135800021450778) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 122056126218266) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 1026927927893983260) (lf 10268893321) (lf 10268893321)) (node (lf 12416622757) (lf 8486340029205837201436) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057749) (lf 1112496871911751728) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 1062937480237989920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16979959965) (lf 9372080988917983051816) (lf 16979959965) (lf 16979959965)) (node (lf 15504023779) (lf 8117288043145546956808) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 13153992772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 1071977664975962192) (lf 11074084997)) (node (lf 3154436103) (lf 1134992877669023772) (lf 3154436103) (lf 3154436103)) (node (lf 1679555) (lf 9298194964217533874272) (lf 1679555) (lf 1679555)) (node (lf 1639378441399468076) (lf 129751902421006) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 88520417992841) (lf 3309953) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458762415) (lf 6641539521041959993372) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 135800424103968) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 8781532969282489057306) (lf 7852564565) (lf 7852564565))) (node (node (lf 981886983952629915) (lf 131954482855966) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023615) (lf 9298122869240100470812) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 1062957271447273523) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824415) (lf 107763145932836) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225560) (lf 900827140743299136) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 122054918258696) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522851) (lf 1048656) (lf 3522851) (lf 3522851)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 1135009370343440442) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 806241099449761800) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 990869989521670158) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3557007385) (lf 126456924602470) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474381430824) (lf 8486258964412544385052) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711950549) (lf 98417297113124) (lf 16711950549) (lf 16711950549)) (node (lf 974951) (lf 8781650062872800903194) (lf 974951) (lf 974951))) (node (node (lf 14832378013) (lf 1116999921246863400) (lf 14832378013) (lf 14832378013)) (node (lf 12953526453) (lf 1080956280149180446) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 135804584968272) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889394241) (lf 882795692287361060) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454621) (lf 1117002671837872200) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806208975238511067168) (lf 9150422825756193669166) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911075) (lf 74772159971336) (lf 16040911075) (lf 16040911075)) (node (lf 3309873) (lf 96762392526896) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261177481) (lf 3309933) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416524453) (lf 5829873772398985314328) (lf 12416524453) (lf 12416524453)) (node (lf 184723389923400) (lf 882803942785318926) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372026984762097385646) (lf 8707583863400931000346) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546515) (lf 1026927927625547800) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 8412499009715336232988) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376104027) (lf 1466448) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 7231916398394055458848) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550798358) (lf 878307492130979886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542837) (lf 7084360464600666636328) (lf 12953542837) (lf 12953542837)) (node (lf 70925010329633) (lf 7231763262812585050120) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326217) (lf 8781641061171104284708) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1144031966183538774) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 9150422829054728552500) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369576617) (lf 8781713103371979554824) (lf 15369576617) (lf 15369576617)) (node (lf 3473723) (lf 999906875724578884) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 130849266335814) (lf 1335443)) (node (lf 125906229436549) (lf 1144050657881211000) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 9298122900026426048596) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943843) (lf 7231862345302922264590) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 7822257240352062128152) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 1112479278651703328) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 7231916395095520575514) (lf 2056403) (lf 2056403))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 319511) (lf 8265042150715703230492) (lf 319511) (lf 319511)) (node (lf 12839492374438441861204) (lf 990888681219186736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549869) (lf 999887084515360800) (lf 16980549869) (lf 16980549869))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671697289372) (lf 8412553061706957799468) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 59930162520133) (lf 7231862342004387381256) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277083) (lf 130855037943876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 122054381387856) (lf 13221798021)) (node (lf 11342766215) (lf 1116979578671136798) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 9298276029010826690656) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 792711604440793102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11879587985) (lf 107212988088350) (lf 11879587985) (lf 11879587985)) (node (lf 855780697969049742) (lf 8486213928416270598172) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108007568553951382) (lf 1112519960582537248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 999883785980395546) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214830107) (lf 878296496611885096) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 9298167905236374257692) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 107760730431556) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443678910) (lf 122056797306916) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123705863954589) (lf 1026927930309902400) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 9298167914032467279916) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 7231916385199915925512) (lf 16443547845) (lf 16443547845)) (node (lf 3408169) (lf 14764998748) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724715757726105608) (lf 1008922874427998292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465167) (lf 74771488727048) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 1062927584633421838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836931263069306884) (lf 139651064135806) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030849705) (lf 6420241642551826022428) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852185) (lf 990890335318802468) (lf 16711852185) (lf 16711852185)) (node (lf 2023655) (lf 738678305187987488) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 878300894926897196) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953526441) (lf 9297933719155262193694) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 135805524607056) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680482238152835136) (lf 8781532974780047196196) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 123708011454609) (lf 1008922877850550356) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953526449) (lf 9298113871936450363438) (lf 12953526449) (lf 12953526449)) (node (lf 16711999717) (lf 990866690986868744) (lf 16711999717) (lf 16711999717)) (node (lf 3424565) (lf 1071953475719970864) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 6862891440528599253016) (lf 11879653513) (lf 11879653513)) (node (lf 6107619411) (lf 1062927585371848718) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 7231862351899992031258) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 1144021517937393688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827363070096) (lf 9297942725255005323292) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 14764925020) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 8191147090228696973344) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282395) (lf 1008913530592428078) (lf 105014166282395) (lf 105014166282395)) (node (lf 12550774941) (lf 1080969474959999016) (lf 12550774941) (lf 12550774941)) (node (lf 70925010214945) (lf 8190993954647226564616) (lf 70925010214945) (lf 70925010214945)) (node (lf 3260687) (lf 999889285820432420) (lf 3260687) (lf 3260687))) (node (node (lf 55528357404707) (lf 1117015865977405536) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940565910645915652) (lf 9298113878533520130106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711753897) (lf 6493947546356924235790) (lf 16711753897) (lf 16711753897)) (node (lf 3375425) (lf 999906875724660804) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4452162c6dd0589426e36e909a96ef0d4c5bb473d8dba1cf254dc34f15350dd618683748e8b1b743a2473f8dba1cfa244c3f1091110161f784048e871b743a140d18622034282cc6df20b1176e36f85daa0a71ae4829459b87e6166a201c3ef0805102e1f7840a88130fbc204440787de101a0fac30f03e912fe37084bea0b711c48b74c318da630c243fc3ef20b5213e43f884ea31720243b851898b1644fa8b6c50922d944fe225913ea30f10d421f853285630ac419f488190a222022dfc5b30b7e1a928c2c44b07de128c20551838e56196a8c0c3e522f9020e0608429010545fe04287710ef6018404e810102ba078a8bec05122f945d605d9174a2fb014c19f517b8c1e196a8bcc46d0a0a161c2b050aba156096a8bbd0970c6145d6229815722e700d404847778ffa1dda84fc44b213d45c620f84768107046c13f808181020044041507786421a4483b87e6845709dc19f422384560054111516f80ae0aec055418d831a0cfa8b6c5070d49451e8a3846108c640f28b5c281067d1fbe19088050fdd1e6e450879aa2d300ec11345978c1618242cb85daa1f30fbc2258427007243e28b1c5110322458a8b3c3f1089145964de89c90e9a2712424c84910fe20328b1c135003202a28b0c7050e81457e5ca8b8d0e9a2e5a8aec3c90581456e49f8961059e25728acc57d0a451e663cc80e1113e1e128abc5c3044d219e44b88668fb31ff43ec4887910e1a428aac01b04491ea642c87a8a2a700742244871908a209a3c3c8711142209a034c8a10f0d019e034800100cd1e26447878890af225442b51518f32227c4034837912e20da8a7c23d05811eb63cc889f0f59444e2829112a29b013c01a80b100f91ec63fe87b0a297188430f86a4a2930fbc01c8425080d451e8a2901f08ce406a8a2c45d08b640aa8a1c021089143ee1f986a4885f10bc21590faa2830404030513f894614ca89ec04f016202aa3d7c87f0f5d21164508844a277013c05880a8a2730fbc227803d0b86101a89bc04f016e02a289ac4530166055c04851338dc21b742b451318dc21b742af479f90fe1e7a897c03900fd44b615f8678a25710dc894c311061e0092893c70b0c651f5e42887d6a24b20bc425847508561482891c0132243115404b511f8306061c19f511d8462413a88dc57b08f521de42888768acf113c04b45638ace10fc2b151198882111c2b051178cca197422450c98dba0f1486447418dba1d0288ac039084a10223bcc779113e1dba889c5870a6d17662ec82489047208c21951119012209a870c1251d491dce4478772915b4384456510f8ef644364508870a21713342b4510984063cd2883c3bf06c60f9a882c27904410dbe182812506dd440e182836ea2030ca41928196915f22bc45650ff89fe05cc09650fd866a0f9a87dc0c9025920264508808a1f3128c20250f7902e223c3be47f1915e1fc41b647df912e1f7a87ac8af0fe143ce1e382bea1e303b473950ef90020f5a876c5b10d4943ae076847d096d43a636e85510e820cd425f50e7823601ea868c30321a1439618283b1024a4392868c6af21a14396369835501d21f8a871c49d0d494346369834921a1424e1e486729ce71b4c35690630dd220ce87088328fc705dc19090930f4d1dae3b587e29063229c4184797828639ca3b4c6d30f2e1da444d86e8a1ab068c86a50e1915e224286ec6d321b943661a986d321b11f0e44187c2a1bf0c9c15f47e5861a1c1c1ba476d86421f943b690dd91221ba244ac8971129436e33382c2a1b3098437490d78f86220c44c50d5824a39ba869c3530da60c0c357820321a31ba418a819d8fba224a0ccc199066a0672867c69d0e4943361df83e6a19720e4434c88310d122163b688850d211f7645387dca1931c1c3a050c78eda1f9419047c1912e1f02431c8af10c541d619090750f211e561a8826102221f0c4418794a18b1b3418d47ff8ffe0f5a861c429023601fa860c41b18c142fe11085c8a17b1da43cb505f861a417a85cc421217142ee18686dd0e0e1a9285cc41d1f450c6e185831aa16f103c1fb8fcaa16b3f4c3878fcea1670ebc858c6f506d9417e383905ea15f10a403e50ad840a096a855c863115e1ef2854c8af10650b1637d873e85870b0c19982c4a14f428c07050a583e20922851c80d0f1721fc3c550a18a1604d25bbc34f06922dda84fc157213b00f4048509b877e1d0284cc29908aa00ec049509790e6202e447880a89731b6425c505b807a416a84ac2af06421f34849c8970fd1424601e844f0125423e14680928f9f220c3e7508d862203dc120508b90fe2122844c3eb0b5200cc1fd50878c3211223ddc80f10a21eea842c50d0d49420e152809ea1031444224507f8066095420e907d808a018a04fc085013d41ee1b083e6a0f312d4348883520ef229c4434813913e204a83ac8af0fc941ce138807ca0e3012c04f506f84f201f2836c3cb0df64182835c89f0ef1044e089833ea0d3227c3cc50678f3622843bd5065874e0db6182836ca0c711f425a50618dba15543a042418dbe090419f505f878a0dd282ec471015d416e22784068cd71b743359059848e176a82bc4bf01ea13ca82ac58f0b59414e1a190518606082c18a426b84fa09ac19f4c318dae1b646184bd7874e0ea45eb504f8b1e1742372c6d30dc92a6e1a1834d1535) (ReplayFast.packedGroup 6 0x186c25484a10d494a162bd816108be4a1423a52898f0620ba943c7e710494a16412906b20c5469606491a4a507058404e52818af611d293fc82508e549f63bb882ea4f7205c414527989fa1faa45bc189116d46d60c491b48fa341ac3e852778a22067a93ac0bd235d49ce3c18822a4e30024031526f816a46ba936c59d0e1619323f4c2870c1e1fa491547bb8f760842935c3af212949a61588193832602a2549c25515251fa643b87e8a4cf1fbc44e52658a1e11221ffc0330b520ffa931c04b08ca0272930c4fb09f200b420e841500c203ac1fc83fb082a105c249858f20f1497e2148080a2df109c8b7525da2760f1c89e525b854a0282841c46b2105496622981510121495e24a8a6b1092046292ac70f0afa149a929c3490dcd494619c82c0a49f2034408878b0eee493692680e0a48b00c4022841d248949360038060a49714cc924c48b07f14836064920ca48f1c1c1e2873ea48b47ec8e7d18b14d700c48e74a5994b229942078a6aa48711bc0c8913aa48302f491fc293012548f60b58571240948ee30f84a6a0af02d482b5239a21a489a91bc119240248d63c1884aa467010c90152318052010c8fd87710ede1e6c8359202a45f058483151a5810e0fb40258161001e4692916c03d089e128c2118404a45716a491352298b0a14c2913c60f0c6145ae136916aa44b047c08b833ea447119c3f342b181520ac405552218f1a212a90fc3f7137d48761e58678a43714142c28532a433064c0ca833e85630f1c1585217891604662b88118a42b11bc22445b3880a101c2d984a6a42704040d9521184320092907c325033548360b184ff0259063e02a8057067d06360c7818c8f5b1eb40d951a989fa05848d4812ca417431c3de8260a41319d42ee8678a40f057404e5205a40206cc3d7877ea40311a4900520382c210be217809ca40305ac04e4489897612228ffc619210147f60218060a3f7042403051f98ade147a8fbc5bb10fd47d601a80bb012147ce22a82990076025a8f8c455017e0a4c04a51ef895a122c277516f889a45ba8f6c46902e602828f5c217004944de0c4846f226d47a630e91e78c361a928f2c417053a172c33951e3a2da1a9430e8448a3c3092c03151dfa2e21de402f51d788d2475a8eec01f044943de20b90f720e1060e05c88b70572416c0c38183223e09ac1f282fca3b7163c11885d10d6e219442085aca2cf1144322871d0e2e45b48b386a4a3b311442dc85b122da14dc299871721c5475e0b9809ca3ab11c489d51d3892a03828e8c42500f545be2dd916ea39f12541fc51cd8b76472e211887ea3930a4c84851c7807e171420550ed8b7243b240dc5ad10be206a8e2c435088219228e1c8690f6d47060548055067d46fe2118406a37b186433e8648a2e311ac8b844338f3e10ca8ddc3eb008a10743b3881107f146e630c867b0c9146de8c583f8a36b11bc2b244a7893e129c352413189fa04c208cc4f70a41044e08c8112a36716f411251b1891603828d0d1a1235946be01d828d011d46060189180a35b03240a1812c81f70cfc07b80fb004946ae835809ca3531e7c3bf809ca34f032409651a58ef602728c2c03d2309468e3878636a34345448b1519f803201ea840c46d210146762128404a3371674245840aa3331c3c31951978ece208a8cad18b07f5464e21a8090a323046c04050bda17a04428c7d17d00f14606318909722c528ae1618a2aa13b113c84e51718086420a2dac1f30b6922d642888648ff716242b045c78ff622d22dbc5b70b8e1a920bac1750fdd458e24a83fea28f108c2015145a0d213f4096800d0fcd447627e80c9026143fe2138080a1d700dc1388078a1cb0f748c050638086027282bc2b9015916d62da904f8bae166a45bc0b9057211c405648a784f201fa452c2a520e12286003809c913f183c152865a912f09a413d833e911f1b8482b488d88b245c2445c1a321c9222636c90ea910f021c87f48838dae447243dc6d7209d174e36b85d28bab1b5c2ea45d18dae17421fcc3eb07f10ff61f583fc87ff0fac1ff43fb87d60fea25ac6d90969218636c90628dcf1b4c37346e98da61ba225bc6d9096d1cce36a87328e6b1b5439a47318daa1cc2098c087026104be043812e88270fb4209441787da105a096c0870259028604280a0862b0c0c18a409d810a027220ac3ed082921664029146903b11bc8b1480588b245123c7c8050f1d1fee40287fa8f8b20143e247ab900a1eaa3fec89710391ed644b87b48ecf1ff43b347a18ffa1e823c6c7fd0f191e0e3fe87828fd722843f5400f9142003a3dcc8a10f7120ee42c883a8f4721643d141ef910607ba42fc88310c11f2644187c890a3229c4434819914e20623b1c8a70ec5213645388a49083229c42f47f3914e1fca3e3c8a70f8d20fe42888b681df223c0774765911e1d9240bc88f102d1f9e44f87e68ec3227c3b04821913e21ea40fc89f10991a464468690903b2224348481b91161a42281c8410a05206641f85028867207c21947ed903a10ca3f5c81b08651fa641084328fcf206421943218fda0c823dbc7eb06411ed63f483208f671f9c19041ef8f6a07ba3c7c7b703dd1d8e3d981ee81df1e3c077400f8ec6003a3b3c767001d1d963b2800e8ec31d84007518d8292024421c8134a0e311940429070a2df00e4203511587de)) (q (ReplayFast.packedGroup 6 0x10fc05445c78b8e15328bfc04322fd4f6613582fea577116c95d48a388b64f62389c88511461c4a87dc3f121f5483609f920ca7db0a64326524d816a4b7a892c42b08e91e362bd8421005a12540848145224a1ddc3c6924ca7d7108c89c53e9808a47ea9b5d36b11194f9e01593e584aa4e1a9f1c845221a14842188630a7c3017c00482108807167420153df8a1605348c453dd8b7646129a3c52108b6422c9a353db821229e28e3c44d238d4a76229929c8f771eec1fd53d98aea11d2976c41d25d94f1601e84a326a9152e0b584690ae213dc2a5525388be4a02911c4690139481627b92228e6305ac902467781d6494c41984b88b8f0ecc37c836d0b8e1cc2338c677088219c20ced3c5033a4c429ebc0bf213119a6334866d08914f5637a87128e231ac438853d38a824d5a9e8c6ab279f0d4c37347118c5a1bd438853cd8df20db29e5c51b1d294f2602e8260a78f08bc12d53c58d5e0c529e1c27104494f061e487428e671bc439943c187820dd29dfc6e7277b1c4c9ddc84d1125196e235865aa77320b423c47958df21cca10ec3590d9a087418d404980ba1e52023c04700921ed29dbd0750221479623291e4a76b1ed43e682aca7671c8c32553b187f61fb640587eca75f234c012485382fa05248c68091003210d4054454b90a6152a9d6c365067d4eae9b18824a75300d405d9380a74f0b4c1a582d4a74b056c9ca53a382a2025a9d0c07b0bfa01e29cfc7210d49032e06580e9025909de18b827704414e768b882a50fa14cce23493328fa31f44169514ba2261c6c390858722954e5601d9394a2971414299849d0d4a452c1f992bca73715ec23c539980760a540495397888a19e29cac295012d4e1e022841f270d4e4e19c8282a70f4e1c446535982124d6232dc65b013d46460609190a72311140125287a50e11ca9c7c04702ca02728d5d1ab00c14e361df846f0e854b7e15c92dea2ab00448aa465b8f02220432d485390a61e0c04e538b820215ac0f4538988be010c23b9387a4fa018a9c2c155051e023a9c1c45302a245ca0bdc0cd02f604d29c0c155011d4dfe2b6937d88b611e295ac45d14d6444495a537b860a0ec43f7537984624dde2c785d282d305a4831537588ba11e28a1c51306e6450a9b1c46526c5206e307861710354dce4598732a6e316f422a829923714796025906b1026479404f4319844a088c0f983190d494dbe22a829b01294db627e81410259467601a844f23394dae3c38630a6d300b421083f8a6cf013c0589365a27a4bce92e92f2916b163c30988b510f54d8e409906b00964bb404e84ad25fd18e622884470c7214e29b0c045082d4d7e1fc935d9092147a9adc5bd0c8d4d6612a8066a6af03b44305355889e101294ec15125394d4e039836502414b1e021845f00c21dcc9635351913a1ba29a7c04308be4a5694a8060a69b011420e8060a69709cc111534984b6435c3745347905611d29a2c82708f14d0e11893418b1e41da99fc773105211ea99ec6e91082224a8a1d14302714cee21084748897117423b440b8896102a99cc58b25ad4cde23292eca66b117c23a533382e6418a998c45302ae0252997c55507961d0a996c45302b6025a995c6d306aa03a43da5329808646ac0315327805a4654992c421005a0182991c45f013d4c86021804518f1499e93386e6a63f1e7c415531d8d9e0c6a98dc8af10a94c6622f80a0a62f444423b531580620fe2989c477006248ca988c6af24a54c3e87a88a2a61b116423b530b8dbe1b74337530980564c1e0218062a3db47b4982d067110d4c0e009801101fd4c06307845d0fcd4bfe0ae8560a5fb00d405d807aa5f74b9420d92f9904e4bde4048a6aa5eb13dc22d87ea8a77012c20b45358a6a10e429d5231827e48c2979c07b00fa08f49124527a116149a920c03524814bc60ad828f01294bbe0098090a5db012c20a51ad89fa46b2975c8490a49212e3d0884aa5d30fe4973c8490a414b9620d9280a5c7011420a52e1805a0fac27e8087104e209441488090fd641ac3b983f90c22184c04e806100c6124c246885102de05c41a8822f0f6548ce88883f88f0b042409f80c901c21e1483590692465464e01a919322794b7e23880aaa483115492052dd8462097a327c6ab0dc9191e323843b0c9d4b6e02e90d88dff144409b4243804a44a4121833e8dfb1bf437f8448830f0af40c380aca5b3106c23a52d788a6055c29952d58df61c92969c6af0dd14b4637c9102a59f1acc28e8712a59b0f2433382c4a597197c3a152c9885a4b1e4148476a58b117c23b9289013d4b0e30c864aa5831bec3a05273810a05cc27f927301394afe05f8094a57b14142368448a57715b423952b9a4f6223295bc28d012d4ad62bc8472a5671834385864aa56314cc29d84f50e164abe3f3886f0c65423e01d908ea55b219c41b85d10d1e12d288cd1190abe0f2c39f52ab90524aa63b991faa51b4a3411252a7901620a444652a5916a220a930c04509ee4982951c7c30fc14a6612d92990b594a8605c818903d1060e33f8182a53f053494ec50b0a654a6e12d9055253321043df5297888e14ca8fdc02923f54a5693e8474a527055c8f852918a1604e208ac11d022a0cfa8d5d1ab0edd4a3e845851ea51b07b400751e78c9e192437e91e6a51716ec8dc44a988de062405444a18c3a) (ReplayFast.packedGroup 6 0x3e94a4dc045293551c6022949ea86f0424033824b0a0a16142998531027a1c2ca1b94ab0626008c11192bd050a51c2311c5310a6604f431194ab821250dc03383130496089a311c02303e6112437e8622a947528c6c9548d810e5232a51d4a31b724b246cd54a98c1e18caa53c809294b29ac6da54a3a94611dc88d8459274a3762a51c827101229ac9d28db4a94303543b0549f88b200b4413882510522024409877326d20fec9b092e300c61adc118847d116952764348898a877021ca1d50dd90c64372a4dd2ab11195266245880926d1525e35b9495a0aa21ec431885c84eb09d467c82750f12339c6858ca7292a525c2168459290a3362a4bc477104e20248448cc8a92b525422c8cf4a92b4e949ff8d00a9273ed430794851e7552461c88226914f00dc21488a6a91f11c4259548d89fa4c02928c60f29090cd619a9250a91710a413c914ca91350e47464ec18b523b02a43c0cd0049521601985a9050e45daa41d0d704bd5206185830f044d51fe3078f90a8e31834319546388de12ca817c429229909d63c480b1085209d4238868314b512ce2149462879f117422c902e84eb00d4058804f28c62334894416d8b9651c2081c6f320ed03be1e7816d036a03640db40c784ea099419f404d818e013408184b301dd51f641d8860a8f7183ca1c54718d061812979c42925e54b2684480330b520a1c40592c922ed3b0630791768f131e2467c841b19e91e26760878918c651c28e9c141005a042406491d2a63f368c9158de48f133b0467b8788a34f04fc8d34ec19d824c7aa3bc4fd28ed3b06a3d8ec098c7318c20e8d42a8f71064210841b18c21a8c34b83f5009e353c0588035229a44a413c8cd70b9251e62d488d4a8e351c43c49192a55f183c957422b8a22053c14a86ff026a0dc4066822b23b94f863b993e0a8ef050429053a38032114c0a890a1014602428c9cfa31edf10746d9479d88a64e8a3c4d4710832013c0588035229a464ca31807b04f2115c2378471020204f40a794771e4240ec7b78ecb00660324906879d0f12038424a815b206951de1f5947728f23bec7f28fe91e2e3a8aa3ccfb11d263ed404384ff0fd151de7b88f6d1d063c5c76f5475857a065482e47e987d61fa2a39c3d50aee06d2a38c42108363b046d8546f810e13f49cd93f3a6022092133c58508a614140ad85328457099c1155145a7364514412531f883610846d84ec188323b047edc46f28c53b0620d84211d8236c278cc45327f53b06058841928c611c422b9193229a09e420d83eb029e3b047ee8fdf1df23f6c7508f178c1e51b2760c41b1e323c5c8148ec10aea4c7c9064f1988363c6420d93f30c1e0fac915886f1f4e50e474853f388363ce278ccf1920563b0c9f9937c8c6b21dc31a546d810e13fc219920ca8d71fcc3d94119828a125408c54698a1604daa1cc0872871519e2e086a4a8cb16a41438630a8c7013c058803526c951861ea82d8a8bf2084437545da8b614cc390916ca8b714dc29a84a522d951667758db305f74fa47d140ad856a02b41de82faa423087c90851dd80264772a2bceeb1f62495c7d7545586160c3c11451e1808247848aa419380aa064aa29c19120ba006409d545180ae0ac2a27c2b5015918e622886470c721932973c49525ce29aaa26c4fd09ee363a8a8ca6b22a246b2a25c56d0af237d2a24c45908b6376aa23c2910e46191aa22c45d08b23c62a21cf330ae63cb2797c56d0af23cbaa20c2912765478e22891e2a82710d4a09543f88c64b8aa1ed40f114550ee22d943989fe1f9aa1bc10923f6001c06f535b8d024d6a18bc26f062d50d622e8459204950ce27e84f71d9104be27f8163025d50c62bd857f1f7d50ae2bd942aa85f0c2c18683a0a85b0c441868138a85715d42bf9044a853106c23b530d88364c329bec57526f9509e1fc9111a22211eaa12c4392847111c326542188de0624056541f802e008c1104317862e088a8e0c4350882193288fd11f2381507624e8538a8371b8407e833ea8331084a08518388ce460a528c3df05fd2936526865514a1505e1fd911125751eee01987baa4e711a493951a588ca46922d9c4230b65480e09f9202a37700b48dd51a9828246a28d0c0312341451604391448cef1abc33b52e588b24b92993c421264d4bb623292ec833b0d240ce54158d561ba23c2c0290f091e3e183878e83df0c1c0f74763860e1d8a8b1c03122c54fd622a93f490a702cc4295385817e4e1229dc4650a751e561d98794a5e3114c97852d386924b4a968c3b325a1061e238818689131434244505788e2415a88ec143223945de8bb83faa74b114c9d25355807a4d528a3c44f228d4c761ad931c8b6b187c2da54138882192a98fd31f08f15046a078476a76711449d9540fa2220feaa06c3d505a9502e13c808082630c241828130a127424c33753c3806e4f0aa04c57908f1501e22f83eb010a0c241838043084200b423b8767105d5016227908e8acf00f42b35403889e4522a00c04526494ffe97c9280a7fb116420f9360a4570a1c91552298a0a48a29fdc50b02a614e29fcd11108e5495e0a2925682ff052c1b8817f02654fde0c08511029604d29fac29b012541ce01b9072a5e7489403f50e7809e02dc8735193809e00d40489193086a4bca9f9d31f2419225644a87f4a7e3106c84453ef826a))) (q (q (ReplayFast.packedGroup 6 0x5b2684c4c3259216441f58d090a7a116c23b8825205600ec7b3947aa057116c23b8827101220941f58853226a29ac7de860f28723a52684c4c3259202cc6848011007612a479f4d09898616441f58853226a34248a0902b08962094a468e96a05752b481551418986529c97c844a9a133ee405981890b1212a4a1094350082015c23b82c110520eec3b981e902024c92261c4c31f1d34162b68a9194d62124a2c44c395223d9c059803b002212a46828d0909853d9e0088013016605f40a493ee9a1302cc548803b002212a4682845b08ee209c4049369091620a43b993310b16055c29a838d03d604047b34d05805a3dec12a938720512a4642991351522130e7dd84f71d3234146848fa9010e130a548c591005a3f0405981890b1212a4a1083cf0082015c1608477077620a40f4877322811646059847123b6164400880a902ba05f47468ce719ca061c8a88f8a830f02cc82d818708e22a422c8d1db0b2244d44298f8b0ada4aec4138e8d108a51622c8d489008219442c88f86a913214c059847101520574a3891511d1951c689a8f8aa3b7476c23880b32912004401d84a9015202ac0be829d295e51c40bc94b2a95f4b2405993310b16055c14294b308b611dc41688290fae1dcc16a83cd03d60404a5754b3a5921944a568f64a913476ca4481790ca2529c7d394ad808a1642a53d2c9016614f425480410b224be423d857902aa023c14a8f68a91344d4429948928e319447dc8fa508b611dc412881307d64ff436b8cfb1d2a51c4a1d5489a26a02cc328853d095201047d28591805a11644468827104a20a440488130ee64da42c883faa3b7476c7c7545989fa12540a18520a3b719447d4802d270e223412a91daa8ab044c8b580789503041c5408dad10b6041a9c0d2bb29122092540ca8110b636c2556c29527012a06540885b155a515401d8dbb24a2366aa2ac45907d6214c89a94551b6e36d495d88251b7652346c35455816606242c484a92842010402b82c10792158c2568415294e2052556caad10b651540bc8db4a8ab02cc82d81871b6e3154629811528a9515e37086dd0ac5515605985890312446e0aa81e2955b2a0442d92c9226a00ec059905b030e11c46278c511523447c08a80b30b16055c1f081ea950336e442dc0350852439a40dd16b022602023d5c7ed21111e262bc847a8c2b01142c8c02d270e4b8c20b940101d652ca261c45b005a0fac23b9387104e209412a88090fd6204c8ed936907f6164497186b7095e206a17dc615103509d63c3863684571b6c27841798ada116ca5a41078f1209d40838f891b6605e47d987bb1e764e94a2b417984563baa065ca6b101a422c3c5880720d212540a180c909fa454488e80e10a42149406583b10e1e05e42c187ab10b508ae6d98fb30f7611bc88d822b1d06064428881091fbe3dac2c28151253a158426184c715222ab40d38a80845736cc88d822b10221ddca2c422b85f600b41fd859d1fbe00ec14a94551aaa3b1c0c8822a85f70bec2c2802d07f2122c94e8e92a23736cc88d924ea6b3183c23187e6a4e3183c23187eaa49f3d4c7d7511ba74a446a3ddc02d211216a4143825510221eec3bb9270a237042488d88110eee47ec033804504aa3d8288dc02d07f242ae2458266a14720ec9ab42fb90221ddc17d50798926123483c4fdf805a04245358495028a493a7a9ca6b2146474a311c3bf0e85041e13a87892236041c311845d08b23f7a311d11b26b2188c7a984769e074c5c8444623a2364d640838dad0c4642ac77f8f030c1e52b477e94b78ada52d697c8472a95b00ec23b83eb104e2094886880928724da473894a38916449a855d11b1b5a11dc41493a521554a9e7f594391d49449e22981510a16025c89385388c47188c9538efd286f4be423b52a79b5a11dc41490ab8ee652d2311cee508ee16146d6850508a611bc01d802d104e20a403488090ee64da41fd848b0b3a188a083d4a32236041c9538ee4821f220c118810f21554a9ea5688a31f19041ea519359223650dc0834fe1853a19c2083c1071df23b6c95390889ea7209c40490891e69041e328853d1ea615fc23d8827020e20248448f489ea73d4c7f094b18b5201140849326a86f528c9ac911b1dca50dca5884590f1a3f62a58c53d0ca252c499d81071f0d52d63c6810928023f62a58c57b1f1550de01d84531f2600b42bf847b284e209c414848b221a01a4404877307f61674a1b54ad821220a43b994011f0d528e88d8dac8a4f29ac24a81450a4e2032a4fc4bb0d494d6688d8f8ea3b7011422c802d104e2094414880910261dcc9b483fb26c2476c031511ba93e4d6488d92c91db1527e88d94a3293e223423d93a51e2a15e478d549f904e20249d28a6b1dd94d66778911ba946527ca569359259252c4446911b1ec552c6a51949f295a52c49ac4107805a209c40483fb26d220a43b98825102611649c3940125c64d8408394b390c2432c4415359a6b23eec9728fa8a6b320a43b993591e8152b6a4f94a3295a4b24a59888d08f615fc7b4547b9e7e3d0c73d845b28f5449e1429126a967528ca56949f296320a43b992c9021252bea008f38a95b527ca5194af02123d9c3b8880926d2122ca5654af90521dcc0848f66a95b228ca4d826720513d9ea00806704aa3d9aa55c5751f85527ea5193a50f1a) (ReplayFast.packedGroup 6 0x40bc632923e831b357c40e4065816a423c2299405213240bc0c6859d00ca3c1c6ca8f1d1e421074535880f10ee533c7914065816a50140328f97205e3dba032c18d0b3a02d48478453280a426481780651bc6372c6ef803107f6203c43b94cf1bcd019613980b5211e114c937813d280a0a3484c803b005204240329035200253447a9925706263b2c81d822100364fba032c0b5280a3e5c0848029008a06342ce80b5211e114c937813d03ee118c16483fb101e201c406881110ee204c3c5877726c201942e7814f0dda0d1412d87bf0fba0c5435a92488ddb4a9c06f849501923b1a0c6ceeb205e02d4a02827300760a348ee915503e6194484784350156416411281f104460c4c05493f321324d2420c86070db61bb490c818d1ede118c1f690011ffe3c5c7575349816a423c2299405213240bca6f8de31b96377c6f3870f2691534681a94d12001537e05a94051f2e042401480b5211e114c937813d254e12547d752a7a54e0fe2a6ec565098215a288cc4410b0a12ec88c526988de49a2a6dc82b27355366022841b104e2094414880910261dcc1fd93fd00c616742e5824b0c054e7e228939ea9af40bc6c954d5883e493e022924ea99b34b491f524fa3f649f4225523f81ca20747cb4a5188aa48fa40eceeb29a6533420e80b5103a11541498095012600440a78a51083a493a528cec7192a495c76482b188de064c34080ad056209ac528481da06a3d4c92b8ecb2076053c40e54d3816a4bc2a68c495254e29aa072cf9701ca3baaa67c70f2491039679d80b50066533420e804502124224406881125e21e2c3bb80651d82080c7d78145092a0392a66d02f1b6510ce21991aca99721bc91354c987de00e489454c78afe11e2a62c039084a489403d54c392be081c4b44a51852229423c3c787244d530613f90aea97f3bb40a7948d1cdd064e2378192a97b13dc974502f84fe40ba80fd01f21113b060198ec0a97700dc9f954b984fe497a90dc45124354e7e391906e8e371c6c9cf54b78afa40caa5ac20721a152ce02191fa84df49dc09c426384de098c19f48a182c222849b6538b94d62034845878b092a4544064945902ba4e2c07054af87f60fe42ce848b0c714b6622c92d8a95b090c122833ea94f15fc6fc51939012464a8d0d1a110f55286a258de90ae637baa49c5731c3111a623491aaa91305849b654858b3a50f2a3fc57f2091444688883faa8fb1c8c228864ca8f71a048e253818e4618e27f0c5cb1fc1428e29d933724c641c411c887b21964f4a435c87b214621aa159c2b3270151c61ec917ca8a71b7c36d8608a86b119c7a253f386160c3c11053ef88de06440545381856e0cfa9a4c57d0a4d1c4e13582f889031204389533187be0bf2261c30b09854a866de84211f6d0c5e6f0841d20350ad61458316817302e4a1082b50b120624a2b84a900ae11bc950531f86a64d22950c115223e0f94950530387f6425c92450ef8fba43ba958c4690fcd4a9e406878b01c936ae0418daa8b23122c3858590a4a315e454852498c1e18ba8d5c043235548ce36e8670a3b74fcc22545918b1616428d0d47d10d5464e06c83f8a2ef10c428f5159a46611da871c4a521c5450638791588caf1b5436b8656a0df142c0a98536a05712546f6501f88ba4c5a7b3c51128a534262148456829b0534a344aad846a07ba540d4a100c107ce1f981f30049214e2bb83d5036d212e25e93028b23056429a44c386ae0cfa233c57f08f5115e01b906e82db13f48d0410780762ab2065c16d0196041c20c85912325061e7b3885282fb119ca1c40cb82da041c059884b02fa032c0c3801100763d9c0548e831d4611c484485a9050e3b344078877244d061e065810710a605b474940cb820e02cc0be884b02da06841f58099030e00440138035007612a40548457086a11c42618a811a12032c8a88a9114d61504407880710ee204ca1c931f0c1e4b8c80f4a8181664cc42c58157050a40aa0c3c087020e212c0b69135030e2a0468484fd29260fac7a58fe91fae42249ac88069a133dac81b92511fc52a0608380b31559061e083817d23aa44d4425816d01323ebc0d08db3005a3edc065856f152105f6083816d030e05f4749418782ba4544540803b004e021c0838189109602cc0b68187098645048198f6b206e13fc68451418b164502261c3eb09854506998828502ae114c815cfb5010e0fac30794851eda119ca1c92b11fe7201c924418782da3ebc083816d19f233dc0c344c39fca3d2c7f484670985342623387e895030574083816d22a244d47d7484b82da3eca32cc46f031202ba0b6c1070cb205b23d5d459109646b232cc4210836106432c80351b6119668738db08b2300d4873416d820e05b454044c3810e13fc30787aa82db00b40598591098634240b6801100763d9c254865908b652dca3f802d0cb2116c1f58ff3254e21f47a64ff388b600b41f5933108a6162c0ab828522ee16a473e808728724ac4403848b26d121f640390888cb30fac7a78ff31d4e42242d4860f100e45dca46828526623faa0b6cd09098616440b6845b10a60faca3f938128e105b668484c30b2251c47c8845d25f211cc2b58f8d28fe00b4059846f031212a4a10804100ae0a7416083c90776158c2b281e9087204042688093050a45dc2ce92f70ee221f403286590496)) (q (ReplayFast.packedGroup 6 0x349e22c92f7104e50a268cd02f0195328e186830b051e328a66fc30d062205240994cd7889e05248b94cb39a4e3462226c03d1a0e11342dd91be99470f8c1cc4c9d830204ea645c44d251531be68682a518e101c6038806d004929e64049314885710ac9cd46098cd61822351c02d29b1170e2bd803127fe125421592e88147170c01a80a30d4633ac6518cf314f231c4626c0b127e92a36835882528511a8e0518ceb0d460b240658c71151a328a560c41b25912a366798a7988be0c34188804b285220948359201013a4aa46974a7588b24bea511c035061e0c2c14a91048b87170c05186a318a633ac6628ca308421eec68391b11fbe33f2423c4212591170e01d830b061e0a5411082290b7a17d42f881f70146170c1858a7521a2293a2e1c6a30592030c0658cea81470c3c185803d01460a542e182288147028c560804f0082211c8fb90f918dd211e560804f0082053c0ad8c6e81471a8c66280a3189a095401593871965028e35182c9108e3314191832f0506314c3518331064604845608255065e0cc402c830d062204245118a950116028c53c8133151a04946454c4f883e526a549c255028a4f6a423cc4f0d460b2419783230662211c64e82830242328c6298109152532762b3814f007a4cb45608041009e31be6518cfd191633cc63880c908b246a2627c03d050a4cb467e82850ace053c5608041189e013c6458c7108be03248d48ca2989f1a8c142884718a600a412a938719e5211e2b3814f027a00f49968ac1193a337c642857b09fa211c3768520908f0104421884720d641a43b9920318de013c6278cd71a67107c8fd4d2f813a05846454d2798c2095466b478d807a0a6469947758b3a4522351cce50eea328c3c686a295830fbc01e91288d4731c43518697158234bc6b380bd006a495c8e48041009653248948d4f19ae1724a3c8d26a393117c835809d02ba48048e48c8aa4af0a3492b51c9861a0c448e44d679a5e117c6b393250096010c6305325a0d60c34188809d24024aa60ae91c9827614446814d679582322a697cd2f19fa351e41292a89a5f2b048e48c8a95832b040b0845f1ace0324697936d0f3e536a697c1611a5e41ac9318d469a5f1dbc403932518ce02f46a3828f2122495c69793f119bd4c96021810924621e14992841909164d5469752a988be4e6a93fc45f02c2418c93bd06b104a4e6a6b3cd6708be03248d4804b1a9d2b0619683310246065c0b08ac085630a3401d82b095830c3418592f102b60a3c1cc82f3027e2b0290cc82526e947de1968331061a0c440999277285934ce187830b0b8a08a23c6cce519461dd49208d3323ee314c6389231191647243c68cfca3ef34cc9208a249a6734cc20c91f719d534ce92092a918ee316c22f80431a6649fc8314d33861a0c440ae816102d6324490c8d32a56b0cbc19892a6a5530cbc1989241254f00f41f78059225149fe954877ca2af0c3c1859156a4af09c4a5d47758eea328a860ca2518b6107c6934a25884243023bacce5016a173c81783310646048405a925725be010482b815d18a633ac084830b144a108499287710eea20243d7931501ba06cc2bf8d0ea4af33cc0328d0ca493163427551c982a2472291fc04f29914866288813aa3cf032c8f1c29b2241472e06491a8a393142ca1651b182b61c8c14d942ea28b0a4413985bd26b60e54111503988a2479c38e8646a00316e48f14f5382824512002c00500164c023ccc79923593cc636686a49d8340fc2b89038818b03148d84df9a95221dc416888c98cb523441245038fde140a40ec60f26d50ac613993f280cb40bc6328d9318ca37e405a8ec121223b9c0328c651bf2207476c8ec10056107c05a8ef108aa024c04a801125e204f46518ca71dda0ac424a8eef0ada52f2760c2931de137e6632902f1b260194632881d083e3b646fc80b5051e42447734df9816a118c1f68ec121120a14403880b10524bc423994bf1dda15b4047948d1dde00449f78e6e98cb019405a94d318ca3cc4800902f016a3d4c8178df8a003107c022846323f61dcc41492811f7647247cc4f319e62019420d8c65016a40bc800857b24ae2a446dc8db71b0e115414993ef0022024a800d4d31e6240bc6da4f6f8c3a0dd2798c06529a6011420d8fdf23f61dcc41484671f7d3196a698065205e3cc4632841f016a0a3c7a9d0911b5d319603294d318c937be2ce91ca98cb40bc79880b5293637bca4d80b508c60fb4817828f029e42446e68c650af649fa798c41b08c6526c9ff8db49e2f106c20f8dae9e1b48b46d74e79a45a37426fcc2931b7137be84e8dae9563122c94e481d903a40bc6c9881d016a423c22994052132019420f8ab11e4e3c3495a8f309563019440e80b5280a2ac4773841f24de0fb453592b5100e52340a78e789563207405a908f08a63bb240ec0b5280a019481794d5103a106c6d7481d816a019484c908f08a65354a02902f103a37446f592b51bf1207605a8065211e114ca6a940508c60fb4817881d156211cc413882510125294632cdcd291a362a558c57f0af637ba40ec14f24dd0396233904880cb3bac03280b501ca53342e7c28f21210636245935481cb01941fa85cf01ca06322e7c06507ea173c08494d3205e1a0491f833d06561a4c34d8d55024212ac24a8ab08ddb122c21193548b9f) (ReplayFast.packedGroup 6 0x1cce222821486df0ec41b743b78a860edc399458190ae1602459cab515de0ec44594af3922e0092578c43d272d2b9e593875316592b8e35586b7165922ce5788ab515de2c0457f8af715ea1adc2a187490e6622b44598afd106e4f4c2698af2915b1d344564ae196022bf43a68af4958f2ba45718aeb15c22b9c56386b30e8e52f444893ce8f2b22bc3ca4bcda1ae2ee61a9822f04bd2d765ae854317992e661a98bb696df2e645b78bbd177208bc1a9948327a12d1e165907296632cc459283f7168d2b7e56f8b21165a2d0c5a98afd15ce0fdc31682cb1fa52b7e37283531132224c3e1884d04be08bc57b8aef15fe1c4456f48ad8dca22b43ca4c2188aa19125c1cb830a32146c6134b839842147461a4a69a6da030a531d0332592410252fc13d14be298a532cb830a3a2e32521c4350872159251dca6514d2290c29f8a3a94d315042a18a68a8370ef40cd53ad86b60482122c3bb048a130a9d1c1c316814e4e0f88224a61f10dc2218532a34b076403a8120a22b0d6c2148120a0e708bc98f4c458dbe181a619c031234929c6839828d22a929965388a650a9228f258ecb1d1646145c58f4b41877a09ba59cc6dd077e130a599c74d0ea63112123c3bb0dbe091c261426f84de065a562d11502412af66218c410e9230ca137c26f0265297e28e851b14bd29be5378abd166615245a04abd8a86150459c4a6f957a2aec29f8ac4945f298c5188517145d298e51b8a630a3229ba97fcae515d2145c5714215847e08521b2d30f274501ce1b2935300e64e4a3e5c7f30f95063620c818ca1ff046c87f525f8236497a97cd48d29954a5e2149296a5d3199c1605297a2d602028c8c145246d43de28281572311439620d94be95632ac41fc5093810a41ac3f3809d09ea4bfa843c299044911a60b584689a8f107497c92d89097424c96045998096119487b427b88be058404e906b1a8d09a601a80b1012508ee0b5925a81e711c4027905b00f601f468380f3275908ae22f8807101641ac409882924c64cdc2a08474842b08ec01241e988e2421a0c2c14325d1030608d919104f609a4060818b030a506c11588968183464408d80c128ae07a487283dd00f6212c44b420f88764a5a07bd0c9079606640cf916101ee04e202fc02b00bd000e10a8003041d07d62cc81f4a9b31a5434e85c8a9ab03c4a68c555033553361998325050553260b99328a603117c4509252a5c3010c22f847725c24b12944d26325124b6290cd301243152fe0259490a97b43d49d154bb807a52965e0844f08da41729a8c78726e94a560229294a4cb111c8f250ad894a48a2040c08100fa014c912505d87de49942d94bc188764d4215ec2bd20b9120e242848302712ede11782cb21592ed61d890b096b72d645da8b5b0a922f025accbb716b214fc5b04bb78a82150c5db549191464a249005479a4024a249be53cd889e455e0589172a0fb00ac12a907c8f5b058c3d6416783420192026c16700993cbe2bd8f2e913f11ac44f45878b0e51e266bc0bb19ad328e0aa8ca2807f00fc8ab53a387664f32556c5951559356e00893a2996b028c65a48b5889a356a2d2c5a511690c66a4083188927124ca4a548782124a2a8f6c0c9028647b293bc45924ee2292a3cc50525ad428e8358813214543de33a866f053a172c87b47ada41a15d409f81090f594d661f69358a85f0404453542d8176046ca05c42928154ffe12580410fa14fce2139138a7df346405890989143209c4508824a7b7058455e53b98056095403150018b6240023f1c3b506a208bc08287e2a7171e9c0bb536d816a032a984c25526114dae2bd935b8052042494a53518c4216ca389d2df00aa0ae433f80ad0e254d2643b93b8a52b116420f9294a6770a643245261a44e443c452448d87da00b420e83f907f641fc930848d09260bec411525b88d6496a992c41d021246dc8fe51d180724742974c0312715467e009919ea5733a7c7e881731c794adea488224a553199c1e4873ea19f1b1486785c8a4e7183c93942df85be453a3e8c7d1013d4a9622a9202a517051491e506782e646b48339262a4af02cc84f525181624e0a911c56d09ee1484845882b26fd480e0a491f4950300a454051f785364cb2450c79b20d622828e4c03527e946fe0a79394a2fb0584931515381d24dec9a85105862a4a8c12f4d2f8dae163c95240f381e203cc0544d0da1064a2423d4d0781560f1c05445538aa6153c22440c7806e08941ac80c722fa521a243c0bf25e103e624380f901a132ce01d92b6993b010c9114c79814634aa633d2b927f9312e3cd812c8e8b05548f9444d889a1d146754a4d88e2454c82e47459a0e29343a243118842503c99d430d8a220c341888c9c949b028c402c15523e11d166978c4b144a319c1978c4b065a0b046978a250062028c350830b016650843a2880508ee209c41288291012204c3b983f918a633cc8df93fd2802036c5264c6d82aa4dba633cc531a1a112c412906b18e245c46724c618842112c9449170989700c46978a251a0e1944051830d061644140aa829b23624dbc1cc80b3038e337c63091bf18ce31b49288c4a98c33184659938918f146fe22c9429104e20241fc83fb0d6e2094409938727fa08c4a4a825519c944169b88d069acf1264a4a4d4f8c32114495e4d2f814645d4679841b19fa)))) (q (q (q (ReplayFast.packedGroup 6 0x39bc77490671ddd126e24d8145028639da24dc21714de2b84825431996b63f04777831916de15ec81f43198e1e15f45df4247848e0c645ad8f9a86330c641b2cf99028a1e5a18cc21714de2b8480842479f9e3e4c95c8ef7216a05145614215887210d41de83bf0ad1070e22f8421235504ce1c2838706b604cc10a8133070e0e240ee8a2f07c6091c099806d0386041c18c41c3838604cc42b806d070a0e1c1bb909d0935091e099806d146a091c0ee83648937023c04a8013087204e45144365870e0e245178fba848f04cc1c2838706b6085609081f1806a023a099c387070a28d4036813303e20e2442b821504863eea10ac4e506c907c6099835b03b20484037935310ae01b451a8385070e0ddc1c4824709ca085426981f1077a0efc1dd849b0ac622cc53782171fe1091e099835b03b2048402d8ac526a6215c0368a35017a0d941c383770712181c12390cd1f3a126c4188b3115c616bc58e8b1f16422c3479390350aea22b224dcfbb04ca28c416581451e010d961ad81d902424d4c0368a35070a0e1c1ad86070cc2182a18ccf8b050e3cf2120ca3f148507c636d86c303e2130a099c35b03b20484562935310ae01b451a8385070e0ddc1c482410d86139410a84d306360f9c8ee83bd077e04cc2b1831904862d6c51d8ed1027e3c9218cc35b07ce0efc1de856307760d94316831909362e245f182cb1f150d961ad83e7077e0ef42b18365168a30d43728c2686cb0d6c1f383bf077a158c1dd83650bc61c444598b2f16462cdc5a68217216d1c462b1871117fe307c5b48c23185a14fc0d381251ce91c463728b8d181e2f9c6178c37059642da372c51909373efc77685771f710d9660b8c29169e30ec5b683f7034e3b9a120c35b03b20484037805b158a4d4c42b806d146a0e141c383770712181c305824705e643343308241146e0d945c182650c5a081424d86ab168e295224dcc3f0a3230aa1b2c49b14721b9455e8c251802310c359836527a91b96354871117122de459986e527764f52388c6a906a61ba4449884d0e222f8c5e98b3327a928e66138c41171e2fa43568710893718b424d8c1b172a2fac61582cb07ee3f3a24dc6ab0936457c5be8b970dca52f4448449b8d5608141a98b470dd22f7c5ec83f7093528de4188ae30c5a2cfc5a98b5515b61d341028ade90632b545a18b4515ee1aa4388c22f05964362120c385070e0ddc1c483e7077a090c866809714862b1c3888241174a2ebc5de8b5d07ee4012120c6ab04821b94374835322be1d1c5b9466185e60764866806f15ea1a0c1de8661147e10e404b424191262134355824117622e745d9874727a9090644890f50d5609045d38ba1179e0fdc968813f1e110906449884d112243d441887470e1a0f9c5d183bd06de0902418d3d5259e1bc45d14711978a2eb45cf8bc316e22f1c359851d0dea0d4c3a393be8b5f0fdc2d7464f91261ba22d7cb2f161e2cb457387112776193a24dc8991126217c41885af0d1e126a514ca47149629145148a4914720fdc0928eb0912f076409042158d861b6c1c2835b06160f6444b84c3042a28da51dc24315ca2ba457587492089085e1658216946f0d6c51b831a90af215c21483e32759215e1ad91a509a2138c0368387071228bc42b8b39222a070c1ed856314763594261485786b60ccc1f3835b070e0e1451a806d0832138c2688857071228bc19981c3020e427404a831b086a10e434a85610e8228ec8028a631ee928c65188a5597ce14645ef4a318a3a146c5ee4857a22a138c20c806d146a0e1c1c4810103b2046c5178dc31fc600a42118fcf01964b1c721473381963f4a18ccb8310ad090e97f831904862efa18cc51d0a362eaa132c31904ca146c28b8ace86332e145c6851915b509965328ad2848714645d8402588860092120cb610e8e2d7a10dc3bb0485085e56e8adb15aa2acc568862d0a923f02036c385029a01b210ac06f03e34e4c18d414d806a4cb2036c06d03ba4eb2036ca35070e0ddc1c4835b061614d498e806d0242127426f84dd098e07640e183db029a03440f8821704360904132833b0e6608542cd945a83e30ddc0a683db070e0e240f882659672130c2b18a3083e30e148aa83e303e20994123860684cb182c2ec868280db0e1c1c48535263a0e1401b806d018f09949c9406d870e0e241bb830b167201b40ec81c307b6044c0a69457146101b61c383890a6a4c7401b8385093a137c26e80c70886142c28480d100da0c62063c387071214d41ad84dd09be127425184c716724c7451a838506ee0c2c29b8435086e10ec2af870914aa04e409b801f23ba0ef40cf93c3018e4d4c84680cb1a6a34b46948cb10aea296252ac037070a034452a8319988a0c6252ac43700db00dc03691ea946b0e1c1c28a35006a4482529c1730f55290607c80d1090a13a251bc27922aa115a51aca3716720e241c29425070e0ddc9d681dd03b2070c1ed81371602130c518c6db0dc228ec64c8d6d146228d251fd10b0b1928de1c48385146e1a043234a3d8676514251bc35b06662bf40ec83e6945f297c5174a31947a28fc0928a310ea628da51fca570ea6294a51eca3d0ea6290251aca3514aa049451f4b27886e1114326405780ae02a2580d1c11486508c2b24afd870e4dba57ac1dd07cd215e5a28b290a2e2cea10ac4370429) (ReplayFast.packedGroup 6 0x4dea5a8c4c309d92d3e32f85da969311243208682968b08e418192d31122035c10b8aee96872d9455c80d7151d2cfe0768aa0967b00cc8ac4b3b81ae2c5a59cc45f114211e259bc3a9045e0d2c90548558c3219ec33744f389e613ac375949e8f2b1e5442a4b33854a3e7a598c5792692468a597c61908a211c498590fb22da07a2596cb0103d12cae1fd918b23f92ca60c481e496470f141ba45918b520ffc2c88636964319ec9614b1fa0d6183c3f3800b21051276a2d945d093a1c6a58ec67d25852c06283843f20012bf6222843705362bde38f864a95d71c7c14d8b2695d3437443d4ae789ca01fa572c44508861c244e490fb0e8e1b0c4e2471f8e321c7c87d4ae389ee1c3c8fc4ae184aa00ac3bc4adf816631b256ec15b27012b6e22c841f25012b560a7828f0acd2b4e229809695a308e432a887a959f1fbc44e92d28f530ec488181770f521fe2563c3bd033d2b1611782cf04b52af6406880b211620a4892851e956721143f592b30a4529be149912094cb15b427b928694c7122c2c34a5f8a2204d2060c4250b12030252bc56d09ee4d1a52ac41b203d292e236880724ca28e2201c48b0805292614382552739291e22f8421262d291637a836e947f029486d4a3b98961dea51cc41b100e202c9b18a37905215ac96c4879914a382a410c02d232a4c1a3ecc44b292a4ff23bcc043260e1de484142d589ee468c387856f251e21d2002c2a510de21e443b800510421f64416889f05aa1d449ba4a35817a173a518d389258a11dc963824f04ae2094835809d076a03a49da471388e21c4a517c0e9045e0d449da4a298156015417c80ad04c522ce04292b0915b00ec048489786aa1aa49df4851877e45821e3c6ad08fa214207dc3c701f52256287855e90af14ac2c6483181d60442411c6c306ba0c6a2e2c45d281112868f984530b8a471c250852f27d9206e0ad936e8227044c02980511035044e03d807d04da044a3f8c41d26c11f4614991c48f8f183c23588228f4b12140418ce48f2f339434dc69b19ed1e16918818d0f091c460e580a88dcb02d4848403f99ee00fc34dcca301451a2e16094208cc3131c2024547854a11ac3e840478c7e1d1c4e3400588ba183c43788210cae21e43ec906b054a227c84180a105aa4e9c1d680050a8e011c37b93728b6f500c3bd859d247116be31286828a274c4428d93bc89d31fc4448403f807e1a0c312830f889a33da180c8df043f1d3c46d403f8cfe19ec10f88b519ee13a42898301007e0fd48608c7118a600b4964830f0616117c9c484770496209c40483fb198a16748b4403f8cfe19ec45a821f19ee13a4289803f256a430201fcc530cfe19ec45a84e906020cbc198803f254e31da01fc45f08ee20a43b9930919d6331401f85fd22710c06197833118e6315c18092a71a250c0622f80a3061a3234624830108424b8423b8d21104e52642c345138a2633946818d0f0ae6314c9908c53084200b4964847b222220a42ce8773198a018c01d824b2901144e1978331254e33aa274c0a30cf619fc0658ceb09bb02cc24dc1552139087e511821e890b028c67b421f8cf600d410f8d19009e475491f80b118f244ac9d081bb22e5087e45a8cf718e2028c8ba80bb19e6117c0518cc51a1e33f42bc8479104e0554404909d27e233aa10cc55b079603f43a0869f097d085e1da80e9218d085621092c6826715e42be8f0680d70d6c0358897042d03e62ab916080db2254374406b82360854099806d0d9a0e141c3837706b60c2c24d821f042e01d4035809724ea10dc21c83e724220ef410c813701f213a210cc4850432034210bc2170935130e1f883ef086e14dc2554219866e0ef4a3481370956144c2db4025843e0864366830b24224e440128482893701b41ad90c489071c2487d43d98d02172210ac1dd00da0e141c3835b218a1334090821f03e202f4996809707ce08542c643a59122097218cc3bb05c20f9a132c3bb05c60f9a12ec3530dd1091e2aa858c84870ebc1b6421b883e36d2099c06d0bda0e141c3837707120d6c862821d043e137c27284d30a6a04cc090805b042e01ac10d90cd012e10d421c843b0abe0f9c2ef83a5077a0eec337813704860c641238b4914de2bec1328b50848f097412382cb17922eec5ac8bcb04cb1954821424796ae2e2c5c3824716f509765ea8be516c62f84123c125034e023a121c35b09ca137c86281f7043a090c132824707ce0eec51882cb045e09743df87c70511091e26f84e50bda2cac59e8517169d086e36d83d905c2130c2ef90a4842f0e1c1c2806e826701b41ad90c503b2041a063c705210901b609984df02664c741c2835b00da0f8c1ec8121006e09c426e8c45098501b6099931d070a0e1c036806e811f03b42a081770f4e1e9441b87f3096a1a2c1b74037806e031a037c03b011d01b61c281d902664d4c98e835b024201bc112802303da4e4c59c915523ba01d402d84d9098e07dc367806d146a0e1c1bb83890ace025c8a684ab086a10e49d1869b090615a410d8247042e3e4c18c849b1c1a39c477c90671dfd126e715857d09363a9c0a28a6e893705049ed43199fd63a9477e813f14dd085e18c82171e4e3b4c8118c331cc5085e776821716b640847308c331da1085e10b813f1d290c6618c849b0b5e051410bc831042e18b457f45af9c16)) (q (ReplayFast.packedGroup 6 0x1e4c426882520d6498c0a18e32909b050c4468db48f27050c7d247919d263a446c38e8d27ce39ea2a9c6d9064220ec25c408d85e602241c2837907160e34088819d011a154a332c3bf0dba00fc0c786652719154e14d85530d051da6092851b148a1fe4381c7a3028d1b9e09287a8831f063c057469d8d3a0d541a88b090bf62b2a34ec6d704722d4c43685d110f61a1c58284e90bda2c2232ec05d0ab913a61d884e90dd116be36b8305151629ec53b8a89176a0ebc11c834928d5031e1c2837907160e34088819d0112023495487030b5d02360ef82f3077e144c046873f0d2a130c06388f5122a03644ef40c7818e15622adc12516a9031e09b80f9018e24ba2acc8e11212153e06d8910811b04dc328865f0cce023407c88e101b6242207cc0dd01b223aa046c08d01f224ec48088e3125e1bd42618b5f0d8224e207cc0c712322384484890712221b5c11c834709862d4c365886d10f6245a063c4370a6e049406393cb11f9031e06b89a113261bd42618b5f0d82267a046c8f5132e035c48a4089833a0bcc1df86dd007e0f9c193835f0536022404686830cce197406385590a9e2142063c2f305360efc1c2838b071a067414a8089011a1a0c332865d0cce197c1f3836306be144c36e803f01f210642f7855b0886214438292bd0852030c057936d0036166c06386d10d3a108c3738f091ffa526c7fa46e78dce3c1c7e68a931ead1b9e3738edd29363d52373c6e71f962a4c78246e78052313c9c382551ded1a7601f84a71b5d1a361178ad68ab7197433383bf05e60f9c1af83270dba00fc2acd117149a13c600e92f3018503e617986830cba199c1df83e706be144c27880f9222e293400e807f018513c617983bf07ce0d8c28984f08803240c4848207122d06761c58379077e0bcc0e383e706520674200826f158e00842ac855288030674333865f038e0efc17983e706c60d7c1a083290222144c1c6838b06f20e1420087410ab215542ad8f6718621a3404686670cbe0c1488b853707de1a7448c891311c2241c564890901d60ebc567469d85364db41b2468d877e0bcc1c2838b0a26071c1f38329033a10043a0855906c6023488b899f0cef23ec320c0d71239157635c8517840e4412200c6650cba1cdc320819a833b071c1df82f307ce0d8c289838d0716188c39f932f080215642ad869516a1044628b8111038e0efc17983e706be0ca4289838d07160de41c2819d0e0615740cf819b014e190604691428abb0bcc1df81110a260e2c1bc83850e6e1004476898d01ae242a0cec7410e7e15642aa855b033a23b42a9c08d222d067629e819d16062fc40d78552833b035c32f853d16362c5c5898acd16221d4c33b819d081e081c58685ef1629145e1df82f30222071c1f383630a260e2c1bc838516b11006381870505e6188c2ae8b4882230e2c1bc83850802145c0888b1917ed16be17986670c461a0c32092150585160636b8b0e8223145c1c6838b06f20e142c0811101d22d9406b8ab882230d8c2fc85fb0bda0bcc86681df03420efc3468b7516062fe45f88bed17e60d4428d805d0d6204443c8879310c6213444186510e7e1bbc2d787148d1b1a74373868d0d721ad460146e781ae2c3234ec0d715991a361a3823100ba441410380d7162916062f18b3b17e9145e20082f3077e144c1bc8aa90a2e178c553451786f20bcc1df851308022aa41b190cd03be2a8c1c28a99151e0e2c53f85810a822a8426285168b030de417983bf0a260e1454c8a8f08022aa41c58a7f0b022a7434e84c5167e1a3234eca7f0a2e2a62346c4c50bda17ec5508aa5152a103c9bc90cb0971160626d851781ba2a7a200c2f3077e144c1c6838b06f20e14200874125521cfc29e86510cbe145c0d081df0b022a6453f8aab152e2a9c55183490ea608e434e8b628b031b4c1aa855316062c5c55c8b4515dd154e1aa80d717f22fc435487530a3616043734517877e0bcc28984010e7e197c9548741071a0e2c1bc838507ce0d041af88970d1a145c2a9876912551a363698b4316ea2d945818bf917a22fc407486a9045e0ed45b187530d1a499a5a1c6d30606035c58d8b1715722c4c5778ac90ea6085c4489310961f08e410b48978cbe194454c88ed14fe2aac54b8aa7152a08bc2a98aa316c61d4c34ec689262252742e845538cba02342a9451383b241ea200c379070a10041a483551531100634e838d07160de417983bf070a144c0ef83e7064e0d7c5a78517112e2a5454c88ed0e0a43440fb8207154a037431e94d9153e1a0c2009116912f1da406b8b648ed3068c07480d716ea2fe435487690222036402e8bef09aa2fb228bcb0314fe2c5c55c8acd04621abc18186d30dd243444488207042e2c54577863d0cce1a0a289c6ef071a0e2c1bc82f3077e0e1428983e706be2d745b18a7f157206ac5a1451386f20e2c1c6838516d22d6c37786950d3e144c58d8a7f0ea6225c28a8517161e12ac2fe85f110fd144e3778b6115322aac35787530a252da60d08b438dde0e341c5837905e60e145a18b5d16c62c0c58d8a7f159a1abc3a980e91f261b9c0ce889b04aa42f25b1cb6115322aac35787530a364efa5b0c0d717f22d7e3a9851b112d2d761c58379070a2d6e5f88b1301ae2a8a5accbf715522c6606b8b1896ab03a43d44ac9846208e45644b5381d2) (ReplayFast.packedGroup 6 0x33ac38f4581954a01d41f9895912aa19ec45489570e8e1d4c4ad894f077e1cfc3a1932f0dde1c1c29e8551124625144a6830501da2bb4193834106c20d5c2ed88e51286254c96988910b020b044a04aeda19a06840eb86e7120522a64aa89590c4a111421b85e30bda254c32689510b1e1ac42d5885f11520e2c1bc8903128a1bd438a851b0a3a253c26b894a95d725541af89c295af1d543ab89fe959f23ec3aa88ee959b007421e80ab038e02ba565c3c9229d2b264ac874b12b52b1e36e86fb21f52b0e222843d0cca0d7c1328678957f199455dc1d307412ae64eb89d90e8e276a55bc53512ed2ad65558958955f17d41104aa99552284a555c9470eaa255a554ca110eaa2702553c9b713ae1d544ec4aa585921a04545879705212a8e50d8a170e9e270a550c2e711b12a7e4aa8207133904ce0998ffd0afe3c2254eca19142e1d544e14a9987de2a646e64a97952e27f254cc3ef1ffa107c7fa4a9794321d4c50b4a9587de3e62549c6fb151f286c3a78a1695170fbc6774a8394361d2c50c4a7f80ba23f253dc3ef1dcd29761af82dc9257008c00b801d00424eba426c443109923b68e185d080eb01d47db4867a43e26e203ac0751f2623b4495843707de005c43380bd051e4cb404b813d029e297495085c31f7d29766ea8e55201649fc75c486780ea3e4c21b801710cd23b621b8017016a219e147809280eb23b477a88670592297406580751cba40c421b8a8314fe4b249ca8f6880eb0b2403a8a5d0d06032c47680a3088610dc1f983f108b2106c53d93a502b62a2c38d853909162cf47a24a8b888a10f4544c6df066e0cec36e912c950f10dc00b80930716024253dc45925f63efa52ec8ed0146005c8fb93f523c604f452e8aeb0b3a29ec53f90271cba170c05892a094f7116420d80312821297653d8d5080eb23b405183ef002e01d452e91f715fa35446a08a7b94ea35aa52ec8ed14f638641f78f111e36116403a88d9285202c44148d990ee641fc52e8ee294f723b41f78f111e36116453d8445087a50a4412906b23ca2294799407591da3bd454389d5059223b446c88670196030c03b807512aa23e4544808b12d60b4416589c3130a0eec86f8318951310dc00b8021012e246c0d181ad126e270c1bc889716812a1e5418866950b15ec59c4a8388363eb253fc45f02b6053c8138ec514fb22849cd4a7b91da0fbc78d841b1e21297622284370b7a4cea495cef511db23b4059886714ba24ac71d4a5d81764a82495c8ed017636f47d688671f6e24ac52e8f9314ef00b430ad38902eb094412c802d148e0fe41fd804b08be2234a038c67258a209441486d711060a8483588130ee61854436817520c524ae04c8a5d1f26219c32882a5125600b457091710ef241ac125882508963dcc53b86830586261253bc023002e16f4843492b88d629747c9886711da24ac452906b104a50a405d8de694bb02fc4764a4d842e1ef412d4291888a10dc1488af6945f046c21492fc80f3092c0808078925710dc6ee890b82aa47d2476c437002e0554048486787de3e823e6c41d1a3a346c3e692f70ef51f36022841d005a41c493183b50f9a1dbc0318a2f00c11f368389263076a1074016881325da14ec0768239055a1f3443387b511da4c1c3b8880910f60fea476c02d11060d4459548e3808a10740168a6b100e204483588130eee41c4931853b00c601841da80e9046204349da4897865243f2426c021026a0dfc09d479383021bfa3c8c02d0842505a35ccab3104d1a7627b856f26bd1a3624a935d22c51a269759162846f443442285790e1e45dc8cc4233846e08cc3b2466586be0bbc86645d3852a159a29ac9890eaa261a28bc6ad0dd103d607483ab218d023e04780f5155e0e2c1c28516811f1a2404742dd87760b741f3408f86c6023c5d480f5155e2e041a88c190bda09942f18c1317b630541028bb70a6a163c3df8c1d10821ac431685ac8a331ad41018519062914d61c783890a2f145c5924519a546174a28bc0d717f5023e07a8aaf14ba071c5b381df1822074c59281a101ae2fec1bb8bfd0762049404780d9181a131460540f58cca1394608851717f60e1c0358b2501e203d45b38563181a15040d384df18160e2428c85351e49145e26f83630a2e0d145c08a5d05da43f49a945178a2e304c2f68c188a2f302c28b8b810d1317ec60c45178d76081c344805b0a2e08c460a85e318311a2635d836309a604842728c0d01e230445b393d3062a1dac41e466583b229722e9c2cb278d118e1a5858f0462081c35c83150fb61f84431885f0f86220c2e985ad04b62b14307846305a245eca2f86328b5f141429b4557894614d2274c0bb1b6906762078dd88223022405d83bf01120f8404688510aae1c1439f865f0ca20674954866507160e3421c91130a2204441798513070a0a543c887930d120c1442683b109d22bb453d8aff15f20d1c0748bb50fea1ed41168283159113a6426868909d22a2c53e8a8715062ed411c80ed0fea16bc43385ed10f62a12274c4e916162c1c37a869c8d131b5c36c8b3489d30d1c07483b1060a1a245a686f50d6a13a45da8b4b0fea17ec34687b48d1303a41d8830504722d4c3d9886d0fe61744344836c909b0c1455d8a77157e2adc55a8ac30db203ac1a38239075e51ac85847938f26050c7d74793824a))) (q (q (ReplayFast.packedGroup 6 0x2bba42fc38d008d16ae57f898486fb1b1c255433b933a0a5e47c80db13c9011e19d89c3063a0cec14b89c506a61b4c03a8a8f008e2a94312863f0c7a19ec4e389bf160a1d4c354892d137a0df433192a92782270438385510462163c4d289bb0b560c1442f437d87de007421e8b0912ed0a5e547829706760c7431280750db62b2c01f863f0c7a17e42f189c7137e26dc4e082310b1e2b5c35885ab131e21741be839115ca218c87a89a5121a4de4522840f125a08644dd4ad787de0d1435a82071eaa3d5c20f910495970cec4e14a8f90820cec18e8aa512c2270c16589770cf6092c53d843707de0b0c53f825504d236ba53fc3ef1e6d29ee01180172365217e1d8885f01da1eda331c3f30cc6416251fd4c3040608144cc488587de3e12420c3ef154a3e12258c9b7096217cc54e47b389622a742f989d4896317bc2f68aa686770fbc552833b1f090f4653f89d8867701d419d83d0873716e42de8017003a17bc31e807f07360d6c18d43d187aa29ea19dc31d05a20cec312807509622a0c5478b0b0bf2178c2f683d10c8b19145108751140119163ab874b14050f4632281c907a1191646e874b11bd0f461e883d50696092c1f78017003a191446e8a2113b2284c49d81db0daa08c447e807f00ba03a462c93b68c8b0f441a5824b07de005c00e874b11be276c50a8a0d127a076c36b82310d62163c47f807f0b560174074884118b21eca258c31d06760f341258075088a110c21b83f307de005c1f8801d004212c43228a9d143223642dc85f30eae42ec4ea89fd135e07540e481db123604d449b88f900fe049402e8d8a89631c9c18e8075059e0cec33d8acb0bc617b459384b10eae26245098a0b2552118c34a89a106ba0a5c18d44b186760c7433d82cf096226245008589278112c618e833b0cf62b2c2f685e300ea0f44167834b154a18940118017003a008456b897f275e27ec4fc92a90dae08c4358858f0dde1c1c2d589ab10ba0c1443190c7110a4de425889ed147e134c49980e911e92b5e19d831d0cf62b2c2f685e3007e1b7403a83d1059e0d2c1e68aa507e60fc49978ad70d86139487d90bb0996162426b86ef278225d4474897b130626044be830501d61acc23e86d726852b5e00e843d15ae02a416188c495af110c01081d5026a417c1ce4acb80ea0f5416783cd07e62adc33592a927822aa437787070a7a08c4564888b15ae1d54583855111b626c449c89f303aa03b4373891c9117287446e89b3140207540e481db123e24ec44588fc95931d5c3ac8a1c8dc32b5c50e875914010cee18e8aa506761b82547c74f15fa25c219dc30b079a092c1f7843d07261c7c36f833706761b7468b885505a20b048ad46e1863a092c552807507de16043708a8f15921c7c68983d519592b2668b83d519612a3e12588a88dc30fbc370871f1a2e317412a8cd29153005c00e90c28dc3344c62d825519a1160601180170b7a089a18ecac9063a1b6c31283ef15d90c7618e8ac9115201d41f985810dc24b3433583c90c024b0429e8a17069e1d644fe906d0aa224dc4f880ed1ce6251626a89e48dc3160418e8ac91152189403a83f3128a00fc33d9059151e255c50885fd13ae1c7c1f786e11a52103c4f94a8f869e1d3c5068a150d56163c99e85aa928b111421b864915fa285a2c0c31d159201d431d8a8f159218941f783f10dba1bec4a290ec863b2b24454858100ea111421b83ef07e2251c5658af7063a1b7496686fb0c9233ac876431d938a18944e489c30e9a18ec2fe85e7137a26fc4db89c10d56163c2d5885d1082218c449831c95f30d54a0a431d8d561ba418e835526ee23bc20784cd13752b2e2c08ac90c7e270a564c8a90b02189403a8ac915f22c0c54e867b0be217f42f38aa715522b2c4e28047137e271c58293c10d62163c3a9892d0a7a16ac4de885d0aa242a44dd840f01da12e2565c07515922c0c57c8acb15fa2c2e50f874b14392b2e55288a9159201d42c08b03153a19ec5654ac991521604312807507e6251c4ac8ab515921d5c3358955129e254c33d85f90bda4cbc9e0894912a2248c29e85510d62163c4a685ab081e03b442e90a9097122a62c08aa500ea0fbc00e843d1152251c4a08b0b12b22b243ab8955129e19ec9978b08961722a44aa8075154a16044548b0b0db600fc38f4b0b9282251c1f7801d087a2ad44ab87590e9e253c4ad895520da19ec584c0af15fd011e4e289c9008e270a57ec7550e9e288431f8a1a9153160403a88a912ee2bf45818ab695fb01d457e898b0dba1c7c01f898495fb1d3c4c285fb130d22a62c08aa500ea0fbc57e8b0b16121b6c4544b0b87de1b744544b0987de2c244e189c9007e19ec2f3871f1382195469e4b0987de2c2c3a78a17007e18fc38f8b0912d92c2e1f78a1b007e18fc38f897116130b3468b4afd8b022a9403a83ef003a10f457e8b0315fe02bc5828b07143a1d643a78a01265e2882583c07515ae1d543a5932f143d2c1603a89c7138a1d1c3a989c9265e26f2581c445086e17ec2fa864495ff38b45998f848b031604545829b15f12bf62228437087a19ec33985e10c892be622284370c9617c45934a8b87de2a2c4544af7888a10dc2fd85f50c9116061f78023002e16044aa803f0c7e18ec49f8951044a0e244a1820b15df334c38f4aed8e3e25162268d2a9153) (ReplayFast.packedGroup 6 0x26cc5548305074e08c412d87bd0f8243d486388032206090c1eb8ab702be199c997893a920301d450e874f1442011c1f780a5153a2b245008437002e24044b78aed0a6a0b3404981d50b1a155449d8f8505e202f44ac8af11dba2c240d48aa709c623f2578c3f307de080c10289a114161b342e44aed808e10dc00b866701260b943414acd803a10f405480ab0cce4cba480c08b11b918a617588dc8377153c314890107222bb456689a1008e2a9450583ef12b2081c7ac8af100ea110c1f7843d09ca2804269856f0afa3d6c76e81bb0ac12bc61f783f115e22bde36084aa95e323f4577c0db13d12a961f983ef15492bb65658023002e0e445668226920318a4011801712022b2c1128acd8bf62862565c5ed1431240602383f307de208c4808aa58d7e1722480c629141625bc55089a08c53153c02383ef07e21af41ca8397120225f4314899913f2139447b84ab01b62782314c395072e008c00b86bd12fa08a41f78aa5132e26744af84e51f3a17ec31488eb1286053c0aa8a3f1cfe3b747aa8f591eae06a422c8f52954b0e541cb8023002e1af44be822907de2a844b585fb160624fa550c3ef04163cda4bec3f307de17242fa941e920301d41f781550265153e052804700ea24344be8901123a153c3ab8751123e248435e92d48a9f153c4848901123a244e41184372729153e48a8901123a25f41f783f112262384550891f0d7a12ac2a74aa18626240448e80a5121a01d41f983f10e161d2c490839d21761b042a749139202139448e490192fa0294486804700ea0d3c3aa87590e9e247c48a892125aa41b436386c91202244448480db11c22a842c6853d0aa243c44894aa1922a076c45e497d814a243403a83f307e225f4552891d0e9e248448d86dd15412a96052890d12fa0fcc1f886db12362a8601f871a95171b6c1f983ef07e2162c63c871a92fb01d422184370a6e247c29c875509ae24723d4ca1714361d1c50c47698e9a285a200c9fd1236286c4d7893711f2049407485430f5109de22186c10985029613b884104ee0684052838b06f20e3448d89af14322a1c0e381df126e1da44fe4277814a09dc550840110bf0bb4543440192d60fbc4aa85ab080226741018f551dba2a1c05e8f57189e367a2d5c387057913c610590d0880309cca0f42bd886e005c04882e7012d09de052827707160e1415e83e706c22bb21b2c8f901ae267215ec44507de007421e82bc84ef029422283ef003a10f413b83e7057b0eec1df83bd0cea02bc2d54277879a02941b18aeb06ae25ac4ce90d3142d02960238075088610dc1f78023002e10f47ce836510be2a1c17982bd012e4cb41c7837b070e10041958327064a0d041af827709e20b0415f866704d2029455d858d0ad2132455c8a990e1e25644b789759342434c50e44f1808e0fbc7ce803f00ea111400b801d087a25d427886830b1a4bcc05785550cf248242f28ab916122a6451f870f12b125d603a83ef02661b464b3894f12fe265c28c8a0089e300fc00b84f088030bcc01f8075088a110c21e8265219a0f9c55d8709066e0ef487d86830b1a4824a6e86d0857b0d9454382f3112e217c01f804700ea11142218017003a10f41c5838506f20e3414a811115761c24341840104ca0f9c33c9209066e0ef42f385e521f60af436880c309b201fa200c38d02222aec0108379088604e41c282f3088a005c00e843d064e0c941af836112ea19e490485e5157201fc58480c3080202bc0638585033525d615f80a512ea25f43a389a114f723f406b891e92fb00842218139123a26c449c90d511f525d60108443027226d449088ff21aa24f242fca8706ca0d8c13285e3008e0bcc866885e86cb0d94543485f95e21a0a1b2c36510821b6c01f8445088604441bc838d0e122bf21b2c365108310dc00b8aca8e2310dc00b81df03ae02421b2c075070a0e2c1b281df03ba2bba1b2c38d15760444543431d8aaa4322063c3ef06c9011e552885f0cf6031c16180c714f62a2c57b885f0cf6011c18e8aa500ea0fbc57f89731312261c18183450d5e1d1c3a9898b12fe0efc39f86230aa24cbc383897d124e25d407683b10e222c3c1f347118da60fcc19385db130608c43b640c7808e10dc00b80c706f20dec04b40c7808e2a2c2228437154a217c01f867b15ee29ec0638075063a21043888acd05361932566c44508860fc400e843d161a0f9c195832721da0b04384932f015d1c4633d83ef002e007421e8abb077e433419382c101560224388932d02651c464bf82cb12cd031e03a80c70e222aee55d8acd14061d1c5004acd8e9a1d4c5104abb943a287c3a489fe8e23007421e81df0e21031e5668443003a188c25480c7157529ee5458047063a092c1c2835714f64314593455b926624544d5855b11e92c3e1f782c315fe26244c388c50ea6077c4bf4b0d888a110c1f88337077e0ee438490ec96130fbc7aa8f57083e367a57bc85f007e1b6c38f8af6960728fc79b4af790be1b6c01f8af715fb1bac87d4af790be011c2f68445086e19341b1867b154a110c1f7801d06f21c2408890cd0c4612a41618aff11892bbe46388bb151f035c45e485f90be2a3a576c99d15cb23e456bc0d712352a3e22284370536192a42fc31d0496217c53d8a8e9597025c0e98092951f011c1c4831d07de25ac4ce820319a2)) (q (ReplayFast.packedGroup 6 0x265c06e89de824f1d541e686e1133e035c06e8acf09b2279a07cc0f91326035c47940c793ca03744ce40a589ae09da023c075014a049c06383650e72011c1ce888509ae1702442c075008e221409387390e96268444580d711f9222e063807506ca011c05284e50739221609380c70e7202944c780d701ba23bc26f89b8873b19144e489c70e9226f2023c365018e1b6c052807507e60fc4023839d110a1c6a106c20d1385221601f820d15310e760238a8b018d011e06386bd024e04f40238445086e10f4392914311710d9639c80a506ca22144c780c7024e04f41f983f1073a42ec3608a7e86cb031c093813d008e110c21b86bd0df62b1c392830b065a00fc96085850a66137c1b24885818e049c09e8047088610dc1f7888509be14e444581270e72031c44284df1342244e06e89e8910b2214093813d018e244c02383ef1117222c7ce4913888610dc29b84d70a71222e03a870f024e1ce409e80a5008e0fbc4af83a31e120a3c1ea90b4910b049c39c88fd01ae26823f0ca190eae27f2024c22f059e012239cc0c7024e04f4489470da72a208a208c6c9158d10362069164818f049c09e80a500ea104406389c5138e1d1c3a989c9137a2aac82f8127027a029406380750822271c02383ef1f3a1c3c2218437152a14e4093813d014a10441ce80c7138e01d44e287471392011c1f78a9d1f3a1c343878753137a2aac39c892d079615543a08695160a197c4e08219137613544428aa7081e1f82442c13d086e162c0cd9395155d1ce64d2813d088610dc1f7812506de3ac43fc85390f46051c0d1853589b223ba063c04700ea02942088a9d007e049c09e8443086e005c00e86e10c4e1b74555809701220bac34186670a6a417c1ce9395018e1ce439d90fb0d9e14e4442858d059e28bca668ab4818f01d42088627024e04f43708aab086e005c04b905f014a2a7404882eb008e1a0c333853515920e749ca80c70d2a222a557c3290635222e29a8885059e2ad41acc3590635031e093813d014a0e7403a8a9d05d6011c341865f155208e455586dd07de3e7401f8443086e43ec3a086cf0a7a14e40638f990e1e222a555c443004204e418e81348c4f2c2c3aa874f144110462088627024e04f43b5c437002e1daa550c1db11952a4e36e86fb007e43ea313c127014a0fbc1f88627131e2a4c06e837d13712a4e03a80a5024e2a6454989c90e9a26f42948a7e953300fc4e14a938df61b7487d86c714ff03744dc462780ea0fcc1f783f10eb21d3c31386c7095614a420689fd0dba1bec01f90e28c4f049c09e8443086e005c01086270b82257c04b83810272031a4afc127027a110c01088b902724fdc86448b987de3e640a18e8e8c4f189c0934721925203744974627888610dc09e853307e60fbc1f880210e42170436e906d21761c6c09a803f192224dc09289ae8b8327ac06e89a28823049c0528075138a1044313852913ce170403a8127014a2714208852913ce22e406c88fa91731b24401c13d086e0d6c9ca831a8c4f0fbc1f8837d024e04f421b80170c4e1dae1c98096882310344ff86dd0df6104401f90fb0d8e1b24313c9e70b8303744cf42298046005c55782288a9f27f4208c759142d10362068a030e9e27fa206c7590ea2287a1bfc94f0eb2255a106ca1b0ea227f2100c76b062906ee06d84e511f1057e4f080db11ed04ae4fc87591411049e2a7815b0a9e0294011801702be049c4e38395072e04ac11082290be2270a095c0a5024e271c023839712c20e544c783ef219e2a844df412787de01d402381bb100602940938aa5137e04ac4a38207040a257a095c5fb1385049e1f78075008e06ec40187e10e16029445c83e9138a2a743a38f9d13921c3c2e085e70bfa17c44e089b7137e103c20684110c5a189c4dd896104320e441bf884d125a263c4d28eb1041a0804093812b232d17060528075138a1d4c4de87471392011c1f7870b153a3e745558a7f137e12c42ee85c1138129fe316820712bf25841c8898e8b831064052804707de0fc42e5840f0c0e26eca6c90e8837701d402387e107de1c2c05283f30046005c1f881bb138a2a7436987470d521d4c7ce89c9137a1c3c4af92b7155612c42e085dd06a642ec4e089a50462103c4dd8219099a24b48a988ee92bf17f413c8a99136d06ee0dd89018046005c2f685fb256d06ee05289c282bf06ec0af48039eba1c3c7ac47e187de3fe43878ff483770fbc03a80471f3a1c3c7cc415f8a9e011c03a8023002e06ec0af8395072e1f8440182290d8a17c454987249007011c1cb8075086e005c0498155029e200c4b687590e9e259c4b8896b25aa163417886c70aa201cc2fe84ee90070fbc53f8f9d050e3e147738f991d1e02f405a8daf1f2e49fc71647e182be153c023839700460e540dd807507de005c11090cf0fc2053c48081551005240601180170442250c5508950900710dc00b809307de0b4451f8f471eb23b7473f80bd016a367c7ab8b09250a387a3f0c96d12be24fc1a7874f0d5e28fc4b8896b062a4b343f0895d0f862b120afc1bb0a9e240414a8075143a1d3c51083ef014a2a744b7815f0f8214d416682731f091f061e4866705bd057e4b781f700ea28743a78a210dba0d3c36980a5153a00fc5648a0107e6008c00b83f112b2089411082d10d9a43ec85d85dd0dde) (q (ReplayFast.packedGroup 6 0x1b4c9979247127626cc1d5830501da1db403a8a9d043a17f455a42ab943a011c03a83f713d25054448889d10c642a4130932f1276491c4d982ab098227d2155c6d301da4dec116c07507e608b42ed8aa90472103c55b84b90a7a4f02130ca9d0ca2199c32f8ab7155206c611c887a81eb098403a83cd015201245108a9d0bba2aa43708a1d069e03d40d88ab5043a2a9c1e4866725521d0c99787070a7a154449d89b313ea0eac182840f01da154a130c075079a02a40248a21153a17745548a1d069e03d40d88ab5043a2a9c0238ab7059e0abc4b7834b04c20d7432882aa86bb1f1444e87bd10c6174434386e88697108420e88dd05d63f5a157c2cf069e0abc1308ac5084210740fb8af10d023f5a157c34f0f7a1f1487a889d0dd20fcc1f886850d4e419485d89b2855718f43148682843b2a74118822f1552198c55b41b180ea17c454e40f5815201d41e685ef153902a60248acb0092011c03a8a0b015203d43f040a98092282c02380a9140203d627089d907ee135c4f440a9809228842f18a131416011c1f983f10bf617e44ac89d907ee27a426f86c111fa42ec0d889b304621b5c1d3830509be23f41a6805d098a27d4075907510610296360821c809301d41f98757014a02a402480f5122a19143f0866b255217b44fd869513f217ec4a7834b046217e44e7873909be23d402e855d132e08761ae8901063503d602480a50152011c26b80f5043a138433182ad09960f2433392a9265e1d0c37787070a7a13942fd82ab03a20eac18e894b13c623cc4ee82af13510c761fb8951140a23dc4f789ad055f0d2c11880eb081e0c142a942ab9292272c4e888f1139a269c4e9834b04621acc07586d908fa0c141d39340843b03d40238127043903d603a83cd07e60fc42fa86bf0bbe13942f68a8313ca255447c8a0f099642ec1a586d7046227c44d7847d01d60c141d38321107612dc20787b2809302940548075008e012415584d7055e03d454184e10bda0ab207ac047088a10f4265831d265e200c37784e509c203d42ef85ed0ce503d632880f513aa25244e589d1139a269c32f86b308fa0c141a1cd2f13a503d6093865f05b60fdc4c08951140a23dc4f780f513590b6e4bd894b13c623cc4ee89a901eb0b3c36b805d01d603d2157c4e10bf617044ea42ad93b628341fb89ea855701d43ab86450fc225fc10c89ed0bf601d43f0894f069608bc16785e30bda17e44fd89f9139e1ce420784df26ee23d443687c52791012605280a900ea1d5c02487e112fe24cc2fd894f059e01d43f0864507e60fc42f185f913f6273c36b873909be1b0447a90bb01d201744d580f5860a2cda024c0a5015203d42fd80a50152135c07a80490bda138402385e3055627844c0893513a2254450284cb059a0d2c11789ef01da11f420784b709ca20e447b87c327910aae358862d05560fdc15642ab929225e415589d2855b25ec4a589e305570b341a5822f040a4a6a07ac0a900ea0fcc1f88a83130a24dc26b84cb075227944f886d90556281c2fa86bf12aa139485d834b045e0b3c47c89af03520c1407a87fe8557011c1fb821d89c22752024c0a50152011c0118017003a00842708049121e17b457983f709ae2442024c0a50152138400e843d015e012415585fb04390aae4b1808b1199087626b8047043a233c1fb85ed11a908762708047043a0bac121c5ed09ae25a41fb8964843b005c00e8ae70185074649a83f7125d01260ea88c503aa22fc05280a909c207440ea81a1119a22ec07485fb009223020dfc9d30bce2522054c0750eaa247405489b10c4e0f14383814f06e902a60df80750dc20f343aa86f5055e2b3c0e880a907a60d2c1a18ab5133e08741c88a09164e25b43168ef0815301d415686e103a20dac1e6862710ae2a7412182ab12da0b6c00e843d0586022c05442ab80ea189c1e683c9153a011c2228437050a1f0446d82e505860cd416080cb064e19341cd812084870ab4182893907560f341f98ab711b6022c4b682cd04861fd43fb87f30f9e20041eb82ab045a08e42ed8aa885571ed40b282aa855b24e41d58627079a2a74328865f0cce2aa455b823911b6022c4b682cd04861f2c15642af860a0f3403a87550dc2189c42b81bf12720eac54e834d01d20abc3da82df85be197c3338aa904722ada16fc22d00ea2a741f985db155208e41188ab7156a0f2416f485780ea2a741f986d70db22aa44f9865f0bb615441998742855f01d43aa81bf12720eac3fa90b0837f01d431386e1079a2a743aa83cb037e2c1c18e855504324b2c3288667136227cc5548c31156e2f5c18286f504720abc47d834d01d60c843f7883b110a215c4f3488581d61d541e686b308fa1a4425b858f081e1ecc50442af80ea0f3454e86e10c4e15541e592cb155208e40e280f10246067c8818099159a1fdc9a987cf156a0b3c15741c587960714a6a48038796418239cc04700ea1f844ef85ed0e1b0fdc4fc45c1808e17d42fd8127940e0fdc4f240a5827a10dc052870d00ea1d541e680470dc2049c1b289e701b22b3c40186cd14120fdc2718aa686cb0fbc1f881ad8d9e12aa093c13d00ea1b843138aab079a2a740238443086e0fcc00b83f10a721b3c85d89b10b16161426c88fb035a39bc092809112724cbc0cc867b26d9029609e80750eae049c05280f909ca) (ReplayFast.packedGroup 6 0x75e4e185ed137e011c0eb89b907ee17e44db41dd8092072c0ee81cb009202ac26b8aa1121a26e4101c0d911dd072e38883db039621041c580ab0bda00940238277150e04442fc82ac83af0fbc1f88af68397210446c80ab07c60e2c1c282770a26031e0638558815701d40eb8203058202ac3a98025039624aa160c2f303be2a5a101c1d700ea012454e82030cfe2c12101c049015601d43a989bd0406009402482df1391075e03a80ab0ea6009402481d7139226f416082df8b124322160c07501561d4c02481d7137a0b040e488ca858301240eb807501561d4c4de82038342051c0eec1d51195051e024892d134a1bd403a8753137a24341b781250fea1fe43d181470a3a26e429a83b1060a009402489c900ea2a7416f932a83af01d40558753034200942218023002e007401081d7027a072c55d8a97275e0efc0e38513126604d447a815f13560c1437a83b1148a156c3fa853d2656188c965866713f608e44bf41cb80ea1d4c0eb813d0342110c01081cb03be077409a88bf11be22ec101815f1191080e07483bf11b20c1437a83b106de1b9c3fa853d2656188c965866711ae08e446241d78406075c0ef88bc8407008c00b801d004224540e993ae815701244e280ab070a2102055c049138a267c10180ab11f5080e02489c5086e005c0ec81cf0121057e1df87e48157236c0e98640804b012403a872702be2aec3d480250e8e2714055820303be236a101c0750e8e09bc10183b9133e0f9c1bd83610ced080e03a8747133e1bc436a8443004226c41d9826f04060e2c48e81390582255c1af85e7158609941f38a11130e0ef432a8939024a3a6a160c303068a0eec4c3822f05820f9c1de893906de04943fa8e6f0f6a068c06e80ed11f6279c26389f287770994160c36101ae23ea101c0750e8e26c41378897133e0ecc35a83030de21b541f8896d078a261c1dd866304ca2844193834106be0d8410182c112ae23ec3ed8651046222bc39a90c70a7a03ac25f89f2878b01d43a3896d136209bc4cf83b30d6a1bc4221802121661fd43f987df1162080c1f383bd127204ec1ce85e71586284432a8ef30e6a058c74d439d92da267c011801712ae0884113c2cb2211080e1a0835f062a080c4ab40ab82be012403a80250e8e271439387a915760e1c1ab822706ee01d43a389b1123a09bc1f38897077a01ac49c88fb01d2068c055426f85e6236a113c0750e8e06840e581dd03ae24e447d891d01d202ac1bb89b081571bc41b781250dce1fe42a487a313e6051c28e84c113cd009603a815f0e4e2aec02489c7044e27a401284e311fa02ac0eb820181b2247a055c049138e08041c3839d00ea057c39387a90092271c100835704ca2aec0128227088610dc00e843d004214e42c684c90ad20ef41f3837705e602ac137439d80ea057c39387a90092271c1ce8896804b089c4f48049138e08041ab807502be1c9c3d4803f1576011c1f983ef003a008455c83f714161b341cd8387075201ac57a833d07b20ddc01243a9923e27a406c88fc844f057c02489c700ea1c9c3d48227073b0bcc46e42278e4e01d40af87a9007e01244e382010d9e0e6c55d8357044e0f9a1cdc44508860cdc1dc8482844f077c46e420182be287402489c700ea1c9c3d48abb13420d24100835f05de179c50985f114165054448886315a226241dd82dd15ea075c53d420192b2057c4d0820112b2282c1038a1d0d5e0d24a0a88930fba0c52100c20113d2057c50e89a10d5e0d2418180750e4e1ea455d85dd0bde284c55c82310daa136426086e911fa27d444880eb081e218c863872d0ba908060af8a1d13421abc1a48049138e01d439387a91576011c1138a130dd22244431839b12b208c41ce85ef1572080420e83d111ba17541b081dd063219544c4439d8c0e138c06d88fc873701d40af87270f52011c2f885fd14160fdc55c422782be01d439387a9008e1774113434b83be0f9a113ca0b07ee17944ec420182be2874357825d11321f0c1a492dd040625bc02489c701ba0e2c48f415f8e4e0d2c0af81bb86160e6a0afc07502be080426b89e503762672100ca190e9227f20afc5f90bda057c5058727008e110c00b801d087a27641fb89e9044e178c2fd84df098a2804509895900fe0f444fa855f0a7e103c6ed415f8bda00fc1a5872700ea1d2410089f9073613942f6899909ae057a100c5f900ea1d2439386d50886005c00e843d04020d7411389df09be131447a85fb13da157c2f1894f00fe03ac4fd805d06a2103c118937918be376c436872f0fdd089e01f834b0e4e0e6c27284d71326089c103839c844f135c26589dd0bda089c1cec5fb1295089e4798023002e0074125805d044e01fc6d0840f0bc6278a1aec9cf09ae272a100c0750e9200fc1a58727008e0fdc4e785e30bf6274c4a4839b1322080426589cc8403081c1a2804707ee1ac4378847d04020d721cdc6db088a110c361836ba1f60ddc384435d8b1e1b543488303060a26441bb89a686971c9c024804700ea0e7426b89c313720abe2f684e1137e0aae1fb89b68093011c03a83cd00921c9c3a5839d0c4e2a0c27084d70bda03d64ec80a993d20fdc50540498092288403a80a9079a28741a780f514161aac15590dd04c10aae0248a2100ea02a437083cd143a0d3c07a8a0b05562a9c26489f50d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b6c47f4147807e023c03680ab004a011c03a8147143e0ab45068ab912b61aa40d78265131608bc0dd89a30d9e13641cd88ff07ce0b2496d41bb840e06ec0e5c4d911fd06ee57c805d179906be5068a1f12b60d841ab88ff13462be402e82071132181c3e186631772262a0a3c08f00da02ac0a381af002e007403680ab011e051c1b0807f008e06ec0888b2714d106ee0a3835711b6230446a94b5118d06be1ef806c828f099486682e905e6236c46088d5118623143548205168d023e03680ab004a011c1b1808f09ae051c2f684e1055a433417980e6828f023c2708146834728fc4a88943041624fa0a3c08f09ae01b40128147037627ac4d184e501b623fa0a3c08f09ae01b41b186db0156011c86682c90f2e0a440d182bd150e022c1c3831904522a940d781c507ee258c4bc8949028e26420e2c98112a225a40a38998835f252c4bd8965028e264a0d1c4d7008e17d417680e791aa23341fb88ce811f01b41b180ab004a023c50d90cd01ce0bb446c40e780da068c36084df01ce02ac1b18025011e286c86686db05921e5c14883f3035e267413b838b12d625f4302866b11f225544c283470a3106be3608443070e130a0d1c08f01ce2754055806d06c6009450d90cd0db60b243cb829103462a9414585ab0451068e093804682b31c344ef40e789ce01b426d808f0046005c073899d070a17fc2f982251045039e14b808f80da02ac01280e702b2068c04784e709b623fc0d6c0db13d5068e1b190cd05e617e4466415980da0d8c0ac85f90345039e03683630832039c0ac81a38bda00fc36d806d004a011c2228443055a268c360836a82b301b40558437002e433417482f30125039e20c806d06c602ac13285ed004a011c073848b07ee0ab44c090cd0cca0ba44a8814712d1039e20c806d06c602ac13285ed004a011c07384df055a25ec866866505d2252c4b28147868a1462073c06d06c602ac13280250bf6039c47f88e911ca43341a2851905d2239a073c34700da0d8c05582650bda00942fd85e3028e039c5068981219a14641748968828f256c866812185e62302073c34700ba1574052c22f0462260a036c049014a263c03689c30bda178c16089bf138223bc1a380e70bf6251c118865c81cf012403680e7088610dc4db84db0a62075a073c06d0092270c26b89b9055e011a036c049014a263c03a89c50ea626f403689bb099a1304090406d80ea012401289c9014a263c35a8a9d138a0d243a989bd01ce43244d286f502b2051c58281c50cce048c55b83af00da440a0a3c1590092271403a80a5131e1ad454e83490ea626f40a38aa7008e24b426c89b907ee26fc2ee8aa9081e222441986e882b301d402480ab014a263c4e28753137a039c0a388ef23de26e40ac858c833b05cc7374159931e14ac06b890c828f138c26a812191de036c4dc40e7809201d44e28753137a02944c786b5004a272429e85510aaa26ec49680e711de0484553804901b613544dc4121809227141818349024226940a3883b11364b4a0a3c049138a03b43698075153a00944e484b9081e27048a9865f045904860768049138a1b4c03a8a9d004a27241f983f10e0e42ec92392a90ca2197c55b8aa9076a08e43db832110d220ec43d8861137e1b2c4dc40e7809200944e48075138a1d4c4de85511376155449680ed0a7a02944c7834909b239cc4dc40a5804a01244e486dd015601d41f983f1061602944e286a90ea626f4090890d02b243ec85d86ef134a06744dd80e70a7a1554496814706de03b40d187f511de20dc26c88611371039e02483f107e600944e481592176269418280ab014a271435480750ea626f409086dd061643ec3778aab0da62a7402381ad125a2c141e581c503321944333865f033623bc04c8ab71552039c1aa83af04721fbc2c690951156145416487150c4a032a0d6c3f107e6009402489c902b242ec05580a5138a1aa403a8753137a04844868443086e05740a381a311de136429c858c833b0fc41f98025009227240ac90bb015602944e286a900ea1d4c4de8121121a0864266892d028e068c4774159809202ac05289c50d5201d43a989bd0242243402386cf0d9a26e44df83f7154e138c10141218092271403a8025139205644dc8121154e13244dd819d0d2a1b3440189bf125a03b427188ef06aa145c73988910a7a218c130873c833b271455384c913761b4c54e830b0dba0fcc1f890fb21761bbc4d28305096217f42f289bf156a2aa42c78353078e193a090c04902b204844dc415987de0fc429581ac824301244e28075153a0c2c01289c90dba011c1f983f107ee26fc2ee86cd0be22aa487d90bb156a26941a9821d04ba22643e1815911de0d6c1c8831b12c207dc5a392dd263e25dc02d82c90cce0cd4090415980ea2a742f88ab5043a01244e283530da60fbc02e915304be24b40fb8b050cf65362052c04902b2270c02385ed0bf2029415589be82b301244e185f9136e1064024890d0156011c2218437002e00742f682c10bf626fc477894700fe0fdc02e89b909ae26f429b851b035e365a055c0250092110c21b80ab039627240ee89bd1386178c4e082c111de056448681e50a6e146c10c89bb0bf617e44548947136e01740ce42ab855626e20acc0490156072c0ac81d6858317b44df804709be26e41fb84e7136d) (ReplayFast.packedGroup 6 0x39e10f89e681132364155821d01ce233c46c803f01121b1c56382dd060201d210ec4d70439087e4eb83f71411039e245804706320aac15784e5043e039a157c31905560d0426582af043e122c16e804700ea235415683f70e9e275a157c2ab01120fc437d90e8843f0b7403a821f11b2022436282ae86830c6424588d905560874277433591e20fdc47b431985ba0aac27084e306320d341a788fa8633022418c83350d8a235219ac2dd11b201d419a874f0bde282219ac8d9007e022456385ef14190c7e36286c913310c6635b82dd01120c6406e80db11c223ec1cb86e911ce224c3ee90528633022418c899f11f603641ca891c86330b7403a874f0632236401f808911d6104447f43198112036445e8395118d0c562078dd686170c2c36486a485df1d6403a42e9938a26fca5a898e85570aac03a42e3875a0e9c4da42bd87e60fbc31d85c885572a1c15e88cb0556234a16fc54f13850af604486bd057a234a16eca8711950af654388cb01121d4446c82af9526237a155c75911b50a5e4dd853f1391086610c895a84df1da44fe42658d7a2b1a130c3ef07e2097e294837c848f1b1c123425d8d8e2b1a123c3ef07e214bc255422d863e08a68548860844f24a48788994843b011c2f684e101cd086610c85431245086629e853f01fa253210bc0cb1c91082e1f983f106163cc2101cf89054a38c207ec3f101fa12fa0eec3ef1e963d2420d8f468093012403689c6804b01b40128a2083af15044fb41cb83ee2bc207bc50701ed071635f897c837700b49a641b185362b720d7c78d094106b622a93ec83371d241db415f877e0b12036c70b00d9054e408848c828f141ca0e41218c1e169207bc69f223103c6a298596815705142e140a588ba531a047c3ed24e1022646e806d80da01d40478089152e029417980f0814b029403680ab00ea023c0448a9715761994866835706820c9c1df92e901ee255c4b689870a32267a07bc7530da103c60118017003a008446d8753275d02960368075011e022455d8a970156080a044c0a509c601b4012808911fe03c41bb837b03ae268a078c025015601b407b808911fe02940ae8443004226d409d90d512420e1c4d188ff09aa06b2044c0f702ba03c403680ab02420e2c0448379109a22ec46490d511790486055806d01e2023c0528121037643341ab8665028e0e744c3414780da02ac04780a501e204840dd90cd06ae19941a086a9014a03c42f285ef0dd22c9c0e2889111261a0c43187dd0ca2051c4a981b11281051e51f8883062a266a090c66505920ba417982e311b6230446288c30bde1aa4839820511a903de078808f00da02ac07b81210cca2aac1c3814705d20bcc46d88c11186434c463414795560e1c33281bb0716054c123814682430294078808f00da02ac0128a1f127a04841de83e706be0d5c4ad89a30bde43441038a0c81ef03c403680ab004a011c00b80f7127a0ef40908897032e032c8f1806d01560f9c19580f1007e1114221843707e20e2c1bd870921da1932090c2f311bd03de078806d0156048407b83bf070e199444b81bb071653440a3c023002e08844918925124e089c494412180da03c40af80ab01ee43341ab83a102222b3488088be81ef0bcc45f867f265d03c6052806d0156009400e8a1b0992048436989f101e20b240a3899d06ee0e1c4d7891b15560c1427188f906aa03ac86a8937265e155432880f701324b7c15c82ed130a2554117926a828f02940a384e311f1051e05280db128904860478a16814b023c0528a1700da009404780a514360fcc35480f1024225541a986e9112243d40a386091309051e46c82e712d61464859899d06ee26ba090c06d10be03c6036802514360efc055804907ce0d841ab8aeb11f22674869896b07162b5a052c08f00da02ac0128047007e02941af82ef0cca179c16e83e7143e28544c583bd07720e6c36986a9047224f44da85f1055a1b3c4d1834922a6072a052c08f00da02ac0a381af0bba02944ab895302421aa436983bf07de0fc4866889703760d041b08357128223944a1823906061ba444882171246036c2aa880301ae252c0cd86951206054c25540a5814a275c1a988cd05e6044486681bb12c60d5c4bc8519132102962ee83bf0dba00fc0238023003a07741b084cd04ca433412482c905e60cfc07888db0d521364052820b21520e92105d0d9083a234445f8889119d07762ee81dd11f60d4413790cd03760d5c4c3899f0a3225b4101c089150d077600b801d00fe10f4354835303ba0a741178203219a0d5c10592db0596086408880c3265a091c0574219918e230c1c58a8e84170d5c475851911ce022445d420385920bcc96d88ba83bb1aa40ee82c905c623a44c1823125b507768668357037625cc47490d312ba0e2c06b89068377433419383bf25d106be0a3808f00da02ac0128075143e2ae44ad81af134606ec4c5826506c223fc86989710716075e06b8920837700940a38075011e2ae44ad81af1346287c1a986a900da02ac023822f03760d840eb83e705d214644b841d786a61b4c1de83b9127a26d426689f704ba03b49bd889c8377256c1178017003a23fc03f92db05920b2c46f89710c7a29a20d7c025011e287c354803f00da02ac222844306ae0ddc36682650e120e6c4c590fb07ce08bc19e82c900d6)) (q (ReplayFast.packedGroup 6 0x224036830105220e3c148839700e61af4222843701ce008c37d82650c920d1c2978724804701cc03a80e7015217ec2f1802281530d0c039402381ce008c1488397002e08940df80730d7a02a436d808907e60fc4302803f0d4a1c040e2886705820b8c12184cb0a5a163429e831d13c2252c16d820505a20b940ee41c5848e0a42073c29100e61b6c1ca80e7090a1c7a054c073037e137c05481c504de190c31f812684df0224012804905ce441a0e2c1c5015201cc1488445086e0e3c137421d862e106c2108dda838b01cc26f80750522012435e84e5090a2b1c16085ed041902a603984df05220cd41a280a9068e0c2a054c07309be01b436d81bf07e60fc410e83870d4a071435e80a8868f01cc36d81bf0092099416681c5024d0d160458088866b01cc26f806d052206fc04486a10d2a0c2c56380490152441c1c382e703890c2e03984e509be0a44012839501ce0b060128075037e0ab40ac8751071e219a148c075052200fc3cb821d196a0f544e14291863e01d403982910d7a0c2c36d81bf01120fcc00b83f1003a1a94563870101ce0cd41a283990bf60bac534807f09be139416040e7954a071414580e6868b01d40398335068708341a0c4d704150cd621b8017043d0c7e00b91e2852301cc36d8089063e00940249107043a0bcc148431f861601cc0df808907e60fc403680250092441c17381c5074202a436090ba861701cc044806d0ed60c060128049220e0bcc50c42dd802e10dc04b42c18582056415ec751055909be32685ed0c9503a60a791e281cf032c044843701864e5414a827901d101ce073807301120fcc1f7801d087a01d401286c5057a2a8c13781df043a0b741768a5d06be0d2c19b83bd0e3e02bc06182790b910b760398075057a2a8c137808903be0874073807515460094a2986c507e60fbc0118017071a0e2438f90be843b0c8c196821c857b039c03980250d8a10dc15e85f1272a0abe1cb80e9872a507a073c07301d2039c13040e9855e03a2155c089002e01d413782f323ce030a137c26f14350986206807481cf039c13080e883af0aac50181d712790aae15589330a7e24c2155c5430a9227b212fca0d13de152449a41db87ee2772074c0730049039e0398025037e01cc15680e7086e005c07482ab10cd03a63a7807480e70b74074807303b6182c044804904be0efc176834a85e3289463142dd80e6076c092425f80920d7c30541db87de0fc40ed825f01d201cc105c127037d076e0ed83cd00e60b7c03a41db8dba1bec166807303b6082c4ce42cd87e60fc4185420b81d201cc0df820b04ba049a105c3490f2e0b2434b832d064601cc03a82cd07ce0e3442040e980e61b7404480e90df60bbc105832d0f2e0b244ce82dd1386144c1c78ae485bb03a403983cd05de1e5c19686fb00ea1d0416f83d50b1232d2166c32d0df60fbc1f882df0e8241b42a8853d125a26ec0768e73137214a425541db80e6285a0d2c06d0112077c1df82e707160de42898897123e2aac4d988fd21aa534449d4125952e01d2074c06d143201ce36e8089007e01cc1df82f30a2601d403681a505de23f450e81db13420d5c1bb820b219a26cc37781a103be071c0e98a011276247c074812506de1b9c3fc856f0e05076e04482f3077e144c036803f05de23f41f983f1022242ec3658aee82230c4c044811100da25bc55f90d312b10696039806d01120bcc1df8513022206fc0d2896f11fa2874505835515f20fdc355889313d21f740ed90511341076e04482f308860d5c1c386cf219a077c26141a5811201cc17983bf0a26044401f81bf158e097436480e7034a0fdc19a80db063d06964c981db13c101ce01f81bf01120b7402492cd158e0974177906d0d4e1b240e880e710ce0d3c1d58073132627844bd82f112220694166896505d618fc34186510cbe278c11c8ae8859b0b34877905285e30e5c0edc4f112c901ce0df86c901120fdc18f90d101b607dc19a81db01ba0c041cb81a305e201ca18cc3ff212e5192180c91107ee245a16ec03f05ba0bbc02442dd860206fc01f89bf07ee0b744dc4301807e06fc03a86e1158e0974362812b07ee277c3ac89e685df1b1456342dd84ba0122132c03f04c906fe4ea803f05ba06fc18082ef04cb099402442ef837e0b744db89cf05de275a180c9b7139e276c3a8807485bb0abc16e41bf837e275216ec06d13b108763cb82c907cd06fe0df894905ba275c1a9807500da276410e89d10d561ba444c87c306020c6431f86830c0e197c4ed874f071a26da18cc9d7129227444b18b9912f2198c303430181120b941758979176e258a16ec949011200fc2b583f307e21b6c27285ed09960d7403688f113a2273435b89d906a203ac36c847d0d7a2b1c35289db0dde1c044d3830507660abc4db82dd05ca25e4117946b20c90b7603689d90db600fc38f806d13b21b6c01f83f307e21af43528701134e0c1437785ed13a21a0c32885e306850abe21b801705570e3c10fc38d012d06fe0df85fb13ad06fe2f3808905e200fc03689d9043a27440df89b703be0d7c56183e70d060cdc38f41bf8d5601b44ec8075049606fc04482f1007e0d3c3a786e913b6224444992cd158e218c3ee89790d9208e44c8887b20a619444b1863f0d05087601f84370d8a0af403a8ac713b61d3c4db838f2729) (ReplayFast.packedGroup 6 0x8409a80e70bf2179461880c71a4a0372063c437002e025c1428089016602ec6db802d018e41048108e611bf21852063c0c71d7e40a472c8d4b25c1039e02e8443003a10f42af8023050a1064385844507d2039c6f88de91bb6363ca248d7f289a021c95785991be5039e02e8443003a10f42af828500461064385844501ce41048108e610b3237e482140e780ba110c00e843d0abe008c20c80c7205239646a58d4d25c23afa06ecff11d4e37147f592e11c89031e6a3857900e9022e02e8443003a10f42af8437002e025c045863f016e075c7d840b78112071c106807481170174221801d087a157c03f8089017e02cc05d808b1fce3f947eb8fe31c8237040eb8461008a13dc042815d013a1dec04787cc81170174221801d087a157c03f8023011202ec05984191f62075c0ae808b206a397c80e8d591aba378c0428465193a00b43bd877d0f064ca44048773102e054c12a825107f20fec249853a8117022405d8db3086e008c20c87bb272a3cea03fc023086e005c04b805d003a4c3c26d8075071a103203bc20d0bf2103202ec05d07260b741ca805d804615ac00e84190e16022403b81d50a5a02dc27084d50992022c03a8383071e2a8c02e803f0bfa17942f782af034601fc38f8a6905ca031c4cf89b1143e261c4ab8a0913e6284418186bb0df2195423e8d2e818f43444c7874f134501fe6718527193d01de01184e300ee13542ac40778046135407c405d93d6279c3a789b8803b10dc00b807701fa049c37d80770dba0b3400e8aab018d0076093906d088600841c1813b024e01d401184c920da15ac06e807700ba1b7437d82cd08321c2c0448437002e0074010809703aa14b42c692d508521bac271812b0d2e1b1407f934b02721cec03f80e702b216a45034159a06a3c847ef8de280ff05641e7847500fe37ac351902282b3281c50b899d0b52434209cc6dd04d61cfc17b8369056504ae0448437002e032c0618155012d049e03b805d0df6005c09386bd265a1c92093c07500ee037421b801705be03f61c7809681bb037403b92cd0dba1bec16680230bfa17bc0d18075283e00fc2fc841907e60fc438d80fd1e76110c00e843d0afe15e42b98f751ec63b8432c930d2756389207ec967132e253c86989fe81bb01dc36e86fb059a008c2fe85ef034601d4a0f803f0bf21c9c20c870b0112110c1f983f1004215ac83684c90e360b741c7838303aa04ec2c684e30a7a039c06e8a9b16ee2712073cf6b15223a0a06ec47b104e20b4404883f0eb64c548688226818f2c8c1cc4077804601dc2fe85e50bde17e436e86fb059a0224175834500ea110c04687270e160e04063906d01ce0ba406e899f0eb2265a073c37f128d0376174812b08c6081c8688a10818f1bec36e803f04ba0b34393870b018e03744848917121a118c48140dd8e161c9c36e86fb059a00fc12e92cd018e03f4221802102720fcc1f8871b01ce03744c78943059e25ca073c0e70e4103f64c989b913c2118c4a540e781ba1254870898c818f278c4cd80dd123101de02e86fb004601dc35e8725072e136c270930e80ef008c21480770112022c1c6808900ba29a403a86dd0df60b3421b82df0b12162c960872506660c9436293950506285c4ce80e721a101de03a86dd0df60b34011808905920b9c3cb82df04ba138c1cb80c680bb111421b805d05921a043cb82ef0526192202ec02300ba17f42ff8077024e138c07e41278dba1bec166833a80ef008c02e85fd088a10dc2fb8649011201dc12e8323065e0a6414140fd811201d416f83bf0a250176312805d061e0bba02ec05d0dba1bec16681a30c7e039e54f8a0680bb1b7437d82cd0b02189402e871e816f10a4011407f892a29ac2bc8abc80bb113466d4023837a01cc01181bf011201fc05b858909ca135c0e484cb043a01742f681d1055a097c2a481da80bb06fc03984d70046162410e858b2542111421e820b0bbe17d43378a1b11f225544f2872b00ba40aa05bc0730d7a1b6c05b90fb0e0206fc03f80e725421bbc01181a10112049c07e820d03b2073207ec1bf043a4a84073802300e602242fd85ed0bc603f40e381d7098a0744156854302b103f607e81e509a6075a07ec1a10112070407e81c511ea27b44d589fb129e280c02e83510db203ac4188305076608c483a41c58ae6086414b875111fe27dc50a805d0629049e03981bf0112110c21e88950aca13140e3820d0bda049a03fc073002e00740e2807f0bf617d40ee834100e507760398017003a071403f85fb0112008c35e86db016e43ec38086ef0342039c03a820d039b071c20041c58236008a05bc02300e606fc044879705e202dc08d82c9007e0cbc1968445002e007421e807f0bd219bc1638c6f130906f603980a90d7a008c0df8089088a10f4563832d065e00fc3cb82f1058a0b2405b88a90bd20afc33940e780e602a435e8023037e022400b801d03a607340ea807501ce17d42f6807f041a0bc456340e780ea008c04481d5037a07340e9807301521af40df8443002e007421e80e700fe0bc45638565043a075c262812782b20af443340e780ea01cc35e81bf088610f42fd820d158e0cb49608561098a049a054c0490886008c04481d3086e077c29b81d900e60fbc1f8806d01521b0c255806d075102a648f8073134209dc489402380e6))) (q (q (ReplayFast.packedGroup 6 0x209441486b10b42093c12b86d710261dcc971806101d6382c04292c5011e025c154847f02050566164841f197632f407a8e16825300ac0228459083e0fb4779860f08964e1c6338827104a20a41278257040a07e436b910d20d6204c3b9862f25c601840758e0b010a4b14931808f001e025c154847f0252151437981d50a05031e063922d02b1031e0ac80c71de1057e0158827104a20a4404877307f60fe403181fd1501031e00b812b0d020a4c229812700563ba422c841f0146057c59091bd0c32353c36287170b3a16c459780c708ea07640d7841f07f62084403824b03a2479433681d283b3524c70a40c7852646f42ce861916421a0420f80a3104e076440483fb018d057e09582930d02049c0158ee908b2107c0d181dd03be11d422580170ad60a4c3408453008a116420f80a3197e3c3c0f6859d160247641fd8821027a0544403822b049639bc835906910263cb4217907125c628e40ae829d095a504c2b1815f05ed07b665f80a32072192407b944283bf0214015804508b2107c1f68827104a20a4404906b1026025c3b9907124c64ff4971806304720ed407686d704ae0c843f7883b10da077c32987e708fe151425a41df9e1e220c1fd41dd883e385c707844b008a00ac0fb841f104e20a435188090ee6208c1fd8063040a081c5cd41d5810a00ac22c841f07da209c412906b102641c493193fd25c64e1c1538653055203b412b87eb240a07520edc0850056011422c841f07da209c412882920d6204c3b9907124c64ff4971806304720ed407682570f6a1fbc3d3886d0ba2164c3f592f509fa05da0ecc017008a107c412882923ca07443b9843f08da19a437d80630496074a063ccb1018e383a0acc1591dd1075e1498c8a83a7426c17b415983a605620eac7b509fa4e2a0e9d1cd1de1068e09580a981523bca093c1a3024d0746022906b10264c8c7f093fc839b028c07341cb98ce08e420f9387258e0d445264127824e114c09582c91dd23b64146803b211e1e7405a8e6f010e072c70780290192011420f83ed111a319c9c392c7104e08c41a8800f04b616543b187be8397049c0958ed9051a00ec3ce8e6f1dd207060168087007607020e4c28d057202d42388a28838f03b40bb87a7106e12d20e2c459083e50448ac930d18ce4e1c2c786b7105208c43b9929906a206ea09cd14523e504ae7728ee9027204ac91693e7038a4e9476e41c5838a032c986882520d621e20e2cee7083e00b4065938702ea382a095c12b1dc906f627585f909d904ae09593e71dd106be78585731e2104ae09c8ee9037a32a476d803b053206bc3ce8ef7025639bc04381c1819206fe0228459083e0fb444693872822209c125859d251906f67748139239a04ac20f8459111a319c4138625008a0fb49c3824b04a206f40df803b05321e747378087053200ec2de822503da032400741bf98ce173420f8459111a209440992e3008a20a43b9806101d64e1c12c8251105a220436b8c9b1dba03f4a089159095e1adc17d85ad1dc621748c182a3218d06f631281a51dba4dc478741a5a822525c8ac41399dd204e4774815903474fac76c41599dda107c4468153904e20245358ee6827715e47c9413980564e1c12a8ee4824b00b40924127824e04ae0168ee6824f3b9c7748eed024b116420f8111892a456207ec459083e4c34a08915918ce209441486b70b1e08c440987730b5a5254a1f81bb10ba03ac11440f9802e18642388451165a459a073c017007a2f0422782b908e2039c22440f58086117c0158a3081cf113c01e84230b6621fc382920881bb1e1c23b40c7816a1c4a05bc59d0fa102a60328ee8812f0c1c1848760811b1b3c1ac408b8e1e022c245808d0c6610b4218847910e2147a046c87510ee422c416842b0a3d022e9aa91470832167413a846681133f440658e4480ff005c1e494ac80ef107c83e404995fe41c2023c60f000a18c200bc017008d00760259478802f005c00e804880eb15b4944407388b24b6493d841680db00b410a405d904a4c32012c02d22b1008e7c68d0d1f850086025854a803b01b400e80170042287426d80170151008600e86e300e6008c2fe80210bde0d9400b8959141652d44d04021803a129437180170886008421b8537070e268401183f307e201d455d90bb0221008e37180770043007426b84d500e500761e68017011200741df802500ba008401181a5069601b44b7835712ea2baa03bc0170249008e02e8017004a0492010c05d002e022417682e105ce008c03680211439017600b801d00da017403b84e7015101de4f488fd01b616ac4d0405d80da27a41df8089220e144c0e9820111f9009600e80170112110c04682f300da00942f685f901e900960368017088a10dc0398a1d0bfa17bc32686830cce0082011c089088a10dc17982e70c9500864ac89e9131225bc0e586ad168d007601280178046007402e801700ee01d200bc38f0042017400e8437002e01d410f820c8043008c2fc80230042017400e8075081a10a41554021804600842688017086e025c02e807f003a017404480210046133c0e3826080ff0e340f240218046022402e801d004201fc0eb402180ba00740118089004201fe0e380b70bf20982010c31f01160174221801d087a157c03f8023011202ec05f80b3086e005c04b84190e16) (ReplayFast.packedGroup 6 0xb161028f98856700d471280b1009e34647ac844f084e45249aa82afa29a01ec2f085f1098e29cc52d840f14cd096e01a80a31ad2398c058804f1a32401c227842722924d549b2914d00f611bc2f884d9208215d45364257818e096c157825701320acc6d782c5058f2b540a780c321390b16025827b1b0d0ace025936a84af031c157825b08b20fb413b82571b5e0acca378d9b058a0b1c6ba8ad51add0b1e0328dac858b031c2bd9375104e44341438def244d0b0615c81ae85671164063857b08f2209c6dd884501460aca15fc6d70db2104a159c14518aa108ca5d9355242e36da12bc0c7055e09dc6dc4169911a107c02594910056021422c83ed104a20a48358813012e1dcc838938f02d24ff497193070dae08e412b87ef10da20f425a868f08fe4d642e840e58566107c07242bd821211a2159c04b25550abe0638c4f1b69096e0638a7504b50ab60328df6855701947e3410f88360114016929527fa018c08783fa8553012c2258825258a41ac0e5926284b7031c79e825b104e20249f88fba854f411c0328e628547185c2e84297a6d20fec03b90a30edd0a0e065841b1b4a3d3453b8e24838f032c7318ac11c85012602492410506071a148c41b25ca00cca074283818e473413eca751b5e09de20f804525562b6a0e3c0492482071a10cc46d043209da13ac2930345071e0e391cd1f31071e0e380c6838b00b40e2425d808a106c955424780ca3ef20edcf771e9a049c7124049848e012406381db04b9097e91e9237095a122c080924883b7097c2bd80a3085219ec30c80f3006a11548b7845907da0a6c8f191b9164204f40a785b90b621c6413a8085009609dc13e920109ee076a13ed1cb1d6509de236930b210a074213ac57b08b20fb4700808709fa1ae49cd426f82124a5212ed1cd04de3e148e68f37239a09746d7426f9b9a3f3c7ac841f00ee1dcc4148467201509ae26c84c714b1097656d927d00ed0126123825d018e012412f857b22de4dd47cf425fa2de3e62024d16f104a3e647c2906b22de093c02492771c5901260248e5284bb091c06391cd1f3215ec12e8adb26ea374a12ed1cd1f0a3cdc414877300ee36ba123c0c7048e0974135825f04b503ce238930b01e509ae214867b014629d430c841b19c603cc712804b29223dd42368261a3ca0172079c035016203ca12ec247018e098412e42658afe3e4a130d30d04bf00cc22a841b104e20241fd859d053646e212eca751b4a00b408492950afe3de212dd43125b1091e0638a75048e3ef47c581271c66093e01a8c4c848f031c53a81c68487021c93c41c7a61a20a43b9841b27d236d207dc60f0096021422c83ed089605649628a65104e2094154808f20d6204c27c9263038e105200bc01701f508a600b94ac80e3005c03841e9802e07a2113c01723fd089600b8d4e843f005c800421d802e44a210cc0170df9083600b92bc83bb005c84041d1802e11220e6cf2f1e5504ce413930c818f04cc22980c7039a056c8b94153a60a475a099c0c70266173c0a941339dd2031c0a9909103ba073414d81d102650566632844a82670564772412788be049a063c0c7017a0732063cee50266031c0618035274a47dc87c820c842b0a94962420d9dd23bc476c8ac11dcd081e4058a36826704cc77242058836116478141df806650420ecc41b152104ce06380c3026605640a981dd1dd207467768ef1089e0744737814f0ace0a1422f91490b3a2cc477a41d18146419c0ef41598266056477481dd089e0744737814f0ace0a143ba820683a307440ee84fd010a076477941d1818e32e47098f291e4e074422793f3229208147704133a2de00d48f1814f1cde021c09e829b08aa031c0ac8eed09fa04cc7828e111e36117c1058579268904ce27e808707da1164106841b1e2204cc33d86b908f1083622c847708b213f404388271dce082e24a83eb108a20243f5852522c6183493641df994e52ec77741539dda077477481df08be054c23b42079de63bc46508046840b1674100c287008d07b624a852083bf106c77341d1a88a074478a41dd818e382a0edcab30ef501d60b9807483b322943bd808f1de10566063815883a33c2470981271e510566a228e0b1de63b9c7748ee5024f2a3445240c7818e535c0ac81cd08e249740e88127009e416c0518ca72989056609381d102b2073477490f9213a4244779814f07da0a1401e844f1cde3bb497c859d084a101a0e8c1590c4a032c77341cd818e364a0acc127018e364c8e48ef08257125459e4127818e02c46c9410384fa4cc207cc0170c3211540f4867b08e2353c07c8b010bae30844258854818f04ac08181d11dd2049c0638159245a19fc20f8e0b039a3b9a0e8c12b0206031c0938ee902b207420e9c02b008a0fb40ec41d183a2074c70541d9904a025c41281db10261b5c9fe41d38ca2107c77681d32576076477741d3810a00ac02283ed104a025c0e941d9883e028c3c48cc12975074e65281da83a319fc328841f1c1607347848caf1956076c3c48f10839b4fc4525822b1ddd056609581030cfe031c0938ee9057205640e681af8dbe48ca0d1d24d002211c405a867f0e26024c21d930a82b33b9c0158459083e16a4a084129851e4cb2081c0c7024e00ac0958ee9008a116420f83ed034604a40ac844b1bf220749c38c67104e)) (q (ReplayFast.packedGroup 6 0x51b47ad40c58046011c28a8459018e106c0628085009652440c6860f024e112c80f8827104a4434047906b102645f49c7933708fe12d441c88350f92206437982890c650636102841b009652447be85850062106c22c930d22b22094245906b253a45f474540ff8062012c20d91fb02121dc43b79327269e20248519314818b106c31280c50c1e112c80f8827221a1e6c40480ff05a635c498a80350916449c6fd920d04ce389a07fc41b249d03163128f431582085ca588dbb205e38e2011c047018e03fc011818d03be0a440258459083e00ac91891fb02121dc43b991ab00d220a40ae847b034e0b740a880c508d215ac285913f201903160a885050b0a4a74062813485bb48b475a41dfa45a3d720c6c0ff018e3d040c681df04cb02f497841df84ae00cc20d804b292237c42c294a708364a2496c8161104e077c6c8418d818e03fc0c68f410066049c20d804b29223fc42c2826508364a2496c8161104e3aa40efc809156106367c0825f0afe413207bc41b08b22cf4986818d21462092011c04701fe0b7401180f724823c3207bc0c7245a02dc04c8aff20e202968358825014a3e8205bd22d1f3d008e06380b70096028c20d9491004606342ce924105261a04a3d86470e3a03dc6db4023818e02dc0ef81271f26049c20d804b292211642bf9289167a058424580231d1a054490d41df816e077c12fc41b00965244019928925b201cc0b28827104a2024835881307f20fec83893370b46033611c88612196174205bd22d1e6e012c22984590146106ca4880cd24821a046d3803104be03dc05b9410819b106c025949105be049c0668f4e85bf03347be42dd81fe031c12b91cd083e012c8fd87731052119c7d042d380ca032a148ce7921f23e72103cd19040d03fe07f829105550ab69168e50855748b47ce42a38066106c02291fb02121dc494a88090aea4da48558e68852303fc71b82ab0195081e15680ca83bf15fc7e4418d88b2106c0ef40cd88360334103818c82c7114c282846f03a103fe0b180ff018e0b4c149924105460b741488065245a35da148c2910dca374a16ec293083e011416e806523f61dcc4148467239a395216ec2dd245a394a16ec453016a1b9404a900f02a21eb475b42a3a482106c01982a305ba01946bf943d0d021674a2342dda48236ea151c2a300ca0b742bf85751cd50b76019826e85a703fc06382d305ba0b7a170d22d1b7d0b7e8e68daf049e38b216ec0ff018e0b740d942d385a60b762bf85751f890b4e20f804504ae0974159d1cd1f090a8ea55802b04dd0a466c190f91ca5097e38e90ac81ef161428284532262074407b91e884bb4cfc9dc425784ba22320b1c0c701fe48b479b81630367106c96c882710120636391829b23ee056c01394ae82c715fc2ba8f7e81ff1614066c4530e46056c2d74049805a09ba010c25f0041011e024804681234bcc912916b097a033407f408b8f5e20ac9404047818e095c02382b30122058c0d9818d089e45242139355052215ec56a814f0ace0a140458f928523122c2ce857b08b20a420c6c18d146a3a340c6857b050e022c74e41b3831a028c73d81b315aa3cd20d9c04b24ee51e46648f4329763cfa0b1c0910566011c12b81b302c509ae0a793cc8367113c063857b08b2109c8a4826b26aa06cc1518ad51c550a8e245859d0af60a4623c8287104e05149f141b3884e4d5424584590af611e4413884528ee37f20b1c0c70af609ac70d40918566031c023825701220a440b182a3036607c47c241b3818e06cc04842918096031c2bd803508b2028c93b847928f22094835926320e2057414e816305460a447cd814f0dfe297c6778f9f06e2006400f80cd22d617649794291818e06ce025827b1d1d058e53a8f36812302440d9816283e302f40f841b383660a440d98e2c852340bc7c241b38b520a420b1ca750263387c8178f468123058c1438ac1026238b42bd845908f220bc3d8882d0fae00d4058814500f210d40a780908263058c5608131025e3a3a098cac1050e15ec22c8479105e1ec441687d7104e1e6c42283ed028a06cc27e91ad048651dc88e81310a4645043088613091e125c5da87f51a7e1ff20d9ceb31c0211bc03cc0350162013c89e913b053a057416980790365058e70d8d191e6d04be1f684590af611e441384f7105e1ec4412881f0f360504a468163025e51cc2e342cd9bf6346473f42b3808e095c06382b3059a028c16e418d8af64c040c6917d246a51da16ec57b08b24e6c59c8827104a2114835926302ba113c213914926aa122c74c81450a4213d40a78135026e342c06783730b7d0b36063804705660b7416641f1851e053c0f842dd85463e7216dc1b9020252e2151c45927362094835938f20e2204c0259479010a15ec1f6841b052200cc0399427266e168c04b86d70472218483c883909f621a4151928685a329d480942cd94ea3d72159c04704ae0acc063857b1c6e09ae2139355089e452401a80b1009e453403d85e104d50ace1598256858b00d47288d3b26cd0ace7ce8d191c6d096e7148d191eb9011e12b80c704b63eec1598f3d0146113c8a4859d008e28d47c5404780960a1ca3c8cfb1a023ee402394bb1f790ace7dd82c51e790abe7cc8a551f79096e12b80c70566096c2279149084e4d5471980350162013c157425b84b6) (q (ReplayFast.packedGroup 6 0x4dd4412882f20d61ec4838829d14ea04bc13c8aff051a02f493a82f5027a0f3416d412f989e36ba085c0ff14ea3e7a07fc0e51f7a3e6407f8279009651e422c841b024e4c349628827105a2094417829d101220fc83588130f624e3c99b853b0caa3e2c14680bd24ea0bd409e83cd28623efc0dc875f262a042c73940ff9f3202946da40e59c6629d4716406f829e0a54037403784f24554684401d8092008c9f5803701ca031c0978a75201a007472840e5806e031c07290411cc6439480340e5818e426414c91f301fe16f405e813d04f245547de80e51c9a40140258575285e1cc2072c41b1c66012ca4881271fd500de0728037018e116409782d1027229d4728804b24ee3f4c8e581f11d6904e653a8dd0825f031c84c80ff017a04bc53a8aff1c5a49dc838906b104a17147c9412f8b7a11542bd845907da29d47298aff20e21dec0cb91bf1d6d00de7dd80c70146426407f80bd1f7a00dc2bf8e671f26049c80540379f320a642de8037007609e48aa91dd03e6176c11191f308364b644138809262a122c21484890c0e0e5436d86eb23d206b2072c0c7008a4dac20f805b018e03fc0728e6281ff426409c80c28093008c07f80c7009206349f5862504ee04bc169948b1b5d04be0d282530c4a032c7ea8dd3025e02c414a8eb7029e01ba0d2d00f27de37ca0c6d3eb0092031c0c681a5040e522c6e841a5a132077c05880fc831b09dc063410f805a107c22c938704620692024d3eb00921894063810f05a63e62087c1f7208640242ba93ef01964b646f682c9018b209c412810f10510126063804927d6063484c80b11b6901269f581f7009215d40629004809301247cc418d831a401a087c80910261dcc08740ff8046031c07f81b3089e08b4104824700ca094e8178dba848f116431280cb08de0fb4123946f049a490c6d7424d8146362c64984b2848f11bc0518dd31a7a12ca104c22d0366113c07f820900ca40bc6f642098c4a11bc05180cb041108b602281b301fe031c9b5844f048e18940658f98836703fc06393eb0c4a06cc23780a3189e082411680b1273108b622c83ed1ba651bc8df8d8a8367032c9b6908e81ff03fc0d942099b9a34c425941b3818e06cc2bf857b27d6402a0d9c1b308de4fac05181df1a7612cc6e841dfa13202c46d741b3818e01149ad4197908a47cc09e824309fa1834291870b0359063604c82a7019503fe9f7853d03ee031c06280fd94ea36d2023c33d066e065c8994023808e00cc011404d816e032a019c0fd0146031c019804d01f248b4063804b28f23e6a07ec0c70066028c02680fd01f2116491680ff031a0a442ba922d08f2209c3cd920d0511063669a8e4f291e373a07fd3e70056063407f828f034503fe07f8e4e831b3f4407fc57504dd03e62c28453041a187c2368505226203e207ec18d009b081420d804d0096524479f841b0a0a11b42c29363104a50d2026c2050836194407e8f3f0aea228c413882510521e6c40488130ee60134164810f01fe40bc70d40ff9ae249349068d5b1b0903f622980a30a0a083423685852262187c07cc62121c6099a026c6250196386a019c0c70066013415586190cf6510404c80f3a3ee00d4061881a809b194402680f301ee097a079c04b083652447bd850508da16149b1882525b215fc7c1404d8096106ca488651009a03cc12f857f044a03bc6fa40f3844a012c20d949101de369a026c65101fd00ce0518033009a03cc1568e7908e243e421482c481e7028c91680b71aee03be01a91f6809b00cc02680ef29a60ab2077c619052619f49d9404d818e03f401982ab008a107c06380a3044a48b405b8e4f1c7a15d412e4033818e03f4051841b04ae013401980ef1c6e34646dc40ef88a608941498275248246e4a428d7e809b03f407980cb1b0201342bf8e6c809b00d40658c7f18fa391c019841b08a64b64413882d105220bc3cd88090fae20fc3d883f907f6122c35b84910b46099c734804d01de483470381510a161e7429c82850e1639b41ea875d05b21ca4126825320ed03ce05186190cf608940d9857f0aea03e421480f31cd503e61128c6b01f235fa0b4c045083605a40ef877123f5077e019880926d20fec0d8c48b0b3a06c20b4c0cb054503f6051922d01fa077c70f8cd301f103f691680a301fa05a401a91f704b505a66d48d7118a203e207ec41b08b20114024857523f604243b8876f0ee64c9c404881310524da420b8415093241543ec822d10b903767a082251e7d031601680fd270d02de30c867b01f211c498540a5824e183c22c841b089620b44408657203e00b4a0382a88047008c02380c5245a031c06e80b702d202948be4169816e06340b48daf041202f49c18e8e841314547c2860f009602141f68287054a22942a392610cb61dec3c082090b42169c0fe86d5221a023c3eb800f29521bdca068309090106369168f3681bb031c05b860f189e0374916845907da0634166946d1c5a028c0328d1728c63f42166c035059a38f470080bd24b10b3603292511d3d063617080651aed037606380b7031a116414382cd007a4f14251840b0832167406e42cd818e313c7168453042e36ba148ce2d02a2114c8ab8dae8513114c7008d8b042f056c8ab41a7810e37f20c6c60f0c4a11641f680a3245a387c6698c4f1b3e494421482cd1fb6) (ReplayFast.packedGroup 6 0x184c308853b0ba221943f9836c80e7473411b4037803a01d4693818d038201cc74a80bf235e04f401d82b1051a11641f68087006e183c2258827104a01a4a1d8031019250440df859d04e64d2c8aa831301be04048758d7d017237a201bc087017e0ac4146803b08b200c40649411037e167401b824c80e706340e080bf235e349c03a81c700e63a520e3c04b017e46bc158828d00764b140528273053a0bd41ee83e5039e36d4680918e80e7012c042813d08b20fb401880c902764c34962941122b2209441482332146204c944807310d64cda0e0c18d1a4e01d474a810b0382049c7c541c183ee18940e08d231a3e04bca1682528383116401880c90096021c1f681c0831b349c03a818d040a3a120c6cd2700ea0fd41f681c705921e5c11c825d0c1e112c80f818d104a50ec05c8f7484bb071c1648797040a38947bb8ce3030509366348ded030635f211cc0751a4e071c11c80a5203e076a11cc0751a4e071c1648239040a501c670812e847301d469381c7040a076e0418da4838f189406581db0472071c71241db8c4a032c328901f03b508e602584590062032404383ed02ee2b040e0d30d258a50448ac8827104a0a7c2cf90a3001e41ac40992890f1e475c99b883d26ad05de1028f4c82a7498c838853b266e0ed411c80ed02ee4ab43d3407580ea349c0a993d71f75054e6938fbb00ea349c0a99099016607047528e05024e4dc476a41c1853207020a9cd271f7601d469384e9213101d60a98e9500ea09340a98f3c849b0fb4043804503b3057c9864133805a01141f683fb0266003c0fe8f8b0ef209320e1c0c9005a04ec115817326d203640e1415384ba01d603a8d27010636d209dc04b02a501d622c8075027650dc05d8c6d1fd904ee6c48dc30276076203ac07515be032a03ac45900ea097c130828304d237f2141c0bb052109a608d80bb0b120a248a8426184d235f212fc25f1a4e0a5c7dd425f824e097c6f68deb0c3211b433d826080eb01d41418d7f1cd20a5e05d8c6c85070a0c0bc8e0485070a0c05d8d05052331b473142839afa15b40ec407580ea3a5c03a82830176046c4858455208207648a8856b0513057488d42839bd2512c0ec4075851201d40b98283251211542b99048851308ac5358e948507012c0b991d725121dec3cd94a123ea04f4064888680bb4ccc835805c84fb049c048426f87ea0b240f98d870096049c6dd930d104a41ac409926323ae4cdc0ae8db7095a45e207bcd731b3636b46c381271b7608946db80f702e64a2211bc01d046e2b7c00e4237846e09bc6bb8e3d27ce387a137c459024a09a60958d70846f068411b41d58dae075211bc25f1e6e36bc7c28ae1046d097e22c825d0256366a12ec45904b700b40884257849a4b6203cd15704d204f4142807884a7032c1fa8dc31afa049c0d18dec849b00b45238296848f3204226856b03d6078c1de8429022509162bc9014846f08c499a85791f4108c604281d31e6d08b604281d31e81088e7238d8100ee38a2104c6251f0a032c71542079aee2b046b841f39ae6032c6d741df8836107c6e641cb85063d620dcd10d2346466c11b413988da04e20d9ce3d203e38720d2c56b22fd065e1578f3c831b393480f8e24825f00b4022841f08b211dc962941122b2072c41290a32511043e20f8fef1cca29dc80440ff883e112c412906b22e202947e740fd83aa112a067c41f0896209483588a51ca2049473140c595c238b2048c02d18ce4e1c12a810e80df106c20f8d768093032c097401d804600740cb80c700920244037408b8dfe297c1b9808a812309e49f9804b04f615ec01d8459014611e4a3c882520d6204c8389263053a0574062841b1d1e33bc7cd8511029e04dc09a83710032007c2ec8090818b012ca3c827927e616d40519337095a29d47478cef1f3611b42888295029e15a409b81350e0e022e067946723b901be9f5806f0af6116423c406f809620a43b98d3301fa36ba024c19708b2031c051804900de02f4847843b086a49d409e8271051a15ec01d867f031a0bfc98583cd018a43ac22b81010832022c0dc40c580360144122822080df4fac07f81f70ca20b242bd8e2d1ae603149724049a7d6031c0cb8049034a106c78b857b08b201bc23c41a5832e031c02481a508b24a0453a806f9f0a209c422857b08b20fb4037814109fa090c291862b1c5a01e641787b1105a1f5c238807880df38b402d8471049a02c403741a5832e09f40634197818e065c9f581a5035b106c7cc41a58076028c0d28279035a19fc05e818d211e0adc21a843b261610a404041ad809652443288459258a11dc4138825101241ac4098f8b1f324e3c99b853b053e00c498a91a1282106960d182c9009607dc7cc8cff19f636d401694312512072c96241a38ca23e647c58a771b69065e9f580490146065c07f8e32832f3e64085c625019638ca024d3eb018e0124085937114ea3e720c6c279051a19fc05e82f882174fac08541398a1e18840e8410ba6e219440fb947f0096401c20d933500e6209c412880920d641c411c8031262a359c1fd4049a7d6042c06380a300924dc453a8e5082174fac051937101ca03fe14681a281cb032c7ce404980924dc47314049a7d64dc48038d6900924db414687128093032c803401d8046012400e80c727d6039407f857b0216))))) (q (q (q (ReplayFast.packedGroup 6 0x7c03b8cd71b5901de0268077018b05dc7e7407780ee003c7a38d9d14d605e49018f4f086a10e451c4077840a3e1200fc00f0096085403b801f19ae36ea00fc0770096013410a801f20122b047bb4077801e01dc66b804d1b6a003c0a48567050a335c01e844f08b211dc41381b91b7901de22c8477104a41ac931815d001e01dc0d180350176463400c8a2e80ef013400fc45908ee2094409853b0b9641ac931815d104e202402592c5053a003c00f8a6b1e6d007e66f8149158236bc6778035240602ec21c918d02f604dc00c801f06e245ac1249454809b013406280cf00ee47347c740778342003c09191cd0096021410a8f81208e01dc0e9876f25760356835881302a5033e0628459019e03547e9825b1fd9035606a8f8a819f0314026809901be033c7c080dd2025037e062805b01be049c57082371eb1037e06f80c4809b013406291cd1f76194422681a1045a4aec0c6404d818a194406f80c5009a3f4c0928fec809b0314328804b010a003c22c83ed08aa089c06a8feb1f9e3d34016815f045611d49b483fb009a04ca06fc0df01aa3e7406e8f4081bf3e6479e80dd809602141f680dc81ab016c11b40c5801e031466b91cd1b71031606284551f3a116423b8827101229ac7dd40c5801e480c22c80c50062456424a8db4818b374411b8dcc80eb495c011400f80ea003c0118487006d023e2eb861f0b35013685180d50ede06ea007c04d1d1a01d4007805d8342008a022c453211e02f4786400f806e031c2438037245a013400782090089003e01b80c7009a003c047805d21ee3e3202ec04b23ae41ac412888c801f012c0648045010e013422c83ed011e00a402e80c51a2a34447ea8477270e0aa4413800f03f207f440e40c580ba023c022804d014a3e4202ec037274a023c01b80c702ae01343cb804508a63e1402e82051e9e333c8a540918c3e1272047c037018e45d40268dac80eb4e9401b4045806e01140d08061a74a008a022c037245a031c022803702ae45d4026845303ee32cc8f98dc7038a3f4a022c0c7010e013401b848700c2018c01b9175009a114c1f6872305362b7c6ba8e3d1c3a01145908e4902be112a030c04b006e45d4043804d08b20fb403040638e66391a030cf851b5a3cd40af8476809b00dc9d28023006e48b422c804d08ee20a43b9803722ea0184047804500ea00ec89a802900c63a3c6fe8045012101d6022845908ee20a43b986250592037c065802d00ea018c048c21502e90186026808f27ce0182047c04d0c4a00dc8ba826f1b5d013601b808f009a0fd416e803702ae0244026c08f006e45d4164804d1b223ad4065827d1c0d0136062803702ae47cc047844d01ca39ec01b80770ee620a41648e8f0896013474d40e5818a00dc0ab91f3011e00a407293e51bf50396042804507da3a3c73d812701bb057c12b40c5806e023c8ba8d868123159c8c286430b16155a047c037245a00dc0ab808f23e63e7401b8157011e47cc01d913522ea09bc0488fc7024e38da048c6510121023e164808f01ca023c043803722ea3e74018826f1e82095406287791c6d031602283ed02be095c71b408f95be00dc8ba808f039e386a047c08f006e45d40628f43024e3cda062c0eb1f3e03146d7408f806e45d4328808f1ae60244716408f844a023c6cd8f3703860372047c02f08b203ac7cd808f1b5d03ae025808705920fb40ec80f6811f0954a644037803a00dc0df8037007a4e14039825d006d018601480450192021c22c83ed111a209c412882918ce003c409877325c60184075808e84bb3e2c6da93e7046b4fac79e423381664262047c595046a021c1f68aad0f1e20e443685d10c1e023c0be8501096900de01b8f9900e70074119807304a300f49c24233803a00dc7478073046600dc05f8107010636bc1f6825105920fb479b8f9d19da33a40ac80f484a30b243cb8f9d19de38b40ac81831f3d08ce0398805003901ce0398037003a08cc9f58f84846708cc9f58e8e847302cc0834233846650b49f58238849b05542e9423983ee0324043845907da36bc7ce8045005222340ac8827270e319c121800f04a2164c3c7886d0ba108ce84c80bb016647346d78e2d26e2011410a8f9e83e715ec0634073806e007403981f3046608e40df801c847302ec74f814308520554516423383423e141198e7d1d52362411c84dd1bfd08e66478ce5010a03ec75581d329764aec753423384660fb40a18ce508464d542458a5709ba31d47228e47297605647244233a0ce0fb46728f8f1f1a339c0ac94bb1f2107ce0398037056504160aa91e280eb37ec9f38d6e80e701cc00e8037020a01d40df81f309ba386a0f9c4dd039f4f9c6b9407580ea3cdc22c847710521dcc03b81f2838f4f9c6bb410580e600dc8e6801d046e01d642d8e2c80e7007401b807500e6041405d849b1d1d041606f8d87009608541f6802927ce320c6438c89190a3a2c74494bb111a3a1c9629389258e319c41284f711660a7c1508259020a070630888ec81bf362c9f38e7e80e701d401b807322de3a3a03ac07501bd06fe05d849a80eb4734833804b042a06fc025821508b20fb403a41bf889a3f1c0c6cfc11a1652ea06fc01d006e063401a80bb27ea037a0c6c23701bf012c10a845907da3e7403ac477258a209c412829f05421e6c1218813223a) (ReplayFast.packedGroup 6 0x68429e8020803f19fc15c81af0305007625384f2801f007400f802300760a343ce800f083e106c02240238046007c243801c803f0074024801f0836107c6d78419278a007200fc01d08b2003c0a88037004a00cc00f803522ea494472480cf1c7a013403191f300450136225860f00dd007e00e800f02a2007c8f980d5004a00dc715401f804a00dc00f8063003a4e940198025006e003c02e80c7030e06cc724401f809a007403a801e806700740248025006e007400781510a16114c22c803300c218948f9822703d238747228d751c7a05a47c98e0d0ae6162c23a8533104e122c53c40618066009400e800f02a2114c03080c700ba22b45348f8480c300dc012801d001e0544285845308b2061c71e858b0a66122c9894025803a0094024d17500c10096067801d001e0544229802523e622b404e80c70092030a04ec01d08a6003c0a880cf006e142c22c81870b160312012c00f004a02740114025819e003c01280d5830e008a067c01d274a007403a801d21f2007a062c53309164c4c7164025806e007400781510a16114c012848b0a66162c0114025804a39441118031236d009622c80c5040e009470f4033819e4fac019801c819f00749ef800e813b0074039c58b273d01be413803122b24434a514037806e01369d2801c806f007400781510a1611640258477104a41ac04e815d026a004c56981370046114c2c583810a6d007e00e800f02a2142c84e918901850076039804d006e01bc00f801d029247cc7dd407380de007c00e942d083244e40ef404d803e00dc026801d017e05248d7404d803a0134037810b003e50b4026806f0c4a032c1fa825301fe068c087404d803a00dc0c3806f003e01349f58e4c809b00dc037804d19ae3e62026c06f009a373407f81a3201101be00e801f285a01bc026801f003a02fc8d781491e2e003a037c01d019e013400f80d500e6107c20d806f04663742039c0d5019e013400f8073030e05248f98e51024a360206ac04d1e2e007c039814923e60684067804d1f1e048c025821501be3e72067c01d019e013478b40cf809a01cc0c380cf08b211dc413880914d638b2067c18708b2012c96280cf286e2bfa067c04b258a048c0d0865101aa033c413880914d63e1206ac04b010a11641f682a1053e11dc41388251052202483588130ee629ac04e853b266e36bc6768ce901da00a406a930701ba2992052c0bd211d013600f91390832013200fc0a501ca06b400f40e5803a06fc052821b003d029600f801d0836107c052825101c9029607580a5003e007420d84191e2e00d48738e2c81d7007c00e80eb014a106c20c80bb02aa046c517925f233e08fc028828119d633bc19f817f07b63a3c0f590670b123e6a075c0a51e2e007a052c01d037e007c00e841f014a13746b940a5803e106443f841f014a16ec6dc40a5803e106443f859d083e02946d683ed1b36361c6298c55050e4be48338dbb297636da052c01f083221fc00e81490ace0a142ce841f08b22cc46de404da7d6007e00f800f003a061c71980a501d6013400f801d0106003c0a491f1017e061c07a8e511b0229ac408880b0eee20a4a0092d9257604042b5857901ed03d610280f481ef078c0c08e6a81eb003c0c38e2c81d7013400f800f003a061c0a480a501ea00d495280bb01d63944535880b1052046c12392d881d7003c00e818701d6003c00e8187158238b207ac0a5001e00740c3804d003e03d411b8e51239e088a07ac0c501d7081471e40c59582071a052c00f003a061c026801f08b250dc70f4077829202fc84e404d803e00740078cd7030e35cc00781870292427405f8e1b27ce38aa00fc01d001e052400f91f1009a01dc7dd800f029202fc84e91f108b202947ce812b0189029609281a11a723d748098d3701f901de0078149003e47c40268fbb0ca201340078149003e47c405f909d0342048c03b80df014903160418da8814b003c0a480bf213a47c40418dd080ef049432881a1010a11647ae81d3048a11d2026c077009a007c0078149017e42740cb4077809a003c00f81a1024601dc05280eb203e0312052c01f009a01dc0d080fb1b5501de0078149017e42740d0812300ee03d405280c481eb003c0a480bf213a068407d81a1010a074c3c4901680ef01dc05280de80ef03ec7af404d801e052400f80bf213a013403b86510342003c09180c501d7003c0a480bf213a03960418dae818b4fc4403822b01a901de025808508b20fb401580771f32057c9f884751012069203bc651034202140e9888c809b003c0a4801f017e427402681db001e052400f80bf213a013432881a10246037c0a480bf213a020c6cf404d85923cf43288f37198e330c471401f809a06840078123003e01dc07280c501d603fc7f740eb81f63f5406fca6b02f2035440340c5818a19440d0808501be19446668ccb025e3d1a072c077003e013400781490ace0a1407280eb1fde37bc40e40eb8342012c04283ed01d600ac07a844b104a319c04b81d481eb068404280de81d703ec7a840e580ee007c32880e51a46347c07a8f4c81cb19440d080851e6a037e0e980cf8f123e4a03bc01f009a068403b93e7019e3cf206ec2590381033e00781490ace0a1401e844f111a209c9f381b91e8901de0258215111a4f9c02d86250396349c118401f801e)) (q (ReplayFast.packedGroup 6 0x6be21081aa82f305fc00780b501ce1e5c6a4828f030a4094016842108ba112c0c188290b3a1dcc15a8178830b003c812800f0842407c7b14179a3c249a20acc17f016a039c2108797030e02e40d7810707c605e40ac81851dad05661f58159203e3a1a0d7c421030e003c1f58fb91d7a021c27f91db1f7905fe0bf8112835702ac063417f81ce03de07b81b882db0424036411188ba0442073c0e702be050691681b8806714440c0803281cf070c0b4815f01ce050414786e48283117412880c72736209c422800f03e605041638e030dda51da0a0c251018e49fc00782c71d21039e09b815f02821e5c15c867f035e039a0a0c15f04a205020a9ccf5297505060a0815324fe031a0a9ce390f2e031c3d682771cb231eca5d414195aa003c748412d87da3e5208dd22b221e496a05dc0c9006213f40a080b722c605b40d590a6811b16a41ff808d101e10c431a408da5d60ffa01fc08d007e109405d887f0be243fa071c1531f9900fe01f81c3007e3e2204dc15f1f2d00fe8ba803e80a3032404380e3025a07ec04d8766807f216c028815f017600d4028803f0042115404982850226117c00781d3017628bc9ff925e807f01440dc8051007e044e0078e2e807f014422f9437011a02ec01a803f083205fc0aa9173086a10ec544811307b60ccc08d925f03c2179c879921c82ff1a0c046405190b60a5c7cb8faf039a023401f8fb70d0602ec92f8a2f00a209b408d8429233e50b401a8155275245cc1428495086a10ec5449297038e05fc0f581e10ad616240ae87ab0395074e1528faa839f116420d93f927e1073605d803502aa45d481a8d5f116a046c51784290032014c0288113038e05fc0f581e11d9615ac0ae87aa811b02ec0aa81070236497c5138a3301ae0364527808d14c1072e7648eaf1d0616a416a41c787c20f6c19f41a587da06920e2c4fd09ee3afa0e1c00f1f0d07066bc88471c4106fe307831880b30cc41978059043906e60078fa4836b16a48b140dd87d603748b841b387d6037411d41ad8ef602820d2c0dd1149068e0078fa8833b29040fa80708333131430041978b3a0a1c9a8418da4b603763c18126819f0a4c3919441288e4e940ad80cf01ba3dba0c5c46b245d060e016941882f705040f6922123a5051e0638f1e81ab114406a872302b60a6c2208147043e191a0bbc0b514d905d60078fa682d3003c6d8415f801e3e520a9c00f1f95044601684210221052e0108137801e3eaa07ac0f5026e1d643a88c46826f03d4604874d180d018e0318f8682673eb40078fb6821f12ec087412f8b1a29b2037c44700dd043e237810e806f143c01b4125865e049202ec45900b904ae0428b1e82431b5c0904127810a1f1a092c339147900869b8802082473e8c2bc85732041043e0c487fa8217031c789409d813a042c08794b71e3d027604e8ec11e45043e2bb856f1e39042e2bf8f2f0ae63c9207acc3d18721d3c602409da8560732010c021013903b6067837501bb033c19283b9218a0e8a067c3a1073e0d5c86240218c32037407a8625089a0a6c01084550c3211b40e8850d0cf64c2c0674021853611540768021021652846ec8ddb09ee322c8dc8b211b921674385868c82170a6c22a80210056042c810902708b615cc64591b91fea1674188410b853611540108c8b237216747d387911f2903fe0848043251503f60c5873b0ac503ee84885670292030a07bc421148e29aa07ac0211e7103b6127809d004238bc312844d01da115433d861908da4c2c0e8850d0536033a076c03523ee0a5c063867b004201842c6942b03322dac0b0816b1d7d03ae22f8fd914fa3a8206fc145244502de8b1884903d902760108fa280bb116c22f8e58809b15bc27b92e6809305cc8d640218042003c02482c90f2e09d47184021809611540248293163a19f48de86c505921e5c30c85b10432075c920800f28822014010805d1ff9008622a804905262c7433e91bd0d8a0b243cb86190b6208643859241001e008409e8a6f004e013420e80b7248a125478f869d1e4501366ef81451b29008622a804905262c7433e91bd0d8a0b243cb86190b6208640078021083a00b405b9245009a027205bcf1d057a40ca010c049052649040078ddf1b2a37842b8816b08ca13dc02592010efe213c2a687270ef60214024867d07da18645598021086a10642cc4049a6e202dc02440cf827243b48dc40b7819e003c7188cf7016d033e0078f89019e026406f815100e60396061936e81bf0184067c22501de4f740078fb1001e3e5c025800f019e475c3be87731e76003c83f8db281bb19ec06ac29b276503160b5819c80df10fc428867480c7003c7c44049801e3ebc02480c500de194400780631a3a346c4718dc080c74dc400780d500c636ca06ac00f1e75031602482970189033e0078e92818b01840078eeb0096119400791cb1d25027624a867b258646e4385859d0d1101d61ea857d036901260078faf26e201d4024806f801e01ba024c00f0092390471180631af5012656f83f5001e02746d98063083a012204ec00f1dbe49146d14075801e093c718406fa39a3e5a031c41d239e41fa030c03501d101766e58f07290e3ffa026c4f71e3d01267e68fdf1df50116114818e806f162439b91b48067052c1b98136804b28ec931402385921e5c05c40218096) (ReplayFast.packedGroup 6 0xc020937d104e1e6c0239251241a3ab2023c0291c5901060148ff68013001401d800100a600a400180890aea00240208d19039e38fa020c4530052000c10b8e3c801300a400181311a323872000c03b0082014c2ba816b28f24df40048001104e209441787b9101241ac3d89319038601e40b68287008d014e0378002808f16a4109821107fe0b3c06d81b6808300140ba403b8076000c81781128077001400180bd006a09fc0ba803b018e51e402090ae802f007c17f4005800a005c03c80cb0386003c0dc80471c5e000c13c803f018e15ec00780a308be2a149cd8825105e41ac3d880531d2233d47d5814f052a16d404a808b114e05740a2921280a7000c01f80c708be4e6c412906b105a220454280850af6003c1f59219113e420c92d84f50e4e01040ae88a700ba10d412040478196044c001803f018e003c22f939b104e20240da8f38802f001400182c9205e1e9401a80bd00fa09c4847828d086a10e4041940b1a12045c08f80190036014c0f88221008e01ac17a801700fe090203ec0df000602f401a902f000a09fc0418429018e01f402080e103e602ac2d480e7083607c407b8e03028a13f405b40f7808209ec74840e78006020c0f980c721122034405908b1052494ca2c81f101cd02ae001902f0156106c710827b03e23a02070c003017a00d413f842900fa010404180c701c203dc20d8fa481ef000c844880720d607c4001902f1c66117c00792831d79039e844880b1052000c8178e0308b204bc70440e1801e3d8a05dc4950175037e00180bd006a40bc014827f01be003c72580830852031c03e804104f607c475640df800a003c0148ff48077020c00140058076028c07c8004817314142c291310939001605c8137274a01e4001814d050a114c0ad91570386003c2c282670b5e122c38581bf295233540028e2081af00a47c240b984ca000a03dc453211d01e6014815e80d301e49be402980f6000c0a0919d091600a400780df1f4d00a6001800f00d200fc0518153005101ee001806900df00fc0634069946a000a014c00321f2003c01480690006113c05893991e7101a601481f70006013c01c842704d602c48a6887f26aa01ec26f84d9022e09b40ce40298372000c8b7802900bf031c01dc003010600fa014c00f1f56003c014857b000600ec7ee8e5b26ea0a94413882d104a01a43eb906b24b6420c0208001000e0514212919d0916038408081a9225e092c16b403b801e00a42bd803b1c7e113c007800327e645240cb8e2080bb46fc748403b8af64dd422e88a1089e003c00193f3229216749a882850ace053c07582871d0100a609b845d0af611e4413910d001e000c05e9091050a113c8a4859d244e3ea200fc3df28e1000e0b4803b005202e4007805d245a108c9f5887f26aa167424580f702da044c001847926fe048c813400380de007c073804304aa0a1c007882710521ee43b9800300be035c9118fa481ef003c00f80e700de40847b28287166240b2014c03b0172007c073800f00de48b421193eb10fe4d542ce848b09ba042c7d3937d104e20a43dc877301be00a47b1828704aa0844084800900bd02e601d80f701724fac09b842310fe167400f80e7001e01bc7178cf104023ce207bc01f001e3e54916801f001e3e5421193eb10fe167426e80b9001e03dc0f98fa481ef007c073800f00de05b414393511f5502e605c80f7003e003c7ca800f003e039c037803d08464fac02c887f2976167463d8d4919b2117c1438b311aa103de00f800f01ee13747ca40f7803e003c05181531f2901be007806f1f5102e6916803a80df007c8e6815e80db02cc254403b82be007e0078db1003e02e400f8a4726d2122c021845f084200ec088806d08ee0404412906b2646418c14e815d01ee055c2c581e5253a4b5c107918702961424283909b00de19e42f181bd0bca223a0a5c45f084211dc412906b1f864ccc74d4111803e291c9b4848b0b0e03de07b801f803e052c16480cb022500ee007803b1b61025600c8041240e297a01dc45d02961084016801f08960b2441380cb22b24434245817914d2060c0888453007605449fd80950e16024e14294a88077007c164814b02f229a406581830222114c3078421005a11748ac848b0896209c886882518c20fac0c7803b01260a14319870b1bfa05f49148e34831f007c164814b0196060c0078c610381060e16480cb001e318472d4179884200b422e915909160b240658c6102f2044499c84f50a160fac0d391da82f30b240658e368297003c6d8814b02f200b4210845d030606c48ac4179831e031c007842102f1063e0a5801f15be003c6308e2e822331840888e32830b08f40c7412f8afe11ca00fc1c3003e534c097417f8dbe1a4c34c86db0b92180a0b6c00f1e7103160628eee82b3114c0ab92be825f044c073801f090e02e60b680c6803f039c21081b903561e5c073817f003e06e405c8187001e07140d191f1027a3e9c210856d25cd02e6210812f017206aa097c0b5032611bc0078d4920460a4c52880111a0e49a41ef868127b1007e0bf80e70f2e05640dc801f03e6061405a867f025d06160078421116e031c0bcc0ab1f490566073817f02b205e40d7818524de053c0e3800f08420fac307844b104a40840be8ebc838f3b5482187ad1e5105e60ac80e702f2))) (q (q (ReplayFast.packedGroup 6 0x47340d4408d8136007c070408180860a9432d40758292448c9fb405b82924bbc9fb404ba17229aa01cc3eb024d00be00480aa805b00fc0a54025828e05440b380a28013008400481a8803f00fc34d80c0801300bc01c8009007a007c2c4803f005a02649168059297607040e1807d28ae03240a184fd02ba009201cc009089e00f400f8423245a1014203848b0b3a05542b382850072037a017c00904a2007a016c009003e00b4236830d0302144489994ba805b00840d4801f005e00fc0168009013203ec142842326aa21fc245859d0073035c16a8132805f007c03b8008805b002400f93df01bd007e00f800900b6007c0048039005e00b4004803d009500be04c802f058e0022017c01f001200bc01cc1bd02a500be0178009007200b4025c04b08ca020403a91cb022102068e581c280eb0024a52801e805f007c004844f026206e4017405b835e32d4a5d402d8012007c01681c1031e52ea017c4250072077420281392475007e016802f018e016c004807503aa03fc00f407580b6002404c82c6805f00b40048099005e05f403c8095058e419c075402f805a00ba00fc0830306007c07b402f8012467424580c701be035c8c8804b01b500b69168008802f1e540d540098042026c0d48009002e0204236858900ea036c0d0841d14d6201c40992ed095a119415f88110eee20343c5802d008602141f5809720d241ac24a853d26c6498c83881bb260e023484984f502e205bc117810d0192050c308802f0f6e07bc8dd4075812201f40de80750105024620e858908da00b406f85050b0e4d8c7f9408181b614f43288081018d0236931907123fa1f8c9834081883a11940168109296646ac3b8876f02ca2024835881307f60fe483892ed0fe2167c066400981ae002400b90b901be1254535880d21162b8c0994009802e020406d80d7083a00b415e80c7011a048c2c58008811b1074232802d01924ccc0b9813b0ef6464c8d54009883a119401683eb0086021494e800909161c2c1fc880f100e204443b906b1026025c3bb809f0fe24bb4983829f059612bc31981210c6d020606d801700c6035c20e802d057a121c06340758b12114c0ab809103bd005e070809b002e02040d4803f018e01d403180df092a05140148287011a1c3c0994075814a036406d8063144601d409fc04b08ca037c045d1cb024501d614a846d013246fc0a7843b151209e42da808b02ba498c3bf87af01be051403a813281df021427e81610865036606d804b01be035c24a9190810306a49d28080814b00fc0634081807e020405280c68103114c23685050b0a077c13381392262187c04040a581b6018c02580d702d648043bd877f101204cc3d7947310a603641ff8028810306e4871401f819204fc09d4017802e02f401a82c90f2e19fc13f8429298205fc04082b7003e0bf200bc2c90f2e02f405284350876005a05dd163101a422c24a80bb24aa03ba00bc2710cfe34249858016818b072c06241e1859200fc07041df88a608320edd17501c1076628581d083af4e9403540178516005a0eac17d0f0a03e20d9c4f7036502860e280a0808f229402341cb82c2072a028c2430ef64a0a017c02f00a105ee27e817a81ab46c406a410f8a1a043a092c32702490076211801c825711ac09541cf87d611ac042860f039d074e8b880e0839f1fb41ff41cd8056010c12a91de839705ac07c41c781c21e140914001800250ca0e2c0010405070e0008c96838300046aa41bd8002350a0dcc00119ed06de0008d62836b00046b041b18002355a0d7c001196d06ae0008582835300047d941a7800240ea0d1c0011e4106760008fe8832f00047f1418f8002354a0c1c001206505f60008de082f300047fe417580023ffa0b6c0011e0d05a60008d2c82bf00048014151800240f20a5c0011bc905060009036826f000477d4131800233e2097c0011d5d048e0008e92823f0004765411980023b32089c0011d0504460008c9481f3000476440f780023b1a077c0011d9d03ae0008d8c81d3000475d40e780023a8a070c0011b65037e0008fae81b700047d140d780023ec2063c0011dd502de0008e30815700047da40a38002406a04ac0011bad02260008f608107000480c407f80023f5a03ec0011a8901e60008dde80df00046ca406b80023d5a034c0011ed9017e0008f4a80bb00047b940538002368a01dc0011dbd00a60008f3a801f00047b8400580023372001c02d22e21dec40480dd09ea492a000c003000200d462681130052001402f800f000200840019025006a2a140748ec2800b001402f800f08be00040018061007611e4412906b008f496c0b08e90807700a4a18805e800b017c0028029001e0004001806101d500a600080ef0005001600192410003003c7d48003007600fc0028001018e05d49be8827108a003c03c81191f4900069d280008013114c83740018002002401480790006003c68c80471c4216a4143845b1cae2cc472e4047800a000c00080791a32003c72c40418b520a1c30791808053000401d800301ae346471540098002001401d800308a6014c004800f008e00a468c8e2e8053003c014800300823fec725857500d1011e002803b0002014c004800f0006011c68c805d26fa209c886922b1c41017600180050076000402980471a3238d2023c00f0052) (ReplayFast.packedGroup 6 0x1e0708001000e013c058824f001e34640a7809b084a127c9f5940323a2453413681f5022e0344038401fa7d6026a007c001279a45cc04d84551a310026000809b0012012a006c3d50265001e00080070013093c68c4007a33a026a000c001016d001608c806501d1000e90681228003000406f8003000a14142c2815b227e026a001c02f000a001c0198003274a099c24581bf0111000e003802f006600142c28453001210740ad80028013001c019802f000a1614229815b274a099c2d7848b114a1c2c0df877b00a64434049814c800f001c002c00501ad001e0318041274a00cc006800f000e16a404d4007801a002406d80410a0a1614017803300a601ac0188007083a007c43994a9050a056401d93252462122c94e8112803f036c20e804100621dcc40594b307f2298c01d400f801a002406d80410a0a16140178033001e014c0358031000e1074981400f801a01042c28453005e056c13385af09161c2c04d80330c1e0ffc40788770c5d00369168040801300d40948040800f114c385815b0a6d00160208007018e003401a8033001202640b593a5025200bc0e2801f0f022204031800502360172006c0e1000e031c004800d01b50026916809a800f003c0208007090e48b40714007801e01040ed8043000e00cc00483eb0092067493980e6805b183c055400f800e00cc0048001059200fc007814100f203dc27f80dd008d003e0198007001e48b40f08a49005a4e94089402d8066292427f80dd03ad003e01980090592001c016811900864ccc3bd877d221a20243b993a5001e0a1c9dc859108324f140af4007801200e4024803f00c604cc00384530b164a7c24580ab007e001c019860f0e5606fc04093a500a5001e01980090002001a024c487008100e600080390266012407193df032d01260008039007e00cc0048049000f050403c860f000d01269ef809a808f00cc000807902f2292411a4039890e01dc0bc4033806600e40d440418002037a01cc00101be056c22a81f700721c8c14d80730b1614dc28480ed284900e6063803901320684079403981320b243cb86810252004c0ad872325260a4c22a80d5019e504c19e83370d32428405c819e806700a400093a501bd007e04c846b01410036018841d0579002e421886f299e100c57140078e560202002c60f23050006000801f100a001a000c1a9005e0214307800b001a0004002803300d2481424a884315c60172019c005012200040178495039d001600280068003001c00f800100ee026a000c00b000e00bc002800101ae049c3d080490245003600f8007017e041a005c01f000e09440194007818e0034017800b000e017a005c041001600e40e34041801600e4075812f248a03a201cc00b028a003400f802f08d602f451a805f0c1e00cc077812f085209fc05d859d0b5229c4089403387d604b2006c00b018a0004017846b001a39bc8d6879f0f421dfc019906300dd00ce00f802f248228d40d1803902d9003600580c50002007c017800d01f246b43cf87a10efe062c0be9241146a069c01c8174801b002c00f8571001a28d40918a530135003607f80e08017031c00f81f100b2038407f80d6800f001c005846b001a001e27e860f08d6014409380070f42522200fc01f005e018c1528041008e00cc737805f23da051a019c047003e00bc03182a50066047c00291ed034d00ce0238063005e0a9401980d723da048a023c041003e018c04c8047035200fc04c845505361d14082807501f6009c048803f005e01843bd81d280c300bc23580851012018401480e1013609540219171039a0fac8b1877d01a61d940ff939c80c3082c04d4047808e068a020c01f0132068402081a9008f053c03080e48083007c02f81a1005e018c062925b0ef61e6c00f805f0342031400091a70245007e031807f011a031c031807f012a0104045802f050e183c152846b003e016402385b7025d016602c802e8083010401740958116018c03f8091050e00bc23580850fd204ac43792270b3a10a443f809a8117018c03f808d005e292430782a508d6002404c806f0186007c0a2808b01d502360178a4903c101fe014806300fe00fc12680050122023404d409189ee035a046c02f01ba0382045c14f145501fe063807f00c60514045802f054a002404c82c3011a13dc0b5818d0246053c482408d811a02440a781228123174c04d408d805e01a402c81128117031c03f802f00c606cc01780d700b2048a03fc06309fa00bc0d2808a803f01fc00f400d801a46a2045c02f0c1e11ac08580ef00ff002c8e5404b8096038202cc0db028a053c03f81f115aa0164070407f80be18940048099058607143418afa80bf00cc0d4405b8076042c09b907f02d900ce017846b000a031c01991c926de03840a7804301150166922809a80670014063802f08d6145404c80330186038402191cb02462b54025c09b248a036a019c061027e036a00fc161048606b2002c01f00c616240048033024600142c484950062050c06480bf02aa0f8c0f381eb02ba04043cc4033817e06040a4879300b6491c521401f859200fc004800501c202ac8b8877b1012012a002c09b011a09449f58091005e00140448a4900fd001600f8091005e00f4227809900b20254002805f034a16cc27e80330225025652480628123)) (q (ReplayFast.packedGroup 5 0xf9400a4009800600149c2800500260004008924d007a008c81780e10352216406b81230052036c04d841d004a21f2002c001001e006c05a82c90f2e40bc070801700f650140e4801d013602a4002800902f5005e0d48001002e0062012c3eb005a50e200bc001002e003c00d80b505921e5c011902f01c20ae482b924d20b6009402a833f28360f2c17e86710bc2172c2f5887f0136036c230841d26c2205440490890051005e06b800f801e005a002c00100460012007c001016a11bc092801b05921e5c0078193067e0ae400080b502050096194920e804700040c3800129a60004011819120ae005a011c0210002163404e8176804319fc00bc0ab002e000200ec001028201940414015800202d4847828d086a02b400a401b800201f403282c103690066055801780ca036a00ac26305fd004e0008013031211bc00a80230166015c8ae9420802b004c011801500061a0a00ac0150046018a00ad13701c208e400a82550b1246d422381891486515c01181b908de01b40018011019641740354015802606242c48563097a005c09e801500320ccc00d84d109a603c200dc13d0312162405981e28033008c0598018802b06242c49457004606e489b846f299a005408e835f1651005e0c485890ac612f4a2b8023226e06e423781a10a7a005ca66801506ce0d7c07a8132802f2d5c5c58ad91726006c5c8801d002e0e0c5bd401d8ea20e3c5bf401b8e92066c98d81aa8033004c0c4846f00ae1a2a00ac185067d004e0dc858900321cdc0c4945700360054087801280330624a2b801b002a46d4287850d00270064009401b804222dc065809a802b22dc01080cb013606242c49457006e043c0dc85bf0312043c01b81b90b12515ca3a86590576045400a846f084616cc00e84090872290c2eb85612552066200ac58928ae00542df808f0039006602a8011003206242c4945708de047400d81b90089006e2c4873b01fa290c26886608027006c00885bf1782413c00e400f832a513a005c4f726b2002a004c0250ae202a2001d1cd001200bc30e800108aa142438b816329a60a6c10b932d10364e940ad947d0026009c0078539091616740008adf0136038485c809b07fa201c40890690eee035c001805a805f000422a800905364cb440d93a502b61c8c009802f087e11048e0800f01d900be004829b265a0044009800108aa534c391815b274a206c8d8802f03b23c649cf929106e2186c391803307461b3c018831a80670d2c018c32b21c500be391802f0c7200c41d0839f0d9e0d5c18d403187820dd41e180ae805f1c8c076400980022b7c06f8009018d003e0e880a70269) (q (ReplayFast.packedGroup 3 0x2ca3087d50ee6019c20c84070b3a002401440138212001a008c005003d0036006800a801f00140d4800b050e007c014400984aa0a1c00482d880031374000400580020014065400b800a018a004c02b0fa61f543dc93e0800b001401080030352002401480db000a003c000801301ae1184011812309fe021c1f6902f01c200ac05a860f0266002c04d85a9083a4ec2005c01301ae113c84f84230016037a004c00500120082007c67f0155002611c8000800b000400182c90f2e40bc07080b5000a004c004807b235e501409e800f00fa06dc0d88169083a01340e0400f800202d48478435024a0a34056911f0652) (ReplayFast.packedGroup 1 0xc002809b000e000406340078352001404d844f007a001c005800f001a04cc0088013001209540144009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31978 : (runProg 6 (evenMask 217) (s31978,get4 s31978 0) p31978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h52 h56 h70 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s31978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7745 u104 104),(R u1 Z3 1)⟩,⟨Z892,Z4668,Z892,Z892⟩,⟨Z1755,Z5695,Z1755,Z1755⟩,⟨(R u116 Z2694 116),Z7058,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z192,Z3824,Z192,Z192⟩,⟨(R u116 Z1035 116),Z4911,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u57 Z2083 57),Z6160,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2898 116),(R Z7311 u99 99),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,⟨Z1254,Z5114,Z1254,Z1254⟩,⟨(R u37 Z2294 37),(R (R Z6428 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),Z7431,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z754,Z4400,Z754,Z754⟩,⟨(R u94 Z1535 94),Z5381,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2458 u44 44),Z6745,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3388,Z7564,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R Z7782 u99 99),(R u65 Z32 65)⟩,⟨Z930,Z4732,Z930,Z930⟩,⟨Z1831,Z5796,Z1831,Z1831⟩,⟨(R u101 Z2740 101),(R Z7086 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3868,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1156,Z4994,Z1156,Z1156⟩,⟨Z2148,(R (R Z6297 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R Z7334 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4188,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1377 27),Z5154,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z6470,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u94 Z3203 94),(R Z7465 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z777,Z4464,Z777,Z777⟩,⟨(R u94 Z1551 94),Z5452,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2548,(R Z6797 u99 99),Z2548,Z2548⟩,⟨Z3449,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7834,Z88⟩,⟨(R u91 Z971 91),(R Z4782 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z5860,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2795,(R Z7110 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z396,(R Z3988 u8 8),Z396,Z396⟩,⟨(R Z1196 u85 85),(R Z5069 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2250 108),(R Z6348 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2975 121),(R Z7367 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z675,Z4260,Z675,Z675⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨Z2389,(R Z6568 u128 128),Z2389,Z2389⟩,⟨(R Z3260 u128 128),(R (R Z7498 u21 21) u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z808,Z4536,Z808,Z808⟩,⟨(R u91 Z1590 91),Z5493,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),(R Z6821 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3510,(R (R Z7624 u21 21) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3780,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1014 u52 52),(R (R Z4872 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1969 37),(R Z5994 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2838,Z7158,Z2838,Z2838⟩⟩,⟨⟨(R u10 Z481 10),Z4052,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨(R u108 Z2266 108),Z6379,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7405,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,Z4328,Z726,Z726⟩,⟨(R u91 Z1426 91),Z5221,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,(R Z6624 u104 104),Z2430,Z2430⟩,⟨Z3317,(R (R Z7531 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z824,Z4600,Z824,Z824⟩,⟨(R u94 Z1644 94),(R Z5562 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2677 116),(R Z6858 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3568,(R (R Z7659 u99 99) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7757,(R u1 Z10 1)⟩,⟨Z899,Z4684,Z899,Z899⟩,⟨Z1762,(R Z5749 u56 56),Z1762,Z1762⟩,⟨(R u116 Z2698 116),(R Z7067 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u70 Z285 70),Z3837,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R (R (R Z1116 u6 6) u21 21) u30 30),Z4918,(R (R (R Z1116 u6 6) u21 21) u30 30),(R (R (R Z1116 u6 6) u21 21) u30 30)⟩,⟨Z2112,Z6240,Z2112,Z2112⟩,⟨(R u57 Z2923 57),Z7317,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4140,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5124,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z6439 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z7447,Z3155,Z3155⟩⟩,⟨⟨Z759,Z4416,Z759,Z759⟩,⟨(R u94 Z1539 94),Z5397,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u108 Z2468 108),Z6767,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3415,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3691,(R Z7788 u99 99),(R u10 (R u1 Z37 1) 10)⟩,⟨Z934,(R Z4753 u8 8),Z934,Z934⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5812 u56 56),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2760,Z7092,Z2760,Z2760⟩⟩,⟨⟨(R Z348 u69 69),Z3877,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1168,Z4999,Z1168,Z1168⟩,⟨Z2160,Z6304,Z2160,Z2160⟩,⟨(R u57 Z2947 57),Z7340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,Z4204,Z631,Z631⟩,⟨(R u91 Z1381 91),Z5159,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R Z6536 u99 99),Z2367,Z2367⟩,⟨Z3214,Z7477,Z3214,Z3214⟩⟩,⟨⟨Z783,Z4480,Z783,Z783⟩,⟨(R u27 Z1558 27),Z5472,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,⟨Z3465,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R Z7841 u128 128),(R u1 Z100 1)⟩,⟨Z985,(R Z4804 u8 8),Z985,Z985⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5907,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2802,Z7116,Z2802,Z2802⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4004 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1201,Z5074,Z1201,Z1201⟩,⟨(R u108 Z2254 108),(R (R Z6352 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2979 121),(R Z7372 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u70 Z699 70),Z4276,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1398 27),(R Z5183 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R Z6580 u99 99),Z2401,Z2401⟩,⟨Z3267,(R Z7503 u99 99),Z3267,Z3267⟩⟩,⟨⟨Z812,Z4552,Z812,Z812⟩,⟨(R u91 Z1597 91),(R Z5499 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R Z6839 u99 99),Z2592,Z2592⟩,⟨Z3531,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3789,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1021,(R Z4882 u8 8),Z1021,Z1021⟩,⟨(R u37 Z1973 37),Z6008,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,Z7164,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),Z4068,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z5100,Z1242,Z1242⟩,⟨(R u108 Z2270 108),(R (R Z6409 u21 21) u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7414 u21 21) u85 85) u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z732,Z4348,Z732,Z732⟩,⟨Z1446,Z5283,Z1446,Z1446⟩,⟨Z2434,Z6664,Z2434,Z2434⟩,⟨Z3337,(R (R Z7538 u99 99) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z828,Z4616,Z828,Z828⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨(R u116 Z2682 116),Z6869,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3575,(R Z7665 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7762 u128 128),(R u65 Z19 65)⟩,⟨Z906,Z4700,Z906,Z906⟩,⟨Z1775,Z5773,Z1775,Z1775⟩,⟨(R u37 Z2706 37),(R Z7073 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z3858,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u94 Z1136 94),Z4927,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u10 Z2126 10),Z6254,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2929 57),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4156,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5130,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),Z6453,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3180 u30 30),(R Z7452 u128 128),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z765,Z4432,Z765,Z765⟩,⟨(R u94 Z1543 94),(R Z5413 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u57 Z2493 57),Z6776,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3432,(R (R Z7576 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3708,(R (R Z7795 u99 99) u128 128),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u27 Z945 27),(R Z4761 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z5829,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7099 u21 21) u85 85) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z380 70),Z3882,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1180,(R Z5025 u56 56),Z1180,Z1180⟩,⟨Z2185,Z6312,Z2185,Z2185⟩,⟨(R u57 Z2951 57),Z7356,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z643,Z4224,Z643,Z643⟩,⟨(R u91 Z1385 91),Z5164,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,Z6548,Z2376,Z2376⟩,⟨Z3233,(R Z7487 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z796,Z4504,Z796,Z796⟩,⟨(R u27 Z1565 27),Z5479,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2568 116),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3475,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R Z4837 u8 8),Z995,Z995⟩,⟨(R u101 Z1939 101),Z5976,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z7134,Z2806,Z2806⟩⟩,⟨⟨(R Z455 u74 74),(R Z4020 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1212,Z5080,Z1212,Z1212⟩,⟨(R u108 Z2258 108),Z6362,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2998,Z7383,Z2998,Z2998⟩⟩,⟨⟨(R u70 Z706 70),Z4292,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1402 27),(R Z5189 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R (R Z6600 u99 99) u128 128),Z2414,Z2414⟩,⟨Z3274,Z7510,Z3274,Z3274⟩⟩,⟨⟨Z816,Z4568,Z816,Z816⟩,⟨Z1615,Z5509,Z1615,Z1615⟩,⟨(R Z2616 u52 52),Z6845,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3545,Z7647,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z181,Z3811,Z181,Z181⟩,⟨Z1027,(R Z4888 u8 8),Z1027,Z1027⟩,⟨(R u101 Z2000 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2854,Z7295,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z544 91),Z4084,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1246,Z5106,Z1246,Z1246⟩,⟨(R u108 Z2274 108),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3106 57),(R (R Z7420 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z738,Z4368,Z738,Z738⟩,⟨(R u94 Z1476 94),Z5321,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2439,Z6734,Z2439,Z2439⟩,⟨Z3352,(R Z7544 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z859 65),(R Z4636 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5591,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2686 116),Z6875,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3589,Z7679,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R (R Z7770 u99 99) u104 104),(R u65 Z25 65)⟩,⟨Z918,(R Z4716 u56 56),Z918,Z918⟩,⟨Z1818,(R Z5785 u56 56),Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R Z7081 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R u70 Z1140 70),Z4979,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u10 Z2137 10),Z6276,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2936 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z608,Z4172,Z608,Z608⟩,⟨(R u94 Z1351 94),Z5135,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2342,(R Z6458 u99 99),Z2342,Z2342⟩,⟨(R u94 Z3193 94),(R Z7459 u99 99),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z772,Z4448,Z772,Z772⟩,⟨(R u94 Z1547 94),Z5424,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2523 121),(R Z6792 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3441,(R (R Z7591 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R (R Z7807 u104 104) u128 128),(R u65 Z65 65)⟩,⟨(R u27 Z954 27),(R Z4769 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R Z5847 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2781,(R (R Z7105 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨Z387,Z3930,Z387,Z387⟩,⟨Z1184,Z5061,Z1184,Z1184⟩,⟨(R Z2195 u44 44),Z6325,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2955 57),(R Z7361 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4244,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1390 91),Z5171,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,Z6559,Z2380,Z2380⟩,⟨Z3252,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3252,Z3252⟩⟩,⟨⟨(R Z803 u8 8),Z4520,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),Z5488,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2578 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3489,(R (R Z7618 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3763,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1006,(R Z4861 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1959 37),Z5989,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2829 u56 56),(R Z7140 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4036 u8 8) u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z6368 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7398 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4308,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1422 91),Z5214,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2424,(R Z6617 u104 104),Z2424,Z2424⟩,⟨Z3283,Z7525,Z3283,Z3283⟩⟩,⟨⟨Z820,Z4584,Z820,Z820⟩,⟨(R u94 Z1634 94),Z5549,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2627 116),(R Z6850 u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3551,(R Z7654 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z188,Z3817,Z188,Z188⟩,⟨(R u116 Z1031 116),Z4905,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6134 u99 99),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2858,(R Z7306 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),(R Z4108 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1250,Z5110,Z1250,Z1250⟩,⟨(R u37 Z2281 37),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3118 57),(R Z7425 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4384,Z749,Z749⟩,⟨(R u94 Z1528 94),Z5357,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2449,(R Z6739 u99 99),Z2449,Z2449⟩,⟨Z3382,(R Z7556 u128 128),Z3382,Z3382⟩⟩,⟨⟨Z884,Z4652,Z884,Z884⟩,⟨(R Z1734 u38 38),Z5596,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2690 116),(R Z6882 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3595,(R Z7738 u99 99),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7746 u104 104),(R u1 Z6 1)⟩,⟨Z894,Z4672,Z894,Z894⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,⟨(R u116 Z2695 116),(R Z7059 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z193,Z3830,Z193,Z193⟩,⟨Z1036,Z4913,Z1036,Z1036⟩,⟨(R u121 Z2096 121),Z6237,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7312 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z566 10),Z4128,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5115,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,(R (R Z6430 u21 21) u85 85),Z2299,Z2299⟩,⟨(R u121 Z3142 121),Z7432,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z755,Z4404,Z755,Z755⟩,⟨(R u94 Z1536 94),Z5383,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2460 u44 44),Z6746,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3390,(R Z7565 u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R Z7784 u99 99),(R u65 Z33 65)⟩,⟨Z931,(R Z4735 u8 8),Z931,Z931⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5800,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2748 u85 85),(R Z7087 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨Z1157,Z4995,Z1157,Z1157⟩,⟨(R u108 Z2154 108),(R (R Z6298 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2943 121),(R Z7335 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨(R u91 Z1378 91),Z5155,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),Z6471,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3204 94),(R (R Z7467 u104 104) u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z778,Z4468,Z778,Z778⟩,⟨(R u94 Z1552 94),Z5453,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2551,(R Z6798 u104 104),Z2551,Z2551⟩,⟨Z3456,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,Z7835,(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R Z4783 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z5861,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,Z7112,Z2797,Z2797⟩⟩,⟨⟨(R Z404 u104 104),(R Z3992 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2251 108),(R (R Z6349 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2976 121),(R Z7368 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4264,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),Z5180,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R (R Z6570 u99 99) u104 104),Z2392,Z2392⟩,⟨(R Z3262 u128 128),(R (R Z7499 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,(R Z4540 u56 56),Z809,Z809⟩,⟨(R u91 Z1591 91),Z5496,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),Z6823,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3512,(R (R Z7625 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3784,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1016,(R Z4874 u8 8),Z1016,Z1016⟩,⟨(R u37 Z1970 37),(R Z5998 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,Z7160,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z484 10),Z4056,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1236,Z5093,Z1236,Z1236⟩,⟨(R u108 Z2267 108),Z6380,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3052,(R Z7410 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z728,Z4332,Z728,Z728⟩,⟨(R u91 Z1427 91),(R Z5231 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,(R (R Z6628 u104 104) u128 128),Z2431,Z2431⟩,⟨Z3319,(R Z7533 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z825,Z4604,Z825,Z825⟩,⟨(R u94 Z1646 94),Z5566,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2678 116),(R Z6860 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3570,(R Z7661 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7758 u128 128),(R u1 Z11 1)⟩,⟨Z901,Z4688,Z901,Z901⟩,⟨Z1763,Z5760,Z1763,Z1763⟩,⟨(R u116 Z2699 116),(R (R Z7069 u21 21) u85 85),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u70 Z287 70),Z3839,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u94 Z1132 94),Z4919,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2117,(R (R Z6242 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u57 Z2924 57),Z7318,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4144,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5125,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6440 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z7448,Z3158,Z3158⟩⟩,⟨⟨Z760,Z4420,Z760,Z760⟩,⟨(R u94 Z1540 94),(R Z5399 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u108 Z2474 108),Z6769,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3417,(R (R Z7572 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R Z7789 u99 99),(R u1 Z38 1)⟩,⟨Z935,(R Z4754 u8 8),Z935,Z935⟩,⟨(R u37 Z1879 37),Z5814,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2762,(R (R Z7095 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R Z349 u69 69),Z3879,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1169 u21 21),Z5000,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2168 u74 74),Z6309,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2948 57),Z7341,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z634,Z4208,Z634,Z634⟩,⟨(R u91 Z1382 91),(R Z5161 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R Z6538 u104 104),Z2368,Z2368⟩,⟨Z3219,(R Z7478 u128 128),Z3219,Z3219⟩⟩,⟨⟨Z784,Z4488,Z784,Z784⟩,⟨(R u27 Z1559 27),Z5474,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2562 u52 52),Z6804,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3467,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R Z7847 u128 128),(R u1 Z101 1)⟩,⟨Z989,(R Z4807 u8 8),Z989,Z989⟩,⟨(R u101 Z1936 101),Z5966,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2803,(R Z7128 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u1 Z417 1),(R Z4008 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,Z5075,Z1202,Z1202⟩,⟨(R u108 Z2255 108),Z6353,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2980 121),(R Z7374 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4280,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1399 27),Z5184,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R Z6581 u99 99),Z2404,Z2404⟩,⟨Z3268,(R Z7504 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z813,Z4556,Z813,Z813⟩,⟨(R u91 Z1598 91),(R Z5505 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R Z6840 u104 104),Z2594,Z2594⟩,⟨Z3538,(R Z7643 u99 99),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z172,Z3791,Z172,Z172⟩,⟨(R u116 Z1022 116),(R Z4884 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1974 37),Z6012,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R Z7166 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z522 27),Z4072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1243,Z5101,Z1243,Z1243⟩,⟨(R u108 Z2271 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z733,(R Z4356 u56 56),Z733,Z733⟩,⟨Z1447,(R Z5294 u56 56),Z1447,Z1447⟩,⟨Z2435,(R Z6672 u128 128),Z2435,Z2435⟩,⟨Z3339,(R Z7540 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z829,Z4620,Z829,Z829⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5584,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2683 116),Z6871,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3577,Z7673,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7766,(R u65 Z21 65)⟩,⟨Z908,Z4704,Z908,Z908⟩,⟨Z1786,Z5778,Z1786,Z1786⟩,⟨(R u37 Z2708 37),Z7076,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z3859,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u70 Z1137 70),Z4937,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2134,Z6256,Z2134,Z2134⟩,⟨(R u121 Z2930 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6454,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3181 u30 30),(R (R Z7453 u99 99) u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z768,Z4436,Z768,Z768⟩,⟨(R u94 Z1544 94),(R Z5414 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u57 Z2499 57),(R (R Z6780 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3433,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7803 u104 104),(R u1 Z45 1)⟩,⟨(R u27 Z947 27),(R (R Z4764 u8 8) u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5840,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7101 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z381 70),Z3883,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1181,Z5057,Z1181,Z1181⟩,⟨Z2188,(R Z6314 u99 99),Z2188,Z2188⟩,⟨(R u57 Z2952 57),Z7357,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4228,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),Z5165,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,Z6550,Z2377,Z2377⟩,⟨Z3234,(R Z7488 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R Z799 u8 8),Z4508,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z5480,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2570 116),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3479,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R Z4842 u8 8),Z1000,Z1000⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z5978 u21 21) u85 85),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2819,Z7135,Z2819,Z2819⟩⟩,⟨⟨(R u10 Z460 10),(R Z4024 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5081,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),Z6364,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7385,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4296,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1403 27),Z5190,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,(R Z6606 u104 104),Z2416,Z2416⟩,⟨Z3276,(R Z7511 u128 128),Z3276,Z3276⟩⟩,⟨⟨Z817,Z4572,Z817,Z817⟩,⟨Z1625,Z5526,Z1625,Z1625⟩,⟨(R Z2618 u52 52),Z6846,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3546,Z7649,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u116 Z1028 116),(R (R Z4894 u8 8) u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6122,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2855,Z7297,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1247,Z5107,Z1247,Z1247⟩,⟨(R u108 Z2275 108),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3111 57),(R (R Z7421 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨(R u94 Z1483 94),Z5326,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2443,(R (R Z6735 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3353,(R (R Z7545 u104 104) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z866 65),Z4640,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5592,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2687 116),Z6876,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3591,Z7680,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R (R Z7771 u99 99) u104 104),(R u65 Z26 65)⟩,⟨Z923,(R Z4720 u56 56),Z923,Z923⟩,⟨Z1819,Z5786,Z1819,Z1819⟩,⟨(R u101 Z2732 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z317,Z3863,Z317,Z317⟩,⟨(R u94 (R u70 Z1141 70) 94),Z4988,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R Z2138 u44 44),Z6293,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4176 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1357 u74 74),Z5136,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2345,(R Z6461 u104 104),Z2345,Z2345⟩,⟨(R u94 Z3194 94),(R (R Z7460 u99 99) u128 128),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨(R u94 Z1548 94),(R Z5439 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2537,(R (R Z6793 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3443,(R (R Z7592 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3722,(R Z7809 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z964 91),(R Z4776 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),(R Z5848 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R (R (R Z7106 u21 21) u85 85) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u70 Z390 70),(R Z3976 u8 8),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1193,Z5065,Z1193,Z1193⟩,⟨(R u108 Z2197 108),Z6341,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2956 57),(R (R Z7362 u99 99) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4248,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1391 91),Z5172,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z6560,Z2381,Z2381⟩,⟨Z3257,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z804,Z4524,Z804,Z804⟩,⟨(R u91 Z1584 91),(R Z5490 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),(R (R Z6816 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3495,(R (R Z7620 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R Z1011 u52 52),(R (R Z4864 u8 8) u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1960 37),Z5990,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2830 u56 56),(R Z7142 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4040 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1231,Z5086,Z1231,Z1231⟩,⟨(R u108 Z2263 108),(R Z6370 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7399,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4312,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u91 Z1423 91),Z5215,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R Z6618 u104 104),Z2427,Z2427⟩,⟨(R Z3285 u56 56),Z7526,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z821,Z4588,Z821,Z821⟩,⟨(R u94 Z1635 94),Z5550,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2646 u99 99),(R Z6851 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3563,(R Z7655 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z189,Z3818,Z189,Z189⟩,⟨Z1032,Z4907,Z1032,Z1032⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6136 u99 99),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u116 Z2886 116),(R (R Z7307 u21 21) u85 85),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1251,(R Z5111 u56 56),Z1251,Z1251⟩,⟨(R u37 Z2284 37),(R (R Z6425 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3132 121),(R Z7426 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,Z4388,Z751,Z751⟩,⟨(R u94 Z1529 94),(R Z5359 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2450,(R Z6740 u104 104),Z2450,Z2450⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩,⟨⟨Z885,Z4656,Z885,Z885⟩,⟨(R Z1735 u38 38),Z5616,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2691 116),Z7054,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3596,(R Z7739 u99 99),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7754,(R u1 Z8 1)⟩,⟨Z896,Z4676,Z896,Z896⟩,⟨Z1760,(R Z5734 u56 56),Z1760,Z1760⟩,⟨(R u116 Z2696 116),Z7062,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3833,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z4915,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6238,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),Z7314,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4135,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5121,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6437 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R Z7444 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z757,(R Z4408 u56 56),Z757,Z757⟩,⟨(R u94 Z1537 94),Z5388,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u108 Z2462 108),Z6765,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3412,(R (R Z7568 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R Z7785 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z932,(R Z4738 u8 8),Z932,Z932⟩,⟨(R u108 Z1859 108),Z5804,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,Z7089,Z2753,Z2753⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1158,Z4996,Z1158,Z1158⟩,⟨(R u108 Z2155 108),(R (R Z6299 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2945 121),Z7337,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,Z4196,Z621,Z621⟩,⟨(R u91 Z1379 91),Z5156,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),Z6473,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3205 u128 128),Z7474,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z780,Z4472,Z780,Z780⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨Z2558,Z6800,Z2558,Z2558⟩,⟨Z3462,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R Z7836 u128 128),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),(R Z4801 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z5862,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2800,Z7113,Z2800,Z2800⟩⟩,⟨⟨Z406,(R Z3996 u8 8),Z406,Z406⟩,⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2252 108),(R (R Z6350 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),(R (R Z7369 u99 99) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4268,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1396 27),Z5181,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2395,(R (R Z6572 u99 99) u104 104),Z2395,Z2395⟩,⟨Z3263,(R (R (R Z7500 u21 21) u85 85) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z810,Z4544,Z810,Z810⟩,⟨(R u91 Z1592 91),Z5497,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z6824,Z2586,Z2586⟩,⟨Z3515,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z165,Z3786,Z165,Z165⟩,⟨Z1018,(R Z4876 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1971 37),(R Z6000 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,Z7161,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z485 10),Z4060,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1237,Z5095,Z1237,Z1237⟩,⟨(R u108 Z2268 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7411 u21 21) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z729,Z4336,Z729,Z729⟩,⟨(R u91 Z1428 91),Z5235,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2432,Z6656,Z2432,Z2432⟩,⟨Z3321,(R Z7534 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z826,(R Z4608 u56 56),Z826,Z826⟩,⟨Z1649,(R Z5568 u56 56),Z1649,Z1649⟩,⟨(R u116 Z2679 116),(R Z6861 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3572,(R Z7662 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7760,(R u1 Z16 1)⟩,⟨Z903,Z4692,Z903,Z903⟩,⟨Z1771,Z5767,Z1771,Z1771⟩,⟨Z2700,Z7070,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z289 70),Z3841,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1133 70),Z4921,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2122,Z6246,Z2122,Z2122⟩,⟨(R u57 Z2925 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4148,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5128,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z6442 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3160,Z7450,Z3160,Z3160⟩⟩,⟨⟨Z761,Z4424,Z761,Z761⟩,⟨(R u94 Z1541 94),Z5401,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6771 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3420,(R (R Z7573 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R Z7790 u99 99) u128 128),(R u1 Z39 1)⟩,⟨Z936,(R Z4758 u8 8),Z936,Z936⟩,⟨(R u37 Z1880 37),Z5816,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R (R Z7097 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R Z350 u69 69),Z3880,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1170 u21 21),Z5014,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2170,Z6310,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R Z7353 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z640,Z4212,Z640,Z640⟩,⟨(R u91 Z1383 91),Z5162,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R Z6540 u104 104),Z2371,Z2371⟩,⟨Z3220,Z7481,Z3220,Z3220⟩⟩,⟨⟨Z789,Z4492,Z789,Z789⟩,⟨(R u27 Z1560 27),Z5475,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2563 u52 52),(R (R Z6806 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3469,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3750,(R Z7852 u128 128),(R u1 Z103 1)⟩,⟨Z990,(R Z4813 u8 8),Z990,Z990⟩,⟨(R u101 Z1937 101),Z5970,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2804,Z7131,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),(R Z4012 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,Z5076,Z1203,Z1203⟩,⟨(R u108 Z2256 108),Z6355,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2981 121),(R Z7375 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z701,Z4284,Z701,Z701⟩,⟨(R u27 Z1400 27),Z5185,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R Z6583 u99 99),Z2406,Z2406⟩,⟨Z3270,Z7506,Z3270,Z3270⟩⟩,⟨⟨Z814,Z4560,Z814,Z814⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2606,Z6842,Z2606,Z2606⟩,⟨Z3539,(R Z7644 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z175,Z3792,Z175,Z175⟩,⟨(R u116 Z1025 116),(R (R Z4885 u8 8) u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1998 101),(R Z6026 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2852,(R Z7171 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u27 Z531 27),Z4076,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1244,Z5102,Z1244,Z1244⟩,⟨(R u108 Z2272 108),(R (R Z6411 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7417 u21 21) u85 85),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z734,Z4360,Z734,Z734⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5308 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2437,(R Z6688 u128 128),Z2437,Z2437⟩,⟨Z3341,(R Z7541 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z830,Z4624,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5588,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2684 116),Z6872,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3578,Z7675,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7767 u128 128),(R u65 Z22 65)⟩,⟨Z909,Z4708,Z909,Z909⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨(R u37 Z2712 37),Z7077,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3860,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u94 (R u70 Z1138 70) 94),Z4940,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u10 Z2135 10),(R Z6262 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2931 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4164,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1329 u30 30),Z5132,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2329,Z6455,Z2329,Z2329⟩,⟨(R Z3183 u30 30),(R Z7455 u99 99),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z770,Z4440,Z770,Z770⟩,⟨(R u94 Z1545 94),Z5415,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u57 Z2503 57),(R Z6785 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3436,(R (R (R Z7588 u21 21) u85 85) u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R Z7805 u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z951 27),(R Z4765 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1889 101),Z5841,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2778 u38 38),(R (R Z7102 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z382 70),Z3886,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨(R Z2193 u44 44),(R Z6318 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),Z7359,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4232,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1388 91),Z5167,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z6552,Z2378,Z2378⟩,⟨Z3237,(R (R Z7489 u21 21) u85 85),Z3237,Z3237⟩⟩,⟨⟨(R Z801 u8 8),Z4512,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),Z5481,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2571 116),(R (R Z6812 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3483,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R Z4846 u8 8),Z1001,Z1001⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z5980 u21 21) u85 85),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2824,(R Z7136 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z463 10),(R Z4028 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5082,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R Z6365 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7386,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R Z4300 u56 56),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u27 Z1404 27),Z5192,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,(R Z6608 u104 104),Z2418,Z2418⟩,⟨Z3277,(R Z7522 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z818,(R Z4576 u56 56),Z818,Z818⟩,⟨Z1626,(R Z5528 u56 56),Z1626,Z1626⟩,⟨(R Z2619 u52 52),(R Z6847 u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z185,Z3814,Z185,Z185⟩,⟨Z1029,(R (R Z4898 u8 8) u56 56),Z1029,Z1029⟩,⟨(R (R Z2033 u8 8) u38 38),Z6124,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2856,Z7302,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1248,Z5108,Z1248,Z1248⟩,⟨Z2276,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2276,Z2276⟩,⟨(R u57 Z3112 57),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z742,Z4376,Z742,Z742⟩,⟨(R Z1499 u85 85),Z5340,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2444,Z6736,Z2444,Z2444⟩,⟨Z3355,Z7552,Z3355,Z3355⟩⟩,⟨⟨(R Z878 u85 85),Z4644,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u116 Z2688 116),(R Z6877 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3593,(R Z7735 u99 99),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z7773 u99 99) u104 104),(R u65 Z27 65)⟩,⟨Z924,Z4724,Z924,Z924⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u101 Z2734 101),Z7083,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3864,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z6294,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7331 u21 21) u85 85) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4180,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1364 27),Z5148,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2348,(R Z6463 u104 104),Z2348,Z2348⟩,⟨Z3201,(R Z7462 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z774,(R Z4456 u56 56),Z774,Z774⟩,⟨(R u94 Z1549 94),Z5445,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2541,Z6794,Z2541,Z2541⟩,⟨Z3445,(R (R Z7594 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3724,(R Z7810 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z967 91),(R Z4777 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R Z5849 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2792,Z7108,Z2792,Z2792⟩⟩,⟨⟨(R u70 Z391 70),(R Z3980 u8 8),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨(R u108 Z2203 108),Z6343,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2973 121),(R Z7364 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u91 Z1392 91),(R Z5174 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6564,Z2382,Z2382⟩,⟨(R Z3258 u128 128),(R (R Z7495 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z805,Z4528,Z805,Z805⟩,⟨(R u91 Z1585 91),Z5491,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3508,(R (R Z7621 u21 21) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,⟨(R Z1012 u52 52),(R Z4867 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1961 37),Z5992,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R (R Z7144 u99 99) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u10 Z478 10),(R Z4044 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1232,Z5087,Z1232,Z1232⟩,⟨(R u108 Z2264 108),(R Z6372 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7401,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4316,Z724,Z724⟩,⟨(R u91 Z1424 91),Z5219,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2428,(R Z6619 u104 104),Z2428,Z2428⟩,⟨(R Z3288 u56 56),Z7528,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z822,Z4592,Z822,Z822⟩,⟨Z1640,Z5552,Z1640,Z1640⟩,⟨(R u116 Z2674 116),(R (R Z6855 u99 99) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3564,(R Z7657 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z190,Z3820,Z190,Z190⟩,⟨(R u116 Z1033 116),Z4908,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u57 Z2067 57),Z6157,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2889,Z7308,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1252,Z5112,Z1252,Z1252⟩,⟨(R u37 Z2285 37),(R (R Z6426 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),Z7428,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z752,Z4392,Z752,Z752⟩,⟨(R u94 Z1531 94),Z5361,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2451,Z6742,Z2451,Z2451⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨Z887,(R Z4660 u56 56),Z887,Z887⟩,⟨Z1736,Z5671,Z1736,Z1736⟩,⟨(R u116 Z2692 116),(R (R Z7055 u21 21) u85 85),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3613,(R Z7742 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7756,(R u1 Z9 1)⟩,⟨Z898,(R Z4680 u56 56),Z898,Z898⟩,⟨Z1761,(R Z5747 u56 56),Z1761,Z1761⟩,⟨(R u116 Z2697 116),Z7065,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3835,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,Z4916,Z1108,Z1108⟩,⟨(R u121 Z2106 121),Z6239,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),Z7315,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z570,Z4136,Z570,Z570⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5122,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z6438 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R Z7445 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z758,Z4412,Z758,Z758⟩,⟨(R u94 Z1538 94),(R Z5393 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2465,(R (R Z6766 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3413,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R (R Z7786 u99 99) u128 128),Z35⟩,⟨Z933,(R (R Z4747 u8 8) u56 56),Z933,Z933⟩,⟨(R u116 Z1860 116),Z5805,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2758,Z7090,Z2758,Z2758⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R u108 Z2157 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2946,Z7338,Z2946,Z2946⟩⟩,⟨⟨Z630,Z4200,Z630,Z630⟩,⟨(R u91 Z1380 91),Z5158,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),(R Z6534 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨Z781,Z4476,Z781,Z781⟩,⟨(R u27 Z1554 27),Z5471,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2559,Z6801,Z2559,Z2559⟩,⟨Z3463,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,Z7840,(R u1 Z99 1)⟩,⟨(R u91 Z980 91),(R Z4803 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R Z5870 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,Z7115,Z2801,Z2801⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4000 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1199,Z5073,Z1199,Z1199⟩,⟨(R u108 Z2253 108),(R (R Z6351 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2978 121),(R Z7371 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4272,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u27 Z1397 27),Z5182,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R Z6578 u99 99),Z2398,Z2398⟩,⟨Z3265,Z7502,Z3265,Z3265⟩⟩,⟨⟨Z811,Z4548,Z811,Z811⟩,⟨(R u91 Z1596 91),Z5498,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2587,Z6826,Z2587,Z2587⟩,⟨Z3528,(R (R Z7630 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3787,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1019 116),(R (R Z4879 u8 8) u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1972 37),Z6006,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R Z7162 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,⟨Z1241,Z5099,Z1241,Z1241⟩,⟨(R u108 Z2269 108),(R (R Z6404 u21 21) u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3074 u52 52),(R (R Z7413 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z731,Z4344,Z731,Z731⟩,⟨(R u91 Z1429 91),Z5276,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2433,Z6662,Z2433,Z2433⟩,⟨Z3327,(R Z7536 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z827,Z4612,Z827,Z827⟩,⟨(R Z1657 u128 128),Z5570,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2680 116),(R (R Z6862 u104 104) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3574,(R Z7664 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7761,(R u1 Z18 1)⟩,⟨Z905,(R Z4696 u56 56),Z905,Z905⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨(R u37 Z2703 37),Z7072,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z3854,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u94 (R u70 Z1135 70) 94),Z4925,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨(R u10 Z2124 10),Z6248,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2926 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5129,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z7451,Z3172,Z3172⟩⟩,⟨⟨Z764,Z4428,Z764,Z764⟩,⟨(R u94 Z1542 94),Z5406,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u57 Z2490 57),Z6774,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3425,(R (R Z7575 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3696,(R Z7794 u99 99),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z941 27),(R Z4759 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z5821,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7098 u21 21) u85 85) u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1173,Z5020,Z1173,Z1173⟩,⟨Z2181,Z6311,Z2181,Z2181⟩,⟨(R u57 Z2950 57),(R Z7354 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z642,Z4220,Z642,Z642⟩,⟨(R u91 Z1384 91),Z5163,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z6546,Z2374,Z2374⟩,⟨Z3221,(R Z7482 u128 128),Z3221,Z3221⟩⟩,⟨⟨Z790,(R Z4500 u56 56),Z790,Z790⟩,⟨(R u27 Z1564 27),Z5478,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u52 52),(R (R Z6808 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3472,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z4834 u8 8) u56 56),Z992,Z992⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5974,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2805,Z7132,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5079,Z1206,Z1206⟩,⟨(R u108 Z2257 108),Z6356,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2982 121),(R (R Z7376 u104 104) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4288,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u27 Z1401 27),(R Z5188 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2411,(R Z6590 u99 99),Z2411,Z2411⟩,⟨Z3271,Z7507,Z3271,Z3271⟩⟩,⟨⟨Z815,Z4564,Z815,Z815⟩,⟨Z1614,Z5508,Z1614,Z1614⟩,⟨Z2613,Z6843,Z2613,Z2613⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,⟨Z1026,(R Z4887 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1999 101),Z6114,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2853,(R (R Z7294 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨Z534,Z4080,Z534,Z534⟩,⟨Z1245,Z5103,Z1245,Z1245⟩,⟨(R u108 Z2273 108),(R (R Z6412 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3105,(R (R Z7418 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z735,Z4364,Z735,Z735⟩,⟨(R Z1470 u30 30),Z5320,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2438,Z6732,Z2438,Z2438⟩,⟨Z3351,(R Z7543 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z852 u21 21),Z4628,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5589,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2685 116),(R Z6873 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7768 u128 128),(R u65 Z23 65)⟩,⟨Z911,(R Z4712 u56 56),Z911,Z911⟩,⟨Z1788,(R Z5784 u56 56),Z1788,Z1788⟩,⟨(R u37 Z2714 37),Z7080,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3861,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u94 Z1139 94),Z4967,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u10 Z2136 10),(R Z6264 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2934 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4168,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1344 94),Z5133,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2341,Z6456,Z2341,Z2341⟩,⟨Z3192,(R Z7458 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z771,Z4444,Z771,Z771⟩,⟨(R u94 Z1546 94),Z5417,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u121 Z2516 121),Z6787,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3437,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7806 u104 104),(R u65 Z64 65)⟩,⟨(R u27 Z953 27),(R Z4766 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 Z1890 101),Z5845,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7104 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z384,Z3891,Z384,Z384⟩,⟨Z1183,Z5060,Z1183,Z1183⟩,⟨(R Z2194 u44 44),(R Z6320 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2954 57),Z7360,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4240 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1389 91),Z5170,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z6557,Z2379,Z2379⟩,⟨Z3251,(R (R Z7491 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z802 u8 8),Z4516,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),Z5487,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,(R (R Z6813 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3486,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R Z4847 u8 8),Z1003,Z1003⟩,⟨Z1958,Z5982,Z1958,Z1958⟩,⟨(R Z2827 u56 56),(R Z7139 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4032 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5083,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R Z6366 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7390,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u70 Z712 70),Z4304,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1421 91),(R Z5204 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,(R Z6612 u104 104),Z2420,Z2420⟩,⟨Z3280,(R Z7523 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z819,Z4580,Z819,Z819⟩,⟨(R Z1627 u30 30),Z5529,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2621 116),(R (R Z6848 u99 99) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3550,(R (R Z7652 u99 99) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z186,Z3816,Z186,Z186⟩,⟨(R u116 Z1030 116),Z4904,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6130,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2857,Z7304,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z550 91),Z4100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,Z5109,Z1249,Z1249⟩,⟨(R u37 Z2278 37),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z7424,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z747,Z4380,Z747,Z747⟩,⟨(R u94 Z1527 94),Z5341,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2445,Z6738,Z2445,Z2445⟩,⟨Z3359,Z7555,Z3359,Z3359⟩⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨Z1726,Z5595,Z1726,Z1726⟩,⟨(R u116 Z2689 116),Z6881,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3594,(R Z7736 u99 99),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R (R Z7774 u99 99) u104 104),(R u65 Z31 65)⟩,⟨Z929,Z4728,Z929,Z929⟩,⟨Z1825,Z5794,Z1825,Z1825⟩,⟨(R u101 Z2738 101),Z7085,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1154,Z4993,Z1154,Z1154⟩,⟨(R u108 Z2145 108),Z6296,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),Z7333,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4184,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1374 27),Z5150,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2350 u38 38),Z6469,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u94 Z3202 94),(R Z7463 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z775,Z4460,Z775,Z775⟩,⟨(R u94 Z1550 94),Z5448,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2547,Z6796,Z2547,Z2547⟩,⟨Z3446,(R (R Z7595 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7811 u104 104) u128 128),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),(R Z4781 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),Z5850,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,(R Z7109 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R u70 Z393 70),(R Z3984 u8 8),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1195 u85 85),Z5068,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2222 u99 99),Z6344,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2974 121),(R Z7365 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4256,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1393 91),Z5176,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R Z6567 u128 128),Z2388,Z2388⟩,⟨(R Z3259 u128 128),(R (R Z7496 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z807,Z4532,Z807,Z807⟩,⟨(R u91 Z1586 91),Z5492,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z6819,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3509,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3776,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4869 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1962 37),(R Z5993 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,(R Z7149 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u10 Z480 10),(R Z4048 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1234,Z5088,Z1234,Z1234⟩,⟨(R u108 Z2265 108),Z6378,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7403 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z725,Z4320,Z725,Z725⟩,⟨(R u91 Z1425 91),Z5220,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,(R Z6620 u104 104),Z2429,Z2429⟩,⟨(R Z3289 u56 56),Z7529,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z823,Z4596,Z823,Z823⟩,⟨(R u94 Z1643 94),Z5557,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2675 116),(R Z6857 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3566,(R Z7658 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z191,Z3823,Z191,Z191⟩,⟨(R u116 Z1034 116),Z4909,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u57 Z2076 57),Z6159,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2892 116),Z7310,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z560,Z4120,Z560,Z560⟩,⟨Z1253,Z5113,Z1253,Z1253⟩,⟨(R u37 Z2291 37),(R (R Z6427 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),Z7429,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z753,Z4396,Z753,Z753⟩,⟨(R u94 Z1534 94),(R Z5369 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2455,Z6743,Z2455,Z2455⟩,⟨Z3386,(R Z7560 u128 128),Z3386,Z3386⟩⟩,⟨⟨Z890,Z4664,Z890,Z890⟩,⟨(R Z1737 u38 38),Z5678,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2693 116),Z7056,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3614,(R Z7743 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31978 ok31978)
