import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s44180 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211535) (lf 8781532981377116962864) (lf 90119)) (node (lf 55528894275619) (lf 105564391079976) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401697964) (lf 806229005224329230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025113761) (lf 6051252709085342334988) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3522881) (lf 1269899) (lf 1269899)) (node (lf 11342749833) (lf 6346436649659320827928) (lf 11342749833) (lf 11342749833)) (node (lf 125908377182341) (lf 792723697793630244) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 720654010402734094) (lf 1925227) (lf 1925227))) (node (node (lf 3825410057) (lf 3260781) (lf 3825410057) (lf 3825410057)) (node (lf 62126769446953) (lf 9298113863140357341214) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 1071964471440556100) (lf 7449731143) (lf 7449731143)) (node (lf 62129722499121) (lf 6936768489915630878746) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 17044242358287) (lf 15302418532) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120705081) (lf 806232303356608520) (lf 8120705081) (lf 8120705081)) (node (lf 123159665344664) (lf 6936696422425988169736) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980598971) (lf 11006427172) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204359) (lf 3195163) (lf 1062952873400778812) (lf 1204359)) (node (lf 125906229469349) (lf 138550008840236) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 936847138313863182) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8191093036038052151308) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593097067773902854) (lf 3195211) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477723149) (lf 6641602571436743295004) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 12617932860) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478821) (lf 9530032142) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85232590957988797898440714) (lf 3228021) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 434227) (lf 7084360466799689891884) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 1062963868517138483) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056439) (lf 1062934181703106586) (lf 2056439) (lf 2056439))) (node (node (lf 122608365609119) (lf 864785690951942188) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559963) (lf 936847137911209992) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305365) (lf 114358336749576) (lf 6510305365) (lf 6510305365)) (node (lf 16980484285) (lf 7674728330355460833316) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 1071978764487606342) (lf 4764803079)) (node (lf 11342766215) (lf 123157785346106) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238511067168) (lf 936847139119169562) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 130307497681093) (lf 8781442889593360089100) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 9297942725255005323292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876623) (lf 15839158380) (lf 876623) (lf 876623)) (node (lf 139104127393965) (lf 8707745986390446866446) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (node (lf 9002857885867424759972) (lf 7822284277342989189172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749209) (lf 138551552344176) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 1112473779751305228) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 8781532959386884407304) (lf 53332690034775) (lf 53332690034775)) (node (lf 140203773386943) (lf 114361021104176) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152083657170950) (lf 3359031) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920724719606218145828) (lf 138552693194836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953526433) (lf 1112496870838009888) (lf 12953526433) (lf 12953526433)) (node (lf 13208400238163494748198) (lf 8707863078881247084556) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5838675991) (lf 3342691) (lf 5838675991) (lf 5838675991)) (node (lf 131404458745999) (lf 1008892086491807772) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 1112518862144634928) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 8781370839695903424538) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 103914386186381) (lf 13087637548) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564851) (lf 116556286525524) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 7674485120582419595272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 8191237162221244547104) (lf 2089207) (lf 2089207))) (node (node (lf 864779649745649816) (lf 109961632350236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665325) (lf 882782500765073420) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 639588117598289932) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326211) (lf 14898937926) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 1071953475719970864) (lf 155659)) (node (lf 55528894341157) (lf 95669054717996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 1112479277443743758) (lf 1564735) (lf 1564735)) (node (lf 1843361) (lf 7231844329804901122060) (lf 1843361) (lf 1843361))) (node (node (lf 1206988891270258698) (lf 3227973) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524425) (lf 9371900836136794882072) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 846775147242684452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960547) (lf 8781370833098833657870) (lf 7449960547) (lf 7449960547))) (node (node (lf 10805780631) (lf 3211631) (lf 10805780631) (lf 10805780631)) (node (lf 11216124835161333678124) (lf 7822194198753371848744) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731087) (lf 114357195898950) (lf 7449731087) (lf 7449731087)) (node (lf 1657386792527724592) (lf 8191147086930162090010) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 52228882882575) (lf 1597552) (lf 52228882882575) (lf 52228882882575)) (node (lf 94300641436780481642561560) (lf 9127223304) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1794139) (lf 8707583853505326350344) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 130852890460196) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3359007) (lf 999906875724578884) (lf 1335443)) (node (lf 8412526040113757855906) (lf 11677859886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 1062947927880466446) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 103363488743436) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 927828394254614662) (lf 3342667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915728511117) (lf 8264916049926136627228) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 13154312260) (lf 14027399365) (lf 14027399365)) (node (lf 62129722662957) (lf 130851414065166) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482931) (lf 900814490990870572) (lf 1482931) (lf 1482931)) (node (lf 114912791199944) (lf 1071971072536854608) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056403) (lf 8781587012478017601562) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 1135014320024813612) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004373065261234) (lf 1112511162878771208) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6107602973) (lf 7231916385199915925512) (lf 6107602973) (lf 6107602973)) (node (lf 14093884496544902529086) (lf 936838887815823396) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 8781713142954398154832) (lf 4765048839)) (node (lf 11745419399) (lf 12885819456) (lf 11745419399) (lf 11745419399)) (node (lf 12953575613) (lf 1062947928685772826) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 882782497476739084) (lf 15906676901) (lf 15906676901))) (node (node (lf 5704458259) (lf 3244381) (lf 5704458259) (lf 5704458259)) (node (lf 61027123601455) (lf 837755300114546716) (lf 61027123601455) (lf 61027123601455)) (node (lf 876635) (lf 15973376110) (lf 876635) (lf 876635)) (node (lf 1135037413930401964) (lf 1062927584633339918) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2214830093) (lf 3408255) (lf 2214830093) (lf 2214830093)) (node (lf 516153) (lf 954865383637680186) (lf 516153) (lf 516153)) (node (lf 5704933445) (lf 630578719320277000) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187076642734132) (lf 122056528871456) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 53330676293661) (lf 95667712540696) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 1112477078286237708) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 8191291192222633558024) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114603713) (lf 107764756545596) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724719606218129416) (lf 15033303136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 581699) (lf 1112503467907874848) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 6493947546356924235790) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893319) (lf 3457381) (lf 10268893319) (lf 10268893319)) (node (lf 1071961176731410574) (lf 9298185919634883772444) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432133) (lf 103366106071100) (lf 14027432133) (lf 14027432133)) (node (lf 140203773452495) (lf 738675005982015514) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 103364831715482) (lf 13087703092) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564823) (lf 1144030862041350228) (lf 1564823) (lf 1564823)) (node (lf 1108007568553951382) (lf 6051225685288554807304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583224) (lf 999887084515278880) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1008911880453079192) (lf 125354795368476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021021) (lf 936825693676134412) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 8781289767206029213708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 8707863098672456384560) (lf 548899)) (node (lf 10773348927599370633253) (lf 109962706092076) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8523358271) (lf 846775145766289422) (lf 8523358271) (lf 8523358271)) (node (lf 6778806307) (lf 8707583855704349605900) (lf 6778806307) (lf 6778806307))) (node (node (lf 918820095354028164) (lf 3162439) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941055082509) (lf 711654510547943452) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 936847139790258212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 738668408912248846) (lf 15906726115) (lf 15906726115))) (node (node (lf 12416458905) (lf 3457393) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783081) (lf 810740299420041256) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 135804584968262) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 846761397039104026) (lf 1007667) (lf 1007667))) (node (node (lf 88521357615255) (lf 1597560) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 806241099449761800) (lf 12953526441) (lf 12953526441)) (node (lf 745499) (lf 7674584199774221926408) (lf 745499) (lf 745499)) (node (lf 8389615677) (lf 7674638258362913259556) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 9463472261) (lf 3211553) (lf 8781587035567761784900) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 12013748250) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 122055186694156) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1204243) (lf 3260753) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 774704905868115996) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 974918) (lf 13490495625) (lf 13490495625)) (node (lf 13429734148749317144620) (lf 8707655914397899292686) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 8043618171440365453450) (lf 3506553) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482805) (lf 1008900882047959084) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1071986461069115443) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 90170691190816) (lf 1728691) (lf 1728691))) (node (node (lf 7010483411371519295630) (lf 107214464286772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 1112519958971924488) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389402653) (lf 8707655911099364409352) (lf 8389402653) (lf 8389402653)) (node (lf 17114816751) (lf 8191291207615796346916) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 806234503990509600) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 8781532961585907662860) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5704687641) (lf 3162463) (lf 5704687641) (lf 5704687641)) (node (lf 11142328850567662002214) (lf 8265042150715703230492) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794253) (lf 135801497763888) (lf 1794253) (lf 1794253)) (node (lf 69826572574827) (lf 8781587005880947834894) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214830093) (lf 13087473688) (lf 2214830093) (lf 2214830093)) (node (lf 516135) (lf 1135009369001230394) (lf 516135) (lf 516135)) (node (lf 958549) (lf 8781280757807751200776) (lf 958549) (lf 958549)) (node (lf 16443547861) (lf 792721500045443104) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756967207516225564) (lf 10201464856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 16577036300) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664186958) (lf 8781650052977196253192) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139654889996480) (lf 129754989428796) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 7379454317793297612932) (lf 3440955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 15301738596) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 1112518861070893088) (lf 1728707) (lf 1728707)) (node (lf 15503794345) (lf 7674539167076483022862) (lf 15503794345) (lf 15503794345))) (node (node (lf 10671546503) (lf 3457383) (lf 10671546503) (lf 10671546503)) (node (lf 26941189365801) (lf 85769960947740) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 936856486645727300) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 96767358402586) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 2023575) (lf 138546787582064) (lf 2023575) (lf 2023575)) (node (lf 15101255881) (lf 693629114103578632) (lf 15101255881) (lf 15101255881)) (node (lf 8389615723) (lf 8707800039481580060704) (lf 8389615723) (lf 8389615723))) (node (node (lf 6644080675) (lf 139648446742556) (lf 6644080675) (lf 6644080675)) (node (lf 106115557073053) (lf 999876089398845452) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338081) (lf 6493947545257412608012) (lf 6510338081) (lf 6510338081)) (node (lf 3326217) (lf 130857722298476) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 8707746011679214305340) (lf 1204357)) (node (lf 99517413531813) (lf 125355869110316) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 78070023610382) (lf 4228243487) (lf 4228243487)) (node (lf 106993846205060452603936802) (lf 6936714439023520940044) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1171471) (lf 3424585) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 756690506821730332) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1071955128611618852) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8781388847497343172622) (lf 1941613) (lf 1941613))) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318457409704) (lf 8486457129393218813992) (lf 97318457409704) (lf 97318457409704)) (node (lf 62128917192777) (lf 130849870561350) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 8707745992987516633114) (lf 2056437) (lf 2056437))) (node (node (lf 88521357582479) (lf 900827138327379996) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 1112496869227397128) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 96766150443016) (lf 14967070875) (lf 14967070875)) (node (lf 16980599021) (lf 7231970443788607258660) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221601413) (lf 3457315) (lf 999913472794427462) (lf 13221601413)) (node (lf 6912548903) (lf 12080513076) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 84667093377050) (lf 35738221944865) (lf 35738221944865)) (node (lf 13134604253569890156580) (lf 792710504929165324) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 1062952877965025444) (lf 8264925057125391384604) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 13959618640) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639781) (lf 8191201123528620867598) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143888236557) (lf 3375485) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337380) (lf 954858786567913518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 5239505895649074839560) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8191093047033168429088) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843072142) (lf 1026930679290298440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 1112467182681440268) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846489042972) (lf 882780298453483528) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 17114718399) (lf 8781713118765142343716) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 13422755912) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559217) (lf 12013797408) (lf 12953559217) (lf 12953559217)) (node (lf 1892455) (lf 1071933684510670860) (lf 1892455) (lf 1892455))) (node (node (lf 1243039680132513810) (lf 3342687) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 105015240155279) (lf 9298113862040845713436) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 999895880608145456) (lf 1794255) (lf 1794255)) (node (lf 69826572574767) (lf 6936696432321592819738) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 499741) (lf 11274616843) (lf 499741) (lf 499741)) (node (lf 1564857) (lf 900825486644019264) (lf 1564857) (lf 1564857)) (node (lf 134154714497220) (lf 6493893499862860808200) (lf 134154714497220) (lf 134154714497220)) (node (lf 991351) (lf 8781442900588476366880) (lf 991351) (lf 991351))) (node (node (lf 106113677910169) (lf 95667980976156) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 1112485874379390988) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 78074720927756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 122058944790596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122891) (lf 3326269) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 983152) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459212463588810818) (lf 11006271524) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 126459139653800) (lf 6051252710184853962766) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1253401) (lf 3539307) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 1144000075715772444) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 1112511166905303108) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 114359544709146) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52229017165847) (lf 14362894422) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639449) (lf 1112466082901360648) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 8781343808202534502408) (lf 15101239449) (lf 15101239449)) (node (lf 8255266875) (lf 8781713116566119088160) (lf 8255266875) (lf 8255266875))) (node (node (lf 1017911383462019235) (lf 123155906297886) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971885) (lf 1062947927746248716) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 7674539165976971395084) (lf 15101321425) (lf 15101321425)) (node (lf 3260685) (lf 882802288686039088) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 936845484885590064) (lf 155655)) (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 806232303759261710) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 87970325725196) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 101716705222793) (lf 783709905562746904) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 806241101328810020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 7674566188674247294990) (lf 7449976939) (lf 7449976939))) (node (node (lf 31338296188937) (lf 3309933) (lf 31338296188937) (lf 31338296188937)) (node (lf 11215908654132681343016) (lf 9298194927933650157598) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 1112519962998456388) (lf 5302181903) (lf 5302181903)) (node (lf 1657386792662171728) (lf 7231916395095520575514) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 52228882915351) (lf 15436636262) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825541145) (lf 1112477078017802248) (lf 3825541145) (lf 3825541145)) (node (lf 117661972889752) (lf 720650711867850760) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114816747) (lf 114360215797796) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335431) (lf 3244315) (lf 1071960072789737532) (lf 1335431)) (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 936826795805245454) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 8707601870102859120652) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105863866925062) (lf 3244363) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511141) (lf 6862963500321660567580) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477224663142154308) (lf 16577429564) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 59930565189677) (lf 114358739402766) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 87421711769747) (lf 3309941) (lf 87421711769747) (lf 87421711769747)) (node (lf 483379) (lf 9297969755648862617644) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 1062963873282097232) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023651) (lf 1071941381092065306) (lf 2023651) (lf 2023651))) (node (node (lf 87421577519247) (lf 1026927928967725100) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 936823497270362120) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402715) (lf 122054918258696) (lf 8389402715) (lf 8389402715)) (node (lf 139104664527037) (lf 8191237164420267802660) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1071986461069115462) (lf 1543626759)) (node (lf 15503532199) (lf 12483166266) (lf 15503532199) (lf 15503532199)) (node (lf 11806208974138999439392) (lf 936833392875012122) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 125909316706469) (lf 7231970430594467725324) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 945853788618670227) (lf 3539287) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 647179) (lf 15838666860) (lf 647179) (lf 647179)) (node (lf 1135037413930598604) (lf 8781532962685419290638) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 237595) (lf 3539325) (lf 237595) (lf 237595)) (node (lf 1098981675520925874) (lf 900818889037381684) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569875) (lf 6493884492663606050824) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 107762877497376) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 720652909616037900) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 936823494653034504) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 122057602613296) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188989886728962057) (lf 3424567) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 10920688686960707141640) (lf 123159664394326) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953460897) (lf 98417028677664) (lf 12953460897) (lf 12953460897)) (node (lf 13208400242012120989734) (lf 8781650055176219508748) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5838725143) (lf 3375461) (lf 5838725143) (lf 5838725143)) (node (lf 855780697969049742) (lf 9371954881531346681884) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 1112519961656279088) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 90170288537626) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914654638221) (lf 11678081070) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466535) (lf 1135023662652325972) (lf 1466535) (lf 1466535)) (node (lf 14967038163) (lf 8190993954647226564616) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 8707745996286051516448) (lf 2023655) (lf 2023655))) (node (node (lf 1008894837821505688) (lf 116558702215196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100906021045) (lf 1112496869495832588) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 7674485122781442850828) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3514795) (lf 15838576710) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3178773) (lf 8191291214212866113584) (lf 286731)) (node (lf 10773132750418941878306) (lf 98967589650476) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 15101206689) (lf 720652910891106316) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206988891270258698) (lf 3260741) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6789194545579406164104) (lf 6346391615862070296604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 1112496871106445348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255299691) (lf 90169483231246) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333661736) (lf 7822203205952626606120) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966989007) (lf 135803645329478) (lf 14966989007) (lf 14966989007)) (node (lf 1007733) (lf 8707655920994969059354) (lf 1007733) (lf 1007733))) (node (node (lf 52231030431759) (lf 983051) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526453) (lf 12013600776) (lf 12953526453) (lf 12953526453)) (node (lf 778331) (lf 90169080578056) (lf 778331) (lf 778331)) (node (lf 9372081034554964132026) (lf 6936768495413189017636) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1071964470836248644) (lf 1597587)) (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 1112518859862933518) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 107761535320076) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 927837190347636870) (lf 3178833) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 130304812916909) (lf 8412490002516081475612) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 16577495108) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930605) (lf 7231916388498450808846) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6862900449933387776138) (lf 3424633) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532083) (lf 8486457131592242069548) (lf 1532083) (lf 1532083)) (node (lf 123159329751244) (lf 1112519963803762768) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056371) (lf 8707863086577828479002) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 837765197531136046) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 1062947927477813256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353501) (lf 792708305905909768) (lf 8389353501) (lf 8389353501)) (node (lf 14093884496544902398014) (lf 999889283538534436) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 8781713150650979549278) (lf 9597689991)) (node (lf 15503581351) (lf 12885884992) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 1112518860668239898) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 7674728317161321299980) (lf 16443547845) (lf 16443547845))) (node (node (lf 5704491027) (lf 3277149) (lf 5704491027) (lf 5704491027)) (node (lf 61026184060943) (lf 837755300651417628) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 882803945067020336) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413527748780) (lf 1071934784022298638) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 4093911069) (lf 3441023) (lf 4093911069) (lf 4093911069)) (node (lf 466983) (lf 9298113878533520130106) (lf 466983) (lf 466983)) (node (lf 696403) (lf 7674476113383164837896) (lf 696403) (lf 696403)) (node (lf 16980549861) (lf 129753110380576) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221912093) (lf 806234502648332300) (lf 35738221912093) (lf 35738221912093)) (node (lf 52232909938719) (lf 8707800026287440527368) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980385985) (lf 12617039932) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 756688309476966532) (lf 3227961) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824421) (lf 15033368672) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 999897534305124384) (lf 680003) (lf 680003)) (node (lf 1108016365720846502) (lf 6936669404126758780942) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14429659287) (lf 3359079) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 9371972895929856196636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513101) (lf 135802303070268) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 7674584209669826576410) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 846764701413228684) (lf 12483387450) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2023615) (lf 9372081013107238862932) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 84671522357256) (lf 15101255893) (lf 15101255893)) (node (lf 206716307161144) (lf 1062937480237989920) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 1008911880453062808) (lf 10469900316) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557138605) (lf 936847138179645452) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 5903651734897633214476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211529) (lf 130855843250256) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 9518817198302440800262) (lf 3293461) (lf 8781650074967428808752) (lf 9518817198302440800262)) (node (lf 95119098552483) (lf 116559775957036) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341807) (lf 1112492471583473678) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 8781370831999322030092) (lf 7181492323) (lf 7181492323))) (node (node (lf 918828891447050372) (lf 3211591) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416805) (lf 9371657643955939688476) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 1112503468176310308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 7674584203072756809742) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416393353) (lf 3482023) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766697) (lf 7822257249148155150376) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972559) (lf 129754385449030) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 882790194058133530) (lf 811091) (lf 811091))) (node (node (lf 88521357615247) (lf 16913031292) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 1112485874110955528) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 8191093033839028895752) (lf 6376087579) (lf 6376087579)) (node (lf 8389566573) (lf 8191147092427720228900) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 8707863109667572662340) (lf 11074084997)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 846775146571595802) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 129751768203276) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 188435) (lf 3293521) (lf 188435) (lf 188435)) (node (lf 130303739076749) (lf 9297933718055750565916) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 2023494) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314407980) (lf 8781442890692871716878) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 8043618172539877081226) (lf 3539321) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639461) (lf 9372080991117006307372) (lf 3825639461) (lf 3825639461)) (node (lf 5839167571) (lf 1071986465699643500) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 6493992592248802672672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191075032088930599054) (lf 1144021520219095098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 639588116323221516) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389304349) (lf 8781442887394336833544) (lf 8389304349) (lf 8389304349)) (node (lf 17114816735) (lf 8707800041680603316260) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171361) (lf 738678307805233184) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497435301) (lf 936825693676290060) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5704687645) (lf 3211615) (lf 5704687645) (lf 5704687645)) (node (lf 11142328850567594819598) (lf 8412670146501176623132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925325) (lf 936845484885434416) (lf 1925325) (lf 1925325)) (node (lf 62129856929839) (lf 8707863079980758712334) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 4093911069) (lf 10469531676) (lf 4093911069) (lf 4093911069)) (node (lf 516119) (lf 9372080998813587701818) (lf 516119) (lf 516119)) (node (lf 7852433477) (lf 5682236760618164142088) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 7674638256163890004000) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225560) (lf 86871887822876) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 95509714830349899919622172) (lf 792710503654096908) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 8781713103371979554824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139654889996480) (lf 130854501072956) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 900812294652502150) (lf 3522875) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653543) (lf 138553766936676) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 1071944679626792992) (lf 1859779) (lf 1859779)) (node (lf 15369576617) (lf 8191048001141289992206) (lf 15369576617) (lf 15369576617))) (node (node (lf 14429708439) (lf 3506535) (lf 14429708439) (lf 14429708439)) (node (lf 35737416622125) (lf 1134992876326748188) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 1112503470323793988) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 103364428267546) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18144022454287) (lf 13422362635) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 1144052852273938544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255833) (lf 7674539163777948139528) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 8781587015776552484896) (lf 8389615675) (lf 8389615675))) (node (node (lf 10699552943005363372067) (lf 94568603549726) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472877) (lf 999897532962947084) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332689952801) (lf 6936669403027247153164) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 846773491667009584) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 8781532987974186729532) (lf 1335429)) (node (lf 95119098552453) (lf 126455380754476) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 98415820718094) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 7231862344203410636812) (lf 15504023779) (lf 15504023779))) (node (node (lf 25840603750407) (lf 3457353) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538124849165) (lf 9297915703657241051164) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 12013928496) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712165) (lf 96766553096206) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 50029859659795) (lf 3424627) (lf 50029859659795) (lf 50029859659795)) (node (lf 105564995961004) (lf 9298113868637915480104) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396716473473078771784) (lf 135805658841158) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007267) (lf 8781532969282489057306) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326807) (lf 878296495940796446) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751533025091634) (lf 98415418064904) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698569883) (lf 103363220307976) (lf 14698569883) (lf 14698569883)) (node (lf 16980598973) (lf 8707709969688055742500) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13221798021) (lf 3522851) (lf 1062963868517138502) (lf 13221798021)) (node (lf 6912532515) (lf 138550545711156) (lf 6912532515) (lf 6912532515)) (node (lf 11806208975238779568176) (lf 98416626024474) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676963) (lf 7674638245168773726220) (lf 15906676963) (lf 15906676963))) (node (node (lf 5570256915) (lf 3408215) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693858444) (lf 8412499009715336232988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646729) (lf 16577593424) (lf 1646729) (lf 1646729)) (node (lf 139104127639725) (lf 882783596988366862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 33537319477275) (lf 3391869) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916265447589) (lf 1008901981559586862) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 8707601881097975398432) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 109958679560203) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 693631311851765772) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846086340636) (lf 7674728314962298044424) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 17114587327) (lf 103365904662576) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1188972293469052934) (lf 3326257) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 31338833158153) (lf 138551887888456) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559201) (lf 10738393120) (lf 12953559201) (lf 12953559201)) (node (lf 61029808365639) (lf 8191291194421656813580) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1243039680132513816) (lf 3440993) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 131404458762415) (lf 8265105201110486532124) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925327) (lf 999895882286219312) (lf 1925327) (lf 1925327)) (node (lf 61030076833839) (lf 720660607472500762) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 4093878285) (lf 11275427880) (lf 4093878285) (lf 4093878285)) (node (lf 1515687) (lf 109959216758856) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 6936615357632695353352) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 846764695573987360) (lf 1040503) (lf 1040503))) (node (node (lf 106113677893785) (lf 98966515908636) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 846775145632071692) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 6493893502061884063756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 129755526299716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 221195) (lf 3350935) (lf 221195) (lf 221195)) (node (lf 11879653541) (lf 16912449648) (lf 11879653541) (lf 11879653541)) (node (lf 1459221259681833026) (lf 12013830180) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 126459139653800) (lf 87970459942926) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1677910025) (lf 3178861) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446959) (lf 9372080982320913285148) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 1062957276212330564) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 122056126218266) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 34636831121423) (lf 15033524320) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 806222407751811080) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 6051252706886319079432) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 96768029491236) (lf 17114833147) (lf 17114833147))) (node (node (lf 1351717) (lf 139648580960286) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 1112518859728715788) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843423) (lf 8191048000041778364428) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 7674728336952530599984) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 999895880608301104) (lf 286727)) (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298010295745849426076) (lf 1112477078420455438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843409) (lf 6493974566855176880140) (lf 1843409) (lf 1843409))) (node (node (lf 147336437276682) (lf 3178821) (lf 147336437276682) (lf 147336437276682)) (node (lf 12416589993) (lf 8486457120597125791768) (lf 12416589993) (lf 12416589993)) (node (lf 7822338331541218279556) (lf 792723702357032996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742819) (lf 8191075022739054264334) (lf 7315742819) (lf 7315742819))) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645491191848) (lf 1134993975838375966) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7449862223) (lf 114354578571315) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171696) (lf 792718201510559770) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 34636696870927) (lf 917515) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120639529) (lf 806234502379896840) (lf 8120639529) (lf 8120639529)) (node (lf 123159665246360) (lf 7674566185375712411656) (lf 123159665246360) (lf 123159665246360)) (node (lf 17114816731) (lf 122056797306916) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597575) (lf 3277083) (lf 8707863105269526151228) (lf 1597575)) (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 1112503466699915278) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8781388846397831544844) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598986) (lf 3260747) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477220814650114056) (lf 13153894451) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68726792478765) (lf 122055320911886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (node (lf 417827) (lf 7822257251347178405932) (lf 417827) (lf 417827)) (node (lf 1008921229322191048) (lf 1062963869255565392) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023635) (lf 8191291202118238208026) (lf 2023635) (lf 2023635))) (node (node (lf 122606218076311) (lf 107213927350316) (lf 122606218076311) (lf 122606218076311)) (node (lf 138001528610971) (lf 1112503466297262088) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510305309) (lf 129751499767816) (lf 6510305309) (lf 6510305309)) (node (lf 1139548161054703804) (lf 8707745998485074772004) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 8707863116264642429008) (lf 2617368583)) (node (lf 11745419427) (lf 138550948364346) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 1112503467505221658) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 846753700457709580) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946361875) (lf 3178845) (lf 1946361875) (lf 1946361875)) (node (lf 26941189316623) (lf 7822257242551085383708) (lf 26941189316623) (lf 26941189316623)) (node (lf 745539) (lf 16577822828) (lf 745539) (lf 745539)) (node (lf 1135037413930598572) (lf 936826793187917838) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946378253) (lf 3359103) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 9298059835337991585850) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8043744303020015894674) (lf 6936606350433440595976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 10737991712) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 92369177608216) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 806232303625043980) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690001951) (lf 999873890375745544) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833121) (lf 129754184122416) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 139652339056726) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7121298999747529801888) (lf 135800424022048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 8781713105571002810380) (lf 16040911075) (lf 16040911075))) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (node (lf 1071961176731410598) (lf 1026906484464451612) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794187) (lf 882808893070671932) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 6493992588950267789338) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 846764701413228684) (lf 13087653934) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466519) (lf 1144030862041284692) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 8707502788712033533960) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 8781532972581023940640) (lf 2023639) (lf 2023639))) (node (node (lf 8265006124671624773784) (lf 117658213859356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399599773) (lf 98415686500364) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194654) (lf 8190993956846249820172) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3547567) (lf 15972810822) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 8707800048277673082928) (lf 286739)) (node (lf 10773348923201055662114) (lf 102266124582956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362592303) (lf 16577052686) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 7674566187574735667212) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3293509) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 98417297113124) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992209000642732130) (lf 6493992582353198022670) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 101715631349897) (lf 3309935) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 9297942731852075089960) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 122057803939910) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 8781442897289941483546) (lf 1007715) (lf 1007715))) (node (node (lf 86441664369572614550798358) (lf 1138808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 9127780360) (lf 12416622761) (lf 12416622761)) (node (lf 745555) (lf 6493992579054663139336) (lf 745555) (lf 745555)) (node (lf 2072701) (lf 7231916400593078714404) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3522847) (lf 8191291225207982391364) (lf 1597603)) (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 806232304564568090) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 9395814412) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 927837191354310794) (lf 3211601) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 130304007577741) (lf 8486276978811053899804) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 573491) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429613) (lf 7674638246268285353998) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8043492070650799079562) (lf 3449251) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466531) (lf 954857687056285740) (lf 1466531) (lf 1466531)) (node (lf 123159329751240) (lf 1062971569863491678) (lf 123159329751240) (lf 123159329751240)) (node (lf 1859795) (lf 8781650062872800903194) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 1026927929504596020) (lf 122606218043535) (lf 122606218043535)) (node (lf 1126003273486450842) (lf 1112518859460280328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389402709) (lf 7674638242969750470664) (lf 8389402709) (lf 8389402709)) (node (lf 14093884494345342271550) (lf 1062939679261245476) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 138551351017536) (lf 15503515783) (lf 15503515783)) (node (lf 12953575601) (lf 1071955127940530202) (lf 12953575601) (lf 12953575601)) (node (lf 16443547813) (lf 8191237151226128269324) (lf 16443547813) (lf 16443547813))) (node (node (lf 3557007385) (lf 3293533) (lf 3557007385) (lf 3557007385)) (node (lf 61026049777679) (lf 9297996768450533867548) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 1112496871911751728) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 8191291195521168441358) (lf 1957999) (lf 1957999))) (node (node (lf 270365) (lf 3473791) (lf 270365) (lf 270365)) (node (lf 466967) (lf 9298194943326812946490) (lf 466967) (lf 466967)) (node (lf 7852433477) (lf 8190984947447971807240) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 130852622024736) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625612834976808796184) (lf 109961363914776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 1112479277309526028) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 8781587002582412951560) (lf 69825364451359) (lf 69825364451359)) (node (lf 17047716064) (lf 114361826410556) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 900803497552822404) (lf 3359035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92919941079177) (lf 138553498501216) (lf 92919941079177) (lf 92919941079177)) (node (lf 811075) (lf 1112511164489383968) (lf 811075) (lf 811075)) (node (lf 15504023753) (lf 7231817309306648477710) (lf 15504023753) (lf 15504023753))) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (node (lf 1071961176664227982) (lf 1035913684256079900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432077) (lf 107764152582212) (lf 14027432077) (lf 14027432077)) (node (lf 140203773255855) (lf 8707601877799440515098) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 103364630364300) (lf 13087752250) (lf 103364630364300) (lf 103364630364300)) (node (lf 1368215) (lf 1135033558257041510) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 6493947543058389352456) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 1071944679626948640) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 10469965852) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 936825696293617676) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 129757271130206) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 8781713125362212110384) (lf 1106053)) (node (lf 99517145063587) (lf 117659287601196) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 882803942785318926) (lf 4228341791) (lf 4228341791)) (node (lf 6913024035) (lf 90169349013516) (lf 6913024035) (lf 6913024035))) (node (node (lf 918828892453707914) (lf 3227975) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 33538393350157) (lf 6346436651858344083484) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 999897534573559844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943843) (lf 8191093037137563779086) (lf 16040943843) (lf 16040943843))) (node (node (lf 828750302635278472) (lf 3539313) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 9297996775047603634216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040714383) (lf 135805524607046) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 7674728324857902694426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282395) (lf 17047249022) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 846775145363636232) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 8707601867903835865096) (lf 14967070931) (lf 14967070931)) (node (lf 8389500989) (lf 8707655926492527198244) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 13221568645) (lf 3326241) (lf 8781650085962545086532) (lf 13221568645)) (node (lf 2751782947) (lf 125356405981236) (lf 2751782947) (lf 2751782947)) (node (lf 35738356260897) (lf 882803943590625306) (lf 35738356260897) (lf 35738356260897)) (node (lf 13134604257418382426180) (lf 130851279847436) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 221203) (lf 3342673) (lf 221203) (lf 221203)) (node (lf 130304812884109) (lf 9371720694350722990108) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712329) (lf 13959299123) (lf 1712329) (lf 1712329)) (node (lf 13429788191944845590572) (lf 7231970431693979353102) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 4094074917) (lf 9297996778346138517550) (lf 4094074917) (lf 4094074917)) (node (lf 6107619411) (lf 1071986461673111660) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 7231862355198526914592) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 105560633008192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 806222408020246540) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846489043028) (lf 7231970428395444469768) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 17114816703) (lf 8781587017975575740452) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 747680011046158471) (lf 3178801) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26940786663433) (lf 126457259802696) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559225) (lf 1112479278651703328) (lf 12953559225) (lf 12953559225)) (node (lf 134705543946405) (lf 999876089399001100) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1243022086335823890) (lf 3277151) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 97318524477583) (lf 954848890426392604) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679499) (lf 936845487502917680) (lf 1679499) (lf 1679499)) (node (lf 69826572574823) (lf 8781713106670514438158) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4093878285) (lf 13087506460) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123072213014) (lf 8265042170506912530496) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295916741) (lf 6051171642093026263048) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 8191147090228696973344) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516209176) (lf 92369446043676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714816837451367415836) (lf 806241099718197260) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 5903597691702104670220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17047486656) (lf 13153910852) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 900812294652502148) (lf 3277117) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11342766217) (lf 139653278580836) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 1071944680231256096) (lf 1613893) (lf 1613893)) (node (lf 15436906696) (lf 8707556835206096961550) (lf 15436906696) (lf 15436906696))) (node (node (lf 14429642887) (lf 3539303) (lf 14429642887) (lf 14429642887)) (node (lf 62125695688749) (lf 1144000075715706908) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 999906881429028932) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 107762474844186) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 52229017165851) (lf 13423370312) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515577) (lf 1144052852273938552) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 8191047997842755108872) (lf 14430052505) (lf 14430052505)) (node (lf 8523833435) (lf 8707863089876363362336) (lf 8523833435) (lf 8523833435))) (node (node (lf 11208532131) (lf 95668115193886) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 999876091076919308) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510223393) (lf 7231817308207136849932) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 8707709976285125509168) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 936852081955356732) (lf 1597573)) (node (lf 125905692598437) (lf 11543642156) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 78073312100366) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 738667309400621068) (lf 15369789603) (lf 15369789603))) (node (node (lf 43433863667727) (lf 3490121) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723173) (lf 9371702679952213475356) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 11812134960) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 103363622961166) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 85232590831888008332066826) (lf 3473779) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105564995961000) (lf 9371900844932887904296) (lf 105564995961000) (lf 105564995961000)) (node (lf 1513262256791076936) (lf 999913478498795600) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 936833390257684506) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282383) (lf 878300894926897196) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 135798813409288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 107761266884616) (lf 16846119067) (lf 16846119067)) (node (lf 16980549869) (lf 8781496945983028166692) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1071971067906097222) (lf 1105927)) (node (lf 6912598055) (lf 139650057355316) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779568160) (lf 84670381867034) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369789637) (lf 8191147079233580695564) (lf 15369789637) (lf 15369789637))) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025420) (lf 783712104586002460) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647235) (lf 14899634270) (lf 647235) (lf 647235)) (node (lf 139104127590605) (lf 7674728318260832927758) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (node (lf 134702591025317) (lf 1135002771931463726) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 8781388857392947822624) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 125357412712548) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 806229005090111500) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846488993820) (lf 8191237149027105013768) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 140204578824415) (lf 107763951239216) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188989885655097350) (lf 3391797) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339370061833) (lf 139651399532616) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 16577200160) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 8707800028486463782924) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 131403519221903) (lf 9371909845535072895004) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695883) (lf 1112511165563125808) (lf 1695883) (lf 1695883)) (node (lf 69826438324271) (lf 7674566195271317061658) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88521223397517) (lf 13087604776) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 1026937270790029396) (lf 1515671) (lf 1515671)) (node (lf 52232641470535) (lf 7231763262812585050120) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 8781496943784004911136) (lf 974951) (lf 974951))) (node (node (lf 123708011454621) (lf 102265050841116) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 882782497342382092) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 6936615359831718608908) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 130855037943876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155211) (lf 3375425) (lf 1155211) (lf 1155211)) (node (lf 101716168319113) (lf 6346382606463792283672) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459221260487139394) (lf 11006828580) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15436677288) (lf 6493974567954688507918) (lf 15436677288) (lf 15436677288))) (node (node (lf 2214797321) (lf 3195245) (lf 2214797321) (lf 2214797321)) (node (lf 62125695672361) (lf 9297942726354516951070) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465167) (lf 1112518863486812228) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946225) (lf 129752707727386) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 52229017165839) (lf 15033983072) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 1112467182413004808) (lf 4362543145) (lf 4362543145)) (node (lf 15101141145) (lf 87970057289736) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 103365099356196) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139809902627) (lf 94569274638376) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905906333) (lf 1071955127001006092) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321377) (lf 8707556834106585333772) (lf 15101321377) (lf 15101321377)) (node (lf 3326221) (lf 8191237171017337569328) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 1062946276331012144) (lf 548871)) (node (lf 55528894308389) (lf 11275206696) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 806234502782550030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101206689) (lf 6936696424625011425292) (lf 15101206689) (lf 15101206689))) (node (node (lf 147337511018506) (lf 3195205) (lf 147337511018506) (lf 147337511018506)) (node (lf 11879653513) (lf 954846691403137048) (lf 11879653513) (lf 11879653513)) (node (lf 8412634141899923931268) (lf 1112485875990003748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8255283307) (lf 8707583856803861233678) (lf 8255283307) (lf 8255283307))) (node (node (lf 88520954929289) (lf 3162479) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914795126824) (lf 9372080983420424912926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6375989263) (lf 114361222430790) (lf 6375989263) (lf 6375989263)) (node (lf 1657386792661942320) (lf 7674638252865355120666) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 52228882915343) (lf 1138800) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639513) (lf 1112479277041090568) (lf 8120639513) (lf 8120639513)) (node (lf 123159531028632) (lf 8191075019440519381000) (lf 123159531028632) (lf 123159531028632)) (node (lf 17114816699) (lf 129753378816036) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 3326235) (lf 936856480001867844) (lf 1204363)) (node (lf 6641602578041397330052) (lf 105564793733166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 999897533097164814) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 96766418878476) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 783713206178758790) (lf 3293515) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577765) (lf 7822194192156302082076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1477224663142137864) (lf 13154803780) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 68727060930661) (lf 129751902421006) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (node (lf 417811) (lf 9297996777246626889772) (lf 417811) (lf 417811)) (node (lf 1008921229322191048) (lf 1112518864292118608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056419) (lf 8707800036183045177370) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031887) (lf 107213927415852) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221082) (lf 999897532694511624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8389353557) (lf 130851011411976) (lf 8389353557) (lf 8389353557)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3408169) (lf 8781650092559614853200) (lf 4764852231)) (node (lf 15503515811) (lf 125357211287616) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 999897533902471194) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 8191201122429109239820) (lf 15906676933) (lf 15906676933))) (node (node (lf 3556974611) (lf 3195229) (lf 3556974611) (lf 3556974611)) (node (lf 34637904994319) (lf 8412553052910864777244) (lf 34637904994319) (lf 34637904994319)) (node (lf 876611) (lf 15972810803) (lf 876611) (lf 876611)) (node (lf 1067481769849749676) (lf 999877188910628878) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675319574692) (lf 954865383100809274) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528777241) (lf 94568200896536) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 720652914179440652) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 1062924286098456584) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833089) (lf 130853695766576) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920724719606218145800) (lf 126458870415456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 936847139521822752) (lf 565315) (lf 565315)) (node (lf 15504007335) (lf 84671925010446) (lf 15504007335) (lf 15504007335))) (node (node (lf 10671562903) (lf 3424613) (lf 10671562903) (lf 10671562903)) (node (lf 1071953480082833550) (lf 1026906485001322524) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8634058124478226382986) (lf 103358791122995) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773485231) (lf 7231862351899992031258) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87971467575436) (lf 12080734260) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564839) (lf 1135023662652391508) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 8781289765007005958152) (lf 14967038103) (lf 14967038103)) (node (lf 206716307161204) (lf 936836688792567840) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100906021037) (lf 135799081844748) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161129118) (lf 8707502790911056789516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3383707) (lf 122059750096976) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 8781587024572645507120) (lf 548883)) (node (lf 10773348927599370608674) (lf 105564659515436) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 1112485874513608718) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 8191075021639542636556) (lf 7181475939) (lf 7181475939))) (node (node (lf 774704907278172292) (lf 3342661) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350181) (lf 8264852999531353325596) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 135800692457508) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 7231862345302922264590) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805780617) (lf 3441009) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783085) (lf 7822230227550390878248) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448463) (lf 122053777408070) (lf 14027448463) (lf 14027448463)) (node (lf 1007699) (lf 7231970438291049119770) (lf 1007699) (lf 1007699))) (node (node (lf 86441664369572614550765582) (lf 983107) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416622745) (lf 16577003528) (lf 12416622745) (lf 12416622745)) (node (lf 1007707) (lf 7231862342004387381256) (lf 1007707) (lf 1007707)) (node (lf 8389615725) (lf 792723699068698660) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 8707800059272789360708) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 806234503587856410) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918501) (lf 114358605185036) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460010125) (lf 774704905331245084) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 1466438) (lf 1646789) (lf 1646789)) (node (lf 13429788193594314408036) (lf 8191147080333092323342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 8043618172539944263818) (lf 3473785) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466515) (lf 9371900847131911159852) (lf 1466515) (lf 1466515)) (node (lf 123159329734856) (lf 1112518865231642718) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859763) (lf 8781713113267584204826) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592719) (lf 107214464221236) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 1071955126732570632) (lf 1548349) (lf 1548349)) (node (lf 6510256157) (lf 8191147077034557440008) (lf 6510256157) (lf 6510256157)) (node (lf 115457101795695841518534718) (lf 1071946878650204196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 116561655005256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575585) (lf 738678303241830432) (lf 12953575585) (lf 12953575585)) (node (lf 15369543845) (lf 8707745985290935238668) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704491033) (lf 3342685) (lf 5704491033) (lf 5704491033)) (node (lf 61027123585039) (lf 9371783744745506291740) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679555) (lf 98418102419504) (lf 1679555) (lf 1679555)) (node (lf 62129856929895) (lf 8707800029585975410702) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 33537319477261) (lf 3539327) (lf 33537319477261) (lf 33537319477261)) (node (lf 974905) (lf 1135009369001164858) (lf 974905) (lf 974905)) (node (lf 696389) (lf 8707493781512778776584) (lf 696389) (lf 696389)) (node (lf 16980549813) (lf 7231916398394055458848) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884652056) (lf 123155503644696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810909) (lf 12013633548) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 8707863076682223829000) (lf 69825364418591) (lf 69825364418591)) (node (lf 17047716032) (lf 122058407919676) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 900812293645844612) (lf 3391803) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11342766245) (lf 139653010145376) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 1062947929088426016) (lf 1614019) (lf 1614019)) (node (lf 15504023721) (lf 693632412638461966) (lf 15504023721) (lf 15504023721))) (node (node (lf 14429642899) (lf 3424615) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 9298194926834138529820) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 135802839941188) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983758) (lf 8781388854094412939290) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 103364831715468) (lf 12886040640) (lf 103364831715468) (lf 103364831715468)) (node (lf 2023591) (lf 9372081023002843512934) (lf 2023591) (lf 2023591)) (node (lf 14430150809) (lf 7231817306008113594376) (lf 14430150809) (lf 14430150809)) (node (lf 8523849851) (lf 8191291205416773091360) (lf 8523849851) (lf 8523849851))) (node (node (lf 2617548835) (lf 138548935098396) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472885) (lf 1112503466565697548) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 84671790792716) (lf 6510338129) (lf 6510338129)) (node (lf 3260681) (lf 130856782774366) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 882808885755805756) (lf 1138821)) (node (lf 99517413499043) (lf 123156845821996) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 1112496869630050318) (lf 8523341883) (lf 8523341883)) (node (lf 7181459491) (lf 6493992581253686394892) (lf 7181459491) (lf 7181459491))) (node (node (lf 7527046286980775231620) (lf 3375433) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59927477755949) (lf 6862945485923151052828) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821735768159698950) (lf 1112518861339328548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 8265096200508301541416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 130853897093190) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8191237158922709663770) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326811) (lf 83570400452632) (lf 122606352326811) (lf 122606352326811)) (node (lf 864792845361676440) (lf 882803942382665736) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16846151899) (lf 8781388844198808289288) (lf 16846151899) (lf 16846151899)) (node (lf 14020088513050675347516) (lf 8781442902787499622436) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3391779) (lf 8781713136357328388164) (lf 11074117765)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (node (lf 35738222010401) (lf 1112496870435356698) (lf 35738222010401) (lf 35738222010401)) (node (lf 13134604257418382426148) (lf 7231916387398939181068) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 679955) (lf 3342675) (lf 679955) (lf 679955)) (node (lf 846773498580074636) (lf 6862972507520915324956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399305) (lf 13960110160) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314358828) (lf 846754799969337358) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (node (lf 7852171301) (lf 864786793483468846) (lf 7852171301) (lf 7852171301)) (node (lf 102157552558725185994768402) (lf 1112519965682810988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 7674584212968361459744) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104910) (lf 1008916274136809483) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 639588120886624268) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567305452923551772) (lf 846751501434454024) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 17114718431) (lf 8707863092075386617892) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 13422690376) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557105825) (lf 10737836064) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 1062926485121712140) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1243039678521868306) (lf 3318163) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 131403519221927) (lf 954848890963263516) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695939) (lf 1112503468981616688) (lf 1695939) (lf 1695939)) (node (lf 62129856897071) (lf 87971265249306) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 237581) (lf 13087522846) (lf 237581) (lf 237581)) (node (lf 1515699) (lf 900825486107148352) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 78074452492296) (lf 16443416773) (lf 16443416773)) (node (lf 1135041811574325428) (lf 8707655924293503942688) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 106113677910173) (lf 94568469331996) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 792710508217499660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 6051171644292049518604) (lf 140202833862875) (lf 140202833862875)) (node (lf 16913268928) (lf 114362363281476) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 106507) (lf 3309885) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 138553901154406) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 1112519960582537248) (lf 55531042054213) (lf 55531042054213)) (node (lf 15436906664) (lf 8781343811501069385742) (lf 15436906664) (lf 15436906664))) (node (node (lf 7895918115861830975622) (lf 3441003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 1134992876326813724) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 999906877402497092) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 10335338522) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18144022421519) (lf 14228676692) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543157) (lf 806221308240166920) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 8707556831907562078216) (lf 15101239497) (lf 15101239497)) (node (lf 8523833403) (lf 8781650066171335786528) (lf 8523833403) (lf 8523833403))) (node (node (lf 15235063971) (lf 117658348077086) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 1112511163147206668) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585320401457250336) (lf 693631313126834188) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244301) (lf 8781496952580097933360) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 999902477678067772) (lf 1138823)) (node (lf 99517145063557) (lf 11543707692) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575611) (lf 135799216062478) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 7674584201973245181964) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961448981879698046982) (lf 3162443) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 6420241642551826022428) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 16577331248) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722712109) (lf 107761669537806) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 85232590957989897477251082) (lf 3506547) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105564995944616) (lf 9372080988917983051816) (lf 105564995944616) (lf 105564995944616)) (node (lf 1513271052884099144) (lf 1112511167710609488) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007219) (lf 999883785980395546) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326799) (lf 878304193461829676) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751532957909018) (lf 936823494652878856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126021967331868826) (lf 9127378952) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980549821) (lf 882795691616272420) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1062971565098647622) (lf 1006706695)) (node (lf 11745435815) (lf 105565599039546) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779502624) (lf 936833390257528858) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369789605) (lf 8707655913298387664908) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161207443) (lf 3473751) (lf 14161207443) (lf 14161207443)) (node (lf 1062952877763625100) (lf 783712105122873372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 745551) (lf 15838576691) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 8191237152325639897102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946378253) (lf 3441021) (lf 1946378253) (lf 1946378253)) (node (lf 846777897163571364) (lf 8264979113515059462196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 6051162634893771505672) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 96767761055776) (lf 8389566565) (lf 8389566565))) (node (node (lf 53328528793629) (lf 1135032463510175844) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 693631316415168524) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 11811733552) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1188989886728839174) (lf 3522869) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 89462576903014139050622984) (lf 123159530176596) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953526449) (lf 1112485875721568288) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219110) (lf 8781587004781436207116) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2080579607) (lf 3539297) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 1008892085954936860) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 1062947930162167856) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 8707583863400931000346) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914654638235) (lf 11543863340) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 1035944470581657684) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 639585918575034376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 7674728328156437577760) (lf 974935) (lf 974935))) (node (node (lf 123708011454617) (lf 105563585773596) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472891) (lf 882803942651101196) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579599) (lf 7231763265011608305676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3252619) (lf 13959299142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171595) (lf 3440961) (lf 1171595) (lf 1171595)) (node (lf 12416524453) (lf 6641530511643681980440) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 16577232932) (lf 125908377247941) (lf 125908377247941)) (node (lf 15302459560) (lf 7231844330904412749838) (lf 15302459560) (lf 15302459560))) (node (node (lf 3825475609) (lf 3244397) (lf 3825475609) (lf 3825475609)) (node (lf 62126769446957) (lf 954849989938020382) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 1071964475467087940) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 130852219371546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 52231030448159) (lf 15301959780) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543129) (lf 806229004821676040) (lf 4362543129) (lf 4362543129)) (node (lf 123159665344712) (lf 6493974564656153624584) (lf 123159665344712) (lf 123159665344712)) (node (lf 16980599003) (lf 107763145932836) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528088969251) (lf 95668786282536) (lf 55528088969251) (lf 55528088969251)) (node (lf 7084401006900703232156) (lf 1112519959240359948) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 8781343810401557757964) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 8707746005082144538672) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p44180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240448588cb235e3d6c30191aca35f12fc2fa814d0b7146b62f385e50b2e02a4056805300a20b848b387d0a32713e47f084fb234a464c03f84f50c0646b405480ad00a6014416191af0f6e0b842f385e50b2e1d943e88caf22cd1f463b281e902221f441b9871f0f4946be26184c1097e346c8218d1722ce1acc0f481e711f623f447f80f9026a057449a8937124a3c8c40f8857101e02d406a8309076204828d6cfe3230e38b28c9c4f9097e3d148c991ad2315464e7a284c1234a10e48c986b3235e13d42fd87b70bce138c8db51938bea464a8dbc43909ea23f449b8857236b0c248d9c2c30de946c62fa91a0a32746948c951af89f6130425f90430d6646b62fa8153235724048d4d0a90b71469e2fd85e6a2ff130c260917ea34b3f2c8d1c2971fc5465e03e9196a343054c2dc519f88de13c401c864f090d467603f9196a33701fc81082ef09ea395c8c4893710ae0c2418582c304a202bc00a80230096371c12c80871f5a1fec46b887702b646661eb8331057a089a8cbc04b015146560a78088a32740840ac84fd1d9201fc27a84bf0b72233446b885923230c2416180aca31f1edc811518b898240fc8c5901ea31b13047b58f5b23170a5c35951898fea23f426086b3010e395a8c3c4c122e546163b287610bd5460e26884cd23031d943b085e0a2ff3dac8b88e0a9db7067c0d48edaa2fb04e48ad80b5226120964858824a2f71edc2f35179806a01c28bbc79b0f3e1cca8bac24b05c945ce8b18086a2e31e54150815b22df1acc8b6d071011145ae3599169a2a223328b3c44f08c20dca8b2c32f065a00ba8b1d0710d65458646b8858a2bf067c2f1515d916a233c28e84bf0b6d009e013801909e6025a8adc077029202128acc199033a0dca8abc239209d45562fa8522a2a7022c83886b0a2a3235c481514f89e2025a2f4c03b091117962f484d90bc9453601a84b10911452e3b7875b0db21ea28a4c329071e0d0a1d3c32b074d451e30487d68fff1ffc49a87e8a28b19a412748a99152132a8a1c88711594506043913f8a3a445e3fe887b11690e9e21483a6928b021c3fb805f0fdb24943f644e5a22e25121cec93711f906de272808109ba01fc2f385e10ace06da08cc32302320e7289ec323073944ee4a38944a273164c0c3811ca26f02d408e5135a256021a899c801110f24dc4435131823a44be83a87f2a25b021423c912b8ffa21ec4475129912a2494401512791a224d4455486d928e21b24d5c40b081a26aa3b5c7590ed5449604083e387c64352891c63b0e6514ce07185330ac144861fe86c6a23f12d4292511d821e01b2883c3210e7a1d641bd9106a23710bc37948b98eb21cec8358769222e22e2843c26106aa421c42250c18e9e0d1242fc18d06aa430441547e58fca217a88cc32907de0e2c3a78342a22f251c493510f870a1d648875115a21a099a425c9131095444e43f892b925a24aa888c1050fc624c21a3c329068d443e1338769221b212c489892ea2170ca41c58342a2133cc47a5829f1c05441e3b4833910ba24a20dbc423036106ce0d98369036d44160a18deaa207073c3fa9101926e20c2440c7e5110143fe87f8104903324b440c4917917e23c648988f08fcf1f9c48b871490bb24f442e48618fce21841aa4849925a2122475c94711d543fe40c892d10fd24464898910a1fb1dec39950e3803e005c87150fb8ea60d1287cc49b1735206e1be823704c221143f3884f05a11f8e3f1881aa1ef128487850f586561d843c38732a1e73e0414f8fe2a1e312747ef50ef8936367a1a0c32906810d161948344a1db3dec7e2829f1c4d43ae1508fbaa1d3104c873c77307370c8c1cd50e5897601ba871c4bb00e143861028260a1bf23ac4a38844a1bb211486dc94711710ba66a58d4709363522173c2e706ce0ba286cc1f5049d435e44588119216204219fc329067d435619587810759434e19583a6a1a31d343d250cf881a43362208355210e21f275ccde502b63ae2865c03720dd432622f844d06e5431e03e82b309e600dc04950c591fe22264928888a0c300e483050c390a243064968862a17f01f401c84f1012542f61c8839503d142ee1528092a17301fc05550b78522021c85ac30721671fd449b8856a16301fc05480ab00de01b4079842d215f0e54833506f80fa41ba3efc0870fee1f7c444847aa15b16e4855c7f92153242c46550a788ce18c423d50a58d1e139a851c46708f6083c446884191ae2102850c54f0b75427e2ca8732a13b0b2c848509b8a1e14a284cc59909cd41b6836808780ee021a84bc259212b1274849c04100bd424603c80a2a11f0a1c037508d8abe422e38a88bb127a2462448c9351121422637e86b0a10f251c43042ed88420bb2842c27900dd420e07e81cea103011c051507f850201ba83ec4eb20f7143429450798fe641de49a87fe820f041c1b95075926a207a839c821126e2002838c90311ae1fea837c4ed012541b6106883f8fee14be492883e8a5b143c05543538a5a1334297434d869a0d4c21e506b8a66157a834c5110ded419e3b1824306e5419628a80aea0c70fa40b7506189e2121a82fc40f038a110282ec7610dd6416e125866aa0b31b5c11e82d0a0af15a40758586a0ab183431b5053850a09cc1b9505186ee0ec421d504f8c1a197a826c213043600ba3b3c7590ecd) (q (ReplayFast.packedGroup 6 0x24047098bff1aa224dc485843910ae21d4184830b07ae0b0c1288259066202bc71280150046014c908c4b5045a19f431f866aa41f13048b6d16d0d6546c604e84f723623f32901c64f04591f460cf86030fa146c604e92032362027427f84f72422027427f84f71fce027427b85011fd6483c90a47d180fe02a402880530f6e1f442f2876522cd485604e84f7240a01fc27a80ad058613041848857126e23f47f492138f2a1aca3e8c07f015a0b84054805100a6180c3db91d70bca165c3e848ef925a23ba908c19f1fcd216e43d885aa41f10cc8d8920d8c06468a902c2971fd146d629c8732a35746ac35951b1813a13dc8d88fcc9233246438a51b1813a13fc27b8fe7013a46c404e920502a646d40b88297098212fc3ca86b311fa240449b890b106221d446585bb08720f5c06881cca36b054c27a82970a0213dc26084bf1fd646d427b85011fd6482e2fd92098f1a47b28dac6b311fa240449b890b10ae232c2dc85ed08721edc2f384e32369481e011822aa40b027427b8f46a40713dc2818ea2a36313dc7f451938d6623f449b91b0a187130c04442d3827610e426184bf052a464c3fd87f30fea235c49a893710b2207c41883090616047408f81cd046e104c05c838306aa430c169520189fe3f9a8ffc4990cfd47f63db84d109a645ec8e686ef0336092c8b351fb810e44ac25e84790b5a29a204ec09d1f9547e62db91f7a35e22b28eec8fd126e22b28dfd1bf0de902768ee809c901b24dc406511f89da447a8fac4b506a547ce27484a90a4947c63fc91ef9066075244cc92d113147b63db87cca3d70364407c925101d47a640f8935110922f649688bca3cf08fc17243a986560ea28f2c0fd226e07348f1c81f126a20ba8f0c7b70bf61f328efc04b217147763ca8fe2a34f1edc8d351db809600c4037483590f620d28ecc6970d2a1cca8ebc19f22f5474e03f80aca3a310e40e851bda2ce1f5a8dbc46f006a12c4243518fa31640f42829038a31713ec27c9040813b02747e54e0b816a035204ed18f013a0a341478297237a46da04ece0b09ea12fc8dc91d109da474c283809d231624040ac890b119616e42dd85ed0a9e149c2549028813b02748e891b923ab13b427a86010a55474e27684f5098212fc76486b31202242c46581590b7216ec2f6854f0a4e12a475d51d1a31e3f7a8bdc60322f5473e3e085e6a39b1edc37a51c5857a2aba8d1c7b70fa9027604e81531e8946263c083a8a2ff11cc399409da34645fc7a284391c16463c27a84c123123f8c7ef86b309da23f449b88311d4202748e25189887213048c4517fa2fe46dc26184c11fc61acc48188d70ff6022471651cb872611928b6c4c322d947268b381e8a377182c2954e0b9c1646ec8c791c91fbd44de26184bf226d4726276860b223f13d488f51bba376408472291c38532461a8dfc2c308660c228ddd1b723730bbc8d6c2bd14394696219901d83ce447c03f819f01520084056860109a2179c217816d02660cac76dc7870751382e03f918f05de130476d8e0b2042407427691a50d66240448588cb235a04d48c651ad89ea12fc8d6519b8bda16e2705cedb231e0bbc705813502a601fc7b3919189da46360488095006e0ae2705d18f1db646fc70584f5097e3d1421c918d02e24644276919b126e231c8d6d1c30b71466e03f883110ae07340e88309058614b402585f101fa37128ccc1d1106224dc46385b8a32310e48df84c1207240ec359919911f946367a28439231e3b6c8df9190a3130c2442b893711fa46b276dcfcb1db645fe0a9917e9db746dc70584c30982463421c8edb02e246248c586b31cae02243fa9199926e20c42f881d0a31310e447e893710620744261890311ae1fec04485f11ca93b6e8db807f09ea13048c4893710ae0c2418582c3015e0054011804b1db609448db82ef09862404481890b11ae21d43fd80891a9209648cc8e1c9db71acc8cd4e0b80fe463c27a8e0b237604d476d8f5b203a13b40488015026e02a40d48f109db746ec8dc814102963b6a8e3c0a9002a02428ddcfcb1c16463c27a84c1237e46e40b881a91e8a10e48dd8f211e3a1acc27688fd126e20c48e2c1d1238717b488f51bba31e46fc26091ad098612fc8dd51c18a8e16ea8dcd18f1c1646fc8dc8439232146fe146828f052e46f67d690cb2075464627a84c1235a01fc47e893710ae46428dcce0b231e13d47b384ed232b17fc2954e0ba32a382c7ad81511c89382e0ad814b1c15465626184c1232a4084722829922dd465626184c1097e46dc8ca8171035246e46fb8e570d6646ee47d8935103e44da8dcd1b7231a130c26084bf01121fec46b89030d6645f47905195a32a46de14b82951cad46568c684391c5a461c8cd518d898646348b68e0a8ffb21ec3fe518fa31e13f47505193898646528c7d18f09f2464c0cf8fe0a327463c8d284f90982464c80f90211eb606a43598f111202242c465813d097e17d42dc51b38f621bd2419c90b106546c642b8308a3273d148d284c1232646b28d7c937118d464e480890b1196464a8d6c6b31fc5463e27e84fb234a13e427a84c1231e3b2c7648ec71d6e1edc35988fd120224dc48588571196464c74086030bce138c27a91b3061210cc3ea5193897e46c28c7c4fb234a13e427a84c100fe464c80f9021204633ac674918f0d66) (ReplayFast.packedGroup 6 0x11bc241448b88de122a244c46f0911121e237848683f30cb40fc40a980fe02a2296c07f0a59024e03e8092812301f404845698eca15a2055c5150155242e237906091ab242c46a513180ee04fc05a9131011546f644387eaa3770b541b9490d91ae24328afc51322bd46e631e864b0e6546c60fe80d4a35b145416e86f2a35711748c9501d89764072051c04700f211a43f588011126017402f80a1014612440708419210f08dc84351a5853e18c43ef519980f21fac400805d014203e40b881e2a32701348c9519588960b6c18e516d80ee45b28c9c04f06e5464634186e4a10f017c02e8383210d463e31286b6a1bf437c130518da18a1ac285ec49b217a147a3f8c87b0fe145b681090bd915a1fd40425021893e147a80ec10f00eb0a1c039c073002a01d276ec7950b7102b62b39166811302b40448fcc9a6717ec3ea4089811213dc3809020846309fc1b942298462006c11440ab80fe014c16f80aa91971d2c3d244bd83460dca056c089015a12f49008089015a12f47ef47d1a31e13fc2809046897b13dc27c8701207d02b627a807f097a067c054805100a602b480e88cb196e1f42465c6030112232c2808d291a56459c3ea86030f761ecc1b991bd217a1e9438d874b20b619da25ec4f5203a12f409a881f1db912f680e84bf22da05c425e85ed1e8e10e48cc87951fd11ebe25d806c897b4074699916d09ea06b40d787af097a00c48ef82df196e012c65d8d3586e60a24089806a897b407469992050f6e45b40d781a905de47b43c68d351e4e1f5423283930722463424c84af097a3c5269ad16d203a05c469a8f46a31b130425f85870cfe151c31285bb22df45a435a516d8f5e13d469985fb00fe02a400a87b70bce13442cc816901211ebe80e920505de0af43d781a9223f05ac4eb47af89ea34cc80e920505de17ec3db86cd0f5e47b2880c28906e542be4938766a04b0b0c181486986aa220c434501d811213dc56a4821926e208276ec14702a63b72545c39108c91ebe2df91d30bce056417085990b2e0af4869816b0f4a2a8c55a8a8b0e6a1d6c20e87770f5e2ac4770c94b1db724ac3b34ed983aa231e88088c69d73161c33f90af0ce9391e33f867d0c3619aa69ac43923ca3682699c089119613dc2808fea97ff00cc140823095ab1c047f148cb919640ec27d904291971bf4380903c903f01fc2cc81a91db518063008e07027a37ca300c151028a3b6204ec2991c51022604491b1013a207c77084ff204a180472348758fd61fd649b87f4903f46c45ff80891c5202247e88601853246e2169c46f0076121a044d1b1013a140c27f82ef10ea022476982d3026a34d475c42d3852e13fc28184f5103e1e542f6920f05a63792044c159011112f625f84bd0a9e16ec23c84c39196242c4454089a36202248ea809d0a0614048d8808910ea130c30084f509821edc8ca835309a2460c8bd85e1234615b40eb91fd15aa2b7c6148bb50b5a0a5c8b644c38c0213d476a8297098637a42768527098212fc3ca86b31202242c46585bb0a9e12a476144c39daa0a5c26184c10f2a45ba43ac0892362027427f84f510ea04d4699813500fe0bbc27a8d352376134469b81931db704b401080a89a6f056c0a38dfa9a6718040cf81e30a56180426885e30aea0d4a43ad1b1013a13fc43a8fed1db6447c14b85ed103d21d68d8808909ea180416984f52362022443a91d709a2465243ac4f52362022403f819f015201440298601013a140443a8d331a6e459c80e4875852e13d48d8808900fe067c05480210c021304295835309a2178c3ca86b31202242c43a918d07a60e64099857502da078a8c6c19f0c024692861c6050a5502268d880891dc3181488f4089813a13fc04482ef1db6398414a91ac9db70a5c8dc4d318f720b8437a4859884634c40dc4089a3620274280850309ea02242fc88589a6b13b403e918c90b30bbc42c8d3505a6054c0ad8dd49a6b04d403f8d352322240e0a989029a6b16640d4807f025a04bc2f391cf065e3b6a481c15b028e37aa42cc13510b2240c69a81531d1134d603e84ed0352471a481c153028e3b8242cc15302b6384a044d1b10bf246c488f8088903f130425f879523550b4e276852a811302248d8809d0a0613d448182d31bce3a1c14a90c308721fec46b885906120b0c2ff91cd09a614aa169c903011234d48d882ef05a6207a1d5c32b075534d614a8e32920746c427a85ff120614aa698c35d08c9240e04491b10f6e17fc4818439052e13d426084d3239a0b0c3e6878d2325240e14b80892362027428182ef1a62240c169c1a905a534c626184c122e23752481c297103f0bbc27a85ff0f6e179c2cc82d382d64712044d1b1013a0224281850117fe05c440f8d311ef23b547328d3503520b4a40fc1710986130440f81a922e237a240fc29709821e5435988fb120624d446b881f0ff6430c89b8dfea3e7207c06b893510150b4e1698f2e811346c40448bff89da13d48ca48fd88720c22044c09d0a02140c26184c1011237a48b88ed4811346c404e850109ea130c03f919d11fa3de47328dd308720a5404487fb11ae216443b830906160b0c1288259015e3ee400a802300a647cc2ff8bfea3e734dc1eb833124212ffe28084f523e640dc24e91fa91fb46c404e85010f2a0a5c27a919d00fe1304359920f11fa))) (q (ReplayFast.packedGroup 6 0x4c260439307a25611ea982d2d710014c0e34993018d221cca97fc753068d4bf60cb812ca5f702d409f8912a5f3124c16186590de54bde3c685b4a5eb11bc27784e6a5e7094402f42d389de0b4a968c50725a14bc6014822a85a7194c16952d98522096496c9092a5df124c8949080a5db0a3404352eb8b361cca974d17b05ba02ac0ce819922b2414c22e831ca5cf01043f987f711221fb4444849325cb424c23d847925c7183411c865f0e8a23b44688636a5c3109c46e52df90ea021296ec68f054e1b1a96dc291212e4b6643a8086a5af1fd404352d582ae153c4a352d3910e1fb493fd27f010d4b460c380a0a59f14548cb52cd8a9e035a965c7711146227a964d07921014b1e258806ca58b012c259911ca5871e7439952c18c8e453a95fc54f08f14af640087f501154aee32392b9895e242a95bc2ad217d4ad600a8486a56710cc0f452b18f1a1b0a957c38325414ab601d865309154aae30492a98fae1f54953c77b0f854a963bf8732885710ac3c387c2a247191489148a18c6e239445052a3899a136c36352a191e220ea94fc0a900a20dca94ec78d0b754a6e2578486a46314249185299904a132a94bc467008212743f0888f08f14a5634786c6a527144c2f352918b2622a4413811ca51f49e4946c6930d224a2e2aa85570e6504862c88120a513162c2db4107821a041a943c88f250b1ff4042528389224a0623c8891110949fe24e9093040a11ea93ec6490d8d49ee44987f5010949e627786470d8d496692c926aa4ef00dc152808ea4eb0a0403552738bfa179a938c53d018548be48e87b7245d49be3db85e0a4db18242c3526b816a050c08e526981da03c40175267a0ee0282932c825100a0282931c251063949861288306a4bf1d442ac525d8a9e208c83a8889118a485c92dc6a10b7549668f49216a4af008403652558ea215643968656a4a72214928c59110c542662889098a49f12c4242524d89c62472925c69d0b7549268de847aa48f13340485245893a11e2921c10f00e5490646285b6a47f1ac48629216a47b0b9c4ec523b902a241291cc64f229d48de152923584f60c7a919c4f100720242918c03f213948be27186eea45b1f0c3e7463f83ee18fa915c6090b0948a623181e8a44f17f42f15225850e0c72911c6f90bca488632c855b092d487e16180aea43b118c18e487390e6253a90dc6b30cab13242dc46438c86195439952198b32247290bc54f08f914de2a5855d016e14da90ac10100b54846006820c8fa71edc3e9520f8cb219d22d5c39d10ce16ac3595201a0ea1644900811ca40b20e44a55201801e218a8fec59123f702d409051e5896601ca8eac03323a9475e3d386e0a3ab09e403551ab889646aa8e7c2dd217146ce829831ca34b164c898518b807e02828c4c299010d18fe31f917d8cca188a8bdc2dd22db14548e9515784021f628a9c03f212144e60f9883aa25b1e1c21583a8a1770b2c84050b1830e244c835c0030141415e34182cb0dc9414615e89d6a09f09c41418372a04300fc3f99077212134c602590b0928f01dc896493d80f645f249dc07722a524de3b29056926b13dc8b6492d89ee4082492c4672349248e28a8d3092431a5c8d9491f8a22473248ec51122f5246e28a91d6923314448e745338ebe14ca489c07b2271241e3ae915691f301f485d48f78eba413a330c75d0cc1198e3ae86628cbf1d7432f447988ce11e223ec46708f911ee233847a873f0c8c1cf455f8ebe157a474c75f20d51da63ac87688ac31d7c2b047ab8eb61eaa3d6c75b0f591ea63ad87a8892f11a424b412180f6048208fc07b023d123e234848e892b11a424a449388d2124a08ec07b0239029603c80a486730c8419c409f80f2027a050c07901411246234849091cf102c828408580ee0212045c0770115237619591888fa3220c3e8481f8a26207a441c4f7231520de441883690e7220c43948539106214a426c883109920b6441882c903b220c40e48a3925a228a41cc92d107121ee49688e68fc321ec3f0487990f621e2421c87b1085209e43d8826902b21ec40a480990f62022433c93710cd004e49b8012907b24dc41e48c191ba230244ec8dd113907ce48981f291cb244c474489b9226226a470c93d12311f6e49e87da91af24f449d48d1927a2392437c93d10dd213e4a3884e9053251c414474991ae1d2243bc8d710ed229649288a4871324941c447dd924a1f7244ac9251129218e49a88628fb324d43ec48b7926a241a453c93511a11d264918748914b24843a44715923e1c52451c91b0e29228648e87148d1b23e4346489f91ee1a3230cc8e10c3114de45b853689972294265486b9146132a433c8a10995219645384ca90c7227c265438990d60e221aac86706a920ee43283549073218c1aa41f3907207ca41bc83b03e51f6e41b81f280271f6c00947e18fc2004a3eec7dd00251f663ec8012a38f057404884d10259420628180792101453e01a8486a29b11bc8a6514b80fa453a832c41b229517a623785e8825f0204097412b810204aa098c081026104ce0408132814f01fc053506180fe4192057c07f015d0eb619583ac8f871d843e1412d810204b22a2c4710a89025603e8094812f01f404b408f80fa023a242c46f0909030e19780c286870ca41a1505b8ec6416a335c7630cd5188e23986228907) (q (ReplayFast.packedGroup 6 0x458e8b1808aa8eb011c24854738b32065c2f15471a3fa03641de85baa8df1e542dd526b8b2249aaa36c515233951ae26185ba90f321e44675469904e233aa33c479098616daa32d1170a41421e01f91530142017c02e841901be0bc4843546389364fe2a30c1570109517e0208490a8bb450c23c545b828a02129bec0fd026e02d406b880b20ee41d49be52478062491c8ef538d89e64e32a2cc51523bd1b2e39c87668d8b1b1426986caa8af0164887481d820a17dc40e88dea8ab1664097477f81be070c082477d8efa1dfc273545388361ea2a28c2e1033a474aa27c49b0a391f7e23384a10fbd51363bb913ca8971dbc3d454498e9a43442778558a88f103c21e43fb87f64522a22d1130879510e3048580a8831304457851ea87f1c04496543d89fa147ca009090a86b1a3c36453498fee1fd444490a7269211eaa06c29f010d4fa62f7851aa4ab147412980e1286941a63db9068a03f4fac4964ceb9f9a50346758d9a9fe74fa49fc4f5b88621f0a675cf5b24aa13d427b84f909f613f46758ce91fe6407c8118eb705ba474c05581af035a50ee829837308be0c7292ad2551f9550e634094378f1a1b2292ad3951f7649540208499257e223c3f8805f04a23d047e882ad280950d62f7942ea86722bc9fc52559f76010424c92bf110a223c44487f1115e017402f851d01f209442f68499112212442ad84930cb223e434c84750b02495433b543190c623ec35948f9806e23e2a17c705121e50b647788bd0cbe1c4c2af542b91da197a9a4c0410fd6224c02e805f09260e0c9a44f5b9eb650ac27b8fcaa85750ac71453b58082162c9da542b8932507a423c261108e18daa13c5710a893d6e7dd8f5b284e3f2aa14c19f03d1509e24c804125aa381c95f8885111e222444887f1115e124c248805d00be147432c855b01f209442f684630fae16043ea86770ef6434435f831ea5ab119c96a542589c61b1a423c8d1108d508e02890c8a8431da4889843aa83f456ca0ed11727f1506e9f9851ca83304440848372a4df14449375417a4ce1fa2a0ac1450b2216da980c6cb0d8e1df498052fd8b324bf2a09c27b054e0c7aa08c6472529503e289819f015150362578fc8a817118ca04c19703cd501e23181eaa80b118c18f5403a4ce22aaa00c80911694ffe43188aaa7fb22ac83b918aa7f705cc05053f98bea14729fbc84312094fd6455851aa7e71fc445a53f18f6e17929f7c04126a54fb632982a709164a343634f5b89fa3d6a9f5c895115d4fa688b8084a7cf47dc2de53e58a26178a9f1d071010d4f8688b8086a7bf16444335291816a4a427adc4f709f213ec7ad90231fe63adc80f93dd833e45ea949c19f2525215683b8854a7b7008403853d98b3206e29ebc0f100a94f564438478a7a71a3c37a5133a26611ea9e8c64705714ebe3a993aea72f41dc9cb53cf88f6223444788410fe20834002805ea78312749e043ab8f020eaa9e6c2930d0621949b953cb84a20c629e4c7f100bd4f1e2fd8580a78b46ec9e1c1ad01514f0684b863124914efe001805aa77b186c3994a8184b22a029c3c5970b2a4e1a432d15110c94eee2cb84e6a77318c423e53b7808e140c05053b58b1e163424e849100ba038423c847b0922124c2a6860d21194ece12893b1897601ca9d7c22506814b0625992c0a75b1edc37753aba32e10b48ef53a98a2606bc8cb53a785960292993c131264e04b29d2c28104594276284909ca747153c95f84c325114e861bd8768a73f0db4172539d9116223c40887f127374e6c06b5395808212749ca539b800601729ccc0b526a94e5e0b8918aa72b4c849c9d1bd257d299e5288a63091a299a9c8c5130352465a9c7c8d70f2d4e361568092a71705f42f8933ca7131a54945536189e211bc03e81a90b3202a48e984e700420b649b08132a70f19043288732a70b1edc2f55383a152132a9c0d28926664dfe40488cea6fb00fc99b537b807e4c843f587e9104241dc99b537982e6462a9bbc4af09094dd6123861f03f14dce31890898d0642229b8c0f900e1440613a9100a6df044c0858372a48316449aa85f120ea49029b6c50510c546ee05491bb21714dae40a88cea6d300a4058822d066203529b3c2df05c20dca9b2c1ad035e0dca8ddc42d23754216019804b21094d8e2a392898be24a229b0c78907514d7e3fe8086a6bb1214243935b8c7a4a2a9acc0f9039d4d5e1ac81b4a6ab05d42c9811ca36346c43ec535382924b7c990535185c2474a9a7c51501514d36028805306e54b7627792dc897b069c25e534ba606139a9a4c23921be241a9a3d12d0bd5230e43488c30abe23a42c685b6a3c7478c0e752658b2205cc932811ca68b008c1165343908a099a9a0d1d921314cfe0b880a0a67b4ccc0e7933b9066201299cc03300d94cce2839332a66f05cc89b80a0a66b02d406b533382fa0282998c5630a894cbe023850302e604e4996c0a1265741e404253298d1e42660409098a64f10a446e532581fa270a96ec65325b94c8e01f805ca60f4c1c042532181fa017298fc64712154c760188090a63713cc1598037012d4c6627982ad012944ae8959216a62f20443fc5315901e208a989c291010d455e8ab80d8a623061c89852c189de4b0293ac03324e94c3e283818701494c360cf851323394c2e28a80ab22b246728e7c515239d) (ReplayFast.packedGroup 6 0x587e15a8092ac3b17c4b0dc58b2919586646787fd28c1585e0b789d6ac2b4dbc038561385325846ac091172b254476025911cac1f0674880508f806a12cc8475137826e44daa95c04b0062024492384cd2a555836aee960ba9864e62b04c2b9217d581e24d90a6ac0b04b426c80a8ac0712d427556018dee1752affc87500c5466601f9198abfb13e42f7851cabbb13e4aee55fb807e4ccaafcc58b0b7145fe238917ea73304dc9cc55f78bea12842a780fd029a45743f88815273557d6257919eabe703f499ac137266957c60209320abdf0964ab255eda35e0e742db84c90d6157ae3129088abd313ec37d851ea7970b0c9e555e788d2162c27f8862abcb189424155e38b1616eaa7ac5b709f242a4a7a55e18c8e120a956c4ef25594ff627e93fd27f1577e442888f111241dc3f888af2122017c17c851eabbb17cc28e5475893a51d2ab7c17d0a0e17c42c5956eabb705bc09755d989fa4fe29e4d3c9111d575e3038352a6db162c9b655d58096473aae9c29101154cf60be933ca5c30f9c97046f7882e1ddc1cd88730f511bc637b84db0de1574627980968ddb159c2f146e78dce1bb427355cf8e7e1dcc3538796ab8b1cfcae2460192061802ae6c5c52a29572e3aa9148ab9308f436b88f6ab8f0e143b455c58d5a1dcc1e08796ab870e143b555c18eee0e6aa23c3810ed53b6e76d893ea1ff037c1bf90ff288d56fe3a187730f2e52cc1cd55bd92221c12addc37d2b731cf4a1055b78e6e1da2adac73d067156ce3a78340ab630a7c7c155af84f208aaad6d13b28951eae3b787aa8fc7109c37a435586aa1f8c3bf55ab89fa499e9338084ab53235c494483f907e083aad3c7770f554b7e01f92df00bd56961c6875304420d12ad1c043008a20e297cc50325f1214641c885105a156863aa910aab3f1e84364559da2762112acdc7ed00b521ae444886a92f725f44bd802eab33064c0ae91c70122008426680a8a8f710b4a3d50b3861642cc04555978f7606842f3556faade174a46cc80911b156561ca8372ab2705440455591860e0df41845019a0320a54727558f851e23f2ac6c2952b17056c0455589866a28caac3c25905220c2aac2c0b901be0472ac1d23105962152930c28d24c1538628394e090ab2154183557d806e55f2ac0c5f50a4155fe01b82af012555f61578096a1070534841557b80a60b92abcc395051555de1c7833eaaeb0a240395573a3ee16e29ffd3ff0a3555c602181770141505ea0b805ca40f0054903556f91b22024050556d833a414aab5c0f90bda07a2ab4c3351475559e27e803f0a3e4fcc02f5565893e24b49f990928a5b012c2965563a2b2029aab0c8012abf1fd4a30555d82c60aa4047555b817a06440965559871a0cfaaabc163011d55560a991d0aaa7144c0545551a8ca5182aa7c5ef2a9b13e4290542589a25092aa5c035091155263ca868322c5551e11c86618c1a1982aa2c4fb0df61482a94c5032a5113ae2758528aa8713ec28f55418d061a2c450553f92961eaaa9ec64909e60acc94a52f9808e41dc44892f9212154ee19883990f1a1012a9cc4f3056a0252a9bc5f929dd54d62c8813d0239493e01884f1249d3b760a985f10b163b72a99c14f011554c62508478aa5f012ca96d1df2a574eaca3d5529912241dc02394750142156ca4855278082124aa92c479098616d2a91c0a903d201440299166aa4318141a9551f8c921b12942c5b9250a233aa8ec0f903d515160608544a25f44bc042551b88a20c5aa8cc7a10d89545ea45808aaa2b038c474551389e21212a88c085222e52b2a87d0b10fe554362858568aa1706a409955098ab603e42c05507807e4d4aa82c0390915540e01f84fd2837506c02e5501926e15faa7fc041093a0172a7ec501092153ee13d8228a9f30984a7bd10d0ed153d6458851ca5db1fd4976513fa27e0212a79c4a10a3953c600a9344a9df142c29354ed89f61bfc28f54eb805208b2a74c3b31459539e2819474a9cb270c4ed80d113c5538e27e851ca9c3061c8c554df8536022aa6ec9e113c611dc4f454db8a1e02a2a6cc73b0ed1535e3ac838701be20e2a6aca170a322842321c6430076122aa69c03f282e017aa68c29521d63f12a67cf9b1c7d533614b82931ef9532e92494c6a993116c0f3485390a623d2072c0e901ca00baa63c4a100b9531627e9090a16341d483b85072161530e41288b0a9831fd4456851e9feb03bc01746f989c613643b187610df13e2e150829f1f153e6e7cd8ff505363e527cdc29505223e6aa5fc28f1c450bde17b8237219d52f627e80a4a97740b40c38ebca97313f428f54b7a286147a9d0c4e309a21b0a4a1c73d27411f963f28942a96b24ac48754b390da24e2a58c4bb0b0952be89a8478a95b13dc28f54ab89c61364a54c7630ec21bbaa53c03f00bd529602a9164a94741dc840530fa61e244e8398912a943464c038549f8032005407b549d8a1a1492a4dc68309f6218aa4cc7010a41525e34e8862a4cf00fc93387f2a92b148c35884990c4a1222a49c2990dfa1acaa48c1710bc5523e018806ca91b055ca30948ba15616daa44c2d72191521ea31849b290b22b4a41c887257d52062c584f910cd51fe0238492a10f421c043537b826e4deaa3ec1390532022a078c0f101ce01b2a3dc06d00de08fc9b75479a15216f2a3bc0312719)))) (q (q (ReplayFast.packedGroup 6 0x3f1ab06d711298658347ab8c6f097654b428a8f792e471bfc52b560da9865c44b91960d27464042b8cc4bb23b55836a6197112e4600c425d91db2e320a042668515263a024cb6d8a570dfe412cb068f2eae4b12eca9657238a2612ecb8c57218dfe2622b8fc4fb09ee410ab8ec7b71a655c6e1049106ae3300c4025807f2a5a25d48b2571789762842b8ac6590cf509f613e826d06e55c46b888e02ae27230447457119c5a530c27b9626ae1f039c1b948fd852e23f2b0ac4bb2c295c363d39190a883429c3188293111251048c6570b8d064632b84c4f90be6146ab78c42705c95baeb758ba5093a342ab75c4a109362e72a61d4c31976126c65954c3a9865bc4b8196eaae0f04f407e80b52599484e14b9212ad03144c0d4968102655c169b98feaae0336449b98dccade3530c65b96f0a987530cb7156f98b225be2a61d70129855c0e5d0849d1a0d5c0624c84a109362e6c397871f08ea01fc0258be51a2600c48ed91650502323432b96ff8c622602b75d6eb2de25bda2b9c5eb0ae6179a463c1d5118e16f2a18c6830dfa50c2b7ec00d01b15bee01b82af011d5be609e85b6adef3f7cb7ac49d1b415bc6b75849900965bc401891db2a5654b4036828109ea133428985152c17024c07c81352db6582c7b890451e4e02d49cc8823101e4b32b05c4672dea5bdc7a9900b201e582c78356f79fce3be47f5807b279b164c9e656f59f6a3ec4775960b1e6d5bce17081af20c14f3623393ccade35bac71756ef918a3b72b76c2750cd219f2b75c4a10936530c6cf56e988720cd41eb56e780f61644ac096e5a93622aa118c26f04615b8e24d96e18942367aa61c49b0932530c289952d1c59530e24d84a12986367ab6ec54701f2160aa61d6d900621264a9684cd0126145427a952b23b60a0424d84672db6530c80390091ea24014782960b8d065b4aa61c49b2c163dac81f90431e4217cc37f94c32731582e24d87012dba582ab6fd69911555b7624d96dd0d06119c9b988fb1fc25a6477b56dd89363e02b05cf6d20823c8cb05954cadb7058415c56d9893638b29a8c04b006601c4140804b26a20b7c86cc66921b14d46089936f097a4d42b6bc0fd273204dc05a91f2adab454435a45d382ea164c2e956d380f6164c94c93988a5f14bc005820ca2d73b743ca916aada305342a79288ad3301ecb4c56cf8c9a1ccaa96c04b006254b2b66cf471b4257c47ef56cb80fe012c0199164ad930b648e9842306355b1e1149119063d4bc600c92f0ad8b3d1c9d18fe6ad870a6c7c153c380a24f0ab60c0e70b015afe9d18fb0ad7b16440a285b8ad7706a4830802102655ae626884e30d915ade02991baad6b064c097556d854e192413d966d04520ca4ab64f5d82b63d72b59c54f28cd5ac616c819d014d5abe95f91e924d555b6951956d05aa0b6494f96ad88ba0a1418f556da172474c18c80512ad95aae89a92bead534f8428f56a789f613dc7b656a58bde3ddab51c15125115a8662e8c5926dd59562669654ad3f1404a2f51cd8a260b7434791ccad3b593caee569b89f25a662c98862ad2f03e41288062ad2b16442c58f24ad27144c02593c4823f164c0ba811ead2316e42de84bf08ee1472b47c32f065604c2b46c49b0a3d5a2e24d94acad13143cb0156878a2606a4054568582de27b2b41c5472a2d5a0601080a8acff09f403552eb8b3a4baaaa6c5f32a99450e23c91430a4559f6456954eacf712fc2dc5679a8ca0212b3bc513033e474ab3ac513015d59ce3a98340a53f456494f567180a202a2b37c76501e60dcab36c7630ced59ae22c831aacd31bd4b33c7c7062d5996228831eacc7126cb2794acacc3116418f4a3dabce22aa51bca37144b289436f8a3cacbf11ec8a195fcacbb1e34362565ba2b6445cac046dd89821b72aa4c2a12a910bde1be82f6a6bb12bc9ae5337826e4cda932c13d24c9480603d9200ab770c04add50ff838243faa31c4f728c5532e25094caa623164c9885241827a4902917c511245d4d862899360a4bb132492e453788d214da82bc6fd20ad45c603b917087ab0a841ea54758a0651d2acbc6032b2d587e39c8768a9a30ebca684f8b85323e2a875c29921d549f6153927c8c3311b430c4837864a20da0f9c32503e51f6e19287daab6b13ccb0f437b86f656d2b2cc4110f5551fe281947eab4f105cad3544d882e5132a28c51528a14cc62ca9330a433065c90c51fd828647f28c6d18d08f5595e28981af085e02baad0c3ed2b41544e01c9512aa0b13c4a8243fb8e9e0fea31fc6950c7d595626d86c8a987530c2905653ac9e147ab28c457063d593e8a1847aac9b1924b25c4bb0cfd5926312867eac8f108417556458dfa1b8ab21c28100e559062c585d2ac7f1fcc45385d4a24f1b642ea46dd8b1617bc36986dd2a9e449c2ea4121864e0c8c090511ba2361bbaad7c0332b5d0c86193832102ae03628f5c327064251842a791eaac7b44aca30563b864a0c8410751eb82ae47ac3fb563988ce251ab1bc4fd08ce01e41938325007e128428f87e1116958d627888f8ac6717d42db514b8072452ab18c327064203f406a562f89e246da1eac3230642056c3ca83d4ac5b0c94190820aac574c5c06a56298082531ab13d48527f1589627b849f2a4d4dce1499372a74705349d1562382be0e840ca812aac43065c2cc815f0259) (q (ReplayFast.packedGroup 6 0x3e12bbec55d2ee2119cacc97832efa53b445596a11df55df6bbe9040af075e0c2ae5787a90a53b22aec55d1f895e1695f8cc389865e022aed7710aba32fe37f8ff08abb32fcb029771006e0054a07855d1985581600a801903260574b024cc39f6e412c12c86ff2aca40fa65fd7712b325e142ae84f90dfe1824b9c90428abb162c77e8cbf19863f8c03d855caf0b5dc47f685fd281e59dc02982e5085e10843ea57718a2a5dc4bc38015015205c40c99784af0f5dc4bc380512b3202aca288c9f19365064778977b23915e26a0c91c8af0f566428a80a902e25e16b578ef0aee35dc438097832ee61b347f0977d80825df2bc1c701033e17f4a42851f0112058ca64577d8e0213dcba1c92d115a22ac457888711221fb4a98974308f55dc628a9771002a503c05481932ef95e062c8854f028616da8e4c60923915dc6acc97712efb5df4bbfd4852bf95df605594510a2a34bc6968f2b28324a7c304846103d25dee0b896aeaee317f4bbb977909ee5dc2bbccd131a2a5d9abbbc885257d5dc60cf889128be156c9f8576b820e4404035539f8f5e48fc9cf8d990f5e5da491f572fa7d25cbc455539fa73e5da46cf5557855e555a9cfd76b2ed25dc43809777006e369c9cf8d8aaeef1c0427b84672b325ddc6d193e91156369cb508d6aaeef067c2fe940f2cee00f402982e5085e17942ad84912eeb520c4495771aed65da438097712ee752149f457718156514428a8da3171e2e2c0cf85fd278650648e4576f8eca1d842f2576d852e1e5435b576b9b4a5da601897638976447291fc7af2ec6126c72b923f1c7155d6880810700e548fe250849b0e0255d423a82e91cb2012c087868324ea38743188293247d55d623a849905d22f9c5f2810f2ae95ce6b9c95fcaecf18240cf87b7245e17943ea8669015955d6aba930aaec75d8c713576590d6429abb1c7af1c665d8c27d84f71cb213e427b8701290622b429185ed1caa022422d91a2aec738cc380974a936f18244db57618cb248baba1d74300bd5ce645688872a62151c45787ed11562244b9c5743a8be124cb1480e12e855506a98945f0a8e156ca21455d89f2119c28f9565115a22ac12c888710ce22447b4953108f6183ca2f87450aba5502badc6892a814fa627c93e8acff0cec15e410d80660434b3f5585a90a146aa61c2750976428eb37858498cb012c08792748f5f530c3d78c652b09382e07e833502965d6c851413b827603f419a8e0aa18b11ec86286b4aebf1a0c9b6575d9dba3f9abadc00d01a95616bad8f46905b4afc44590a91022221483a854f028602d42c896af23fa035c2db9585082a063c2fb882d11bd5d6eba88da0a76b119c44893b510c55d66341850110c55d5e341850110cd5d562a6854921195d4e460855eaea303f495f854f029a4e7286bd2bf21ae5c1a43cc87907ad31963d794c318c95d3e27d84f720115d36a5b90a6ae97521428f57498ab6517aba2c6fb1f8d5cde4569154a1bf22b4443847b115e1fb445588910082549cb14805f120f241c11c810321bd51e616186f098cb51e463295f71e7d51e66328d988f134afc2a7814d28f2222a1d6c78907595a9602092e389ee22b445588af110e22443f6847b2a4e017c3129746a3db094433b4f6d89ee53cc7b4c04109ee22b445588af110e22443f6953108f6549c971805e98cb3194ba2973728823cc2632d7452e6e5a943809485287e53b428f852318ca318c7b684f9011217b48f68f68ae8f094432c8676ae8b5cdc7a553c78ab64f1aba1c8e9122e241a904c47b28c6410c79085f50bf604f49049690ae8309648834063ac52018c12c8facae7f5cc47d6573d84a25592b9dc1f70c455ce6a2f95092c515cdeafb96a4a3db18fc8f691770b2a5cd62b1926eae6313dc020952700be095464156a5ad4a35f2b50c07b2d415c4614b87950d061acab52cda50e0252148aa560d89ee367ab05c2970f2a486e0a9921aaa5f03243ec552b8872283aa20c7012881320e82a88f711d6238a3d7c7af19761ebca618c5d2c4e13dc65949b98f4a1f3a3d7c7af1f821ebca618c832a5626e4b99952d9fd61bf4341952f1f0526e628a9733097600c4025847500fe54b438f872f22ca26e4648552b8f5e38ba9d4c3f70459320e3d78e5d207600c4691804b2e66320c82485010976476c036952d2a564ea4266960a9907348c28a97248f5f530cb88960d19061ebc79f56a18b22526a9cfc6832a5d491e1b4939e8f5f320cb9a87af2e665a84b5392470976476c11f82c30e0200c41728361275654ac26680932db65cc4a4188ad1212146cb5286830dca54bc2e38f38a48f00c4025924723be029c266817101265b6cb98529180f64a42b50c51527565a82b9ac031009611d403f85132e6612eca96871f0e5e45944dc8c50ad4302acb50573389760a048ed47af8062012c3d75731ad5e3b5ab97d6991de15cb61e49106ae1718c4b8556df817a00ba9d4c51327524f0c880552f8c620a4c8c651e986520cb41164c838062012c03f84bb23b601b4140810b2e56320c880952f2a564ea427a84cd0a2a024c14696db2dbe1bec8098f971e1a429c8f49398adbf119cb6f90a70c6222248c688af0d065c2480956df9f263e5c77297090d065b7a641c4750e3e1cbc8b28c831373195c31889b8ae571c0452b572989ee13e480257278d06) (ReplayFast.packedGroup 6 0x2b562b3949e8a47525c2dc406380c6126c7df806309362b5429150dd89ca1ea285ac55b0b05251e29c85688a47022403184990936148cb708909021e251c0394d31a16a46224a3c251021e012c4a3829923121fec3fa915122c222b418382c32172029c27a8515033a14842f682892986345c9b98c8c928f09440258fad1a26345485b827505120b0cab1469f89f65c2a291c5232dc6018a291c06309363d1434f80890a4646243fa88ad00c6126caa68fe08d3f022429191890ff6454414c869f0c624dcc35b878d00c6126c8f08fe48d3f018c24d8f450112018c24c849b0a4646243fd91510d3e251c27d8fe4928f0224b0985228d3f0a647c0828123c21e34b2486b68a47018c24d8fe280c702244a380631a623f1429186fb1b321a7c7e34f518b0e5a5c33f469f924a01dc23391871ea21aa434f847b110a223c4448fbf1122218c3f888af2c4a424cb14945f29e608e41c180e10b8214d413090dd0abd461e27b8cd1199e5d9cb944f51a95e021c3f987df0d3601dc23392088a4702240318fc526923d4436685231f7e1a8e03b84f70082598ca5697430d4628f2291d6a9010e52bc8c387f5115a16b4291541d89f65aa29a4c94700c63662969d3e12959410e32c96249ed322b445792d31ed134c60318947011234c47e290430df63d64ba7941ea08702244a380631f8a34c47a8c07708ce5d3c28f96a9115a1fd4443808508f211ec35185a910cd34c669890431ea21aa423d8889115e3efca318f3e9ea34c24353869b1ea14b9e27b93489ea3021c3fc90a925ce3d44a0f85f502a259ea973c0870fe652bc03b846709ee48268a091c38b42218a821d0071eae3db627b941e9a6334c449286cd1f7e13dca568d9921be3cfa698cdb1200e5a94a5640638112470c0314cbf87e22872031c089128e018c65f8d312e3e4824ba54d318d9a36947b587f30fee1fd444887ed111222b423c847b0e8a5cfc96d97792bfa40fa65fc1fb0112251c65f971f1a621bfc8218dd31eda01049738087010a0bf402f87eb110e16bc23c4d31ae3e5d2a65fc063128e36946608fe3198a182427b97672e723fb2031c089128e32fc698806324131bfc7dc904325b6374a031c0631ed74c4c7c34d319a6250c43668087295e1fcc3fb87f90fea22443f68889215222b423d87452e7e4b6c7b595992bba482481f4d319b8e36246ca84f70522337a031c7fb0fee1fd48b087ed115a52b42918dc71ed63eb403181cb2b0d32fe4a38d31197d4ece1c58372997f022465f971f0a3e22b445787f5110e1fb404284791b4a5bdc7b580cf2c5134c64a386cd03f63d2c7f18da509ee3da49fc4cdfa83a021a4a3ccdf128e022469893b32d5554b6880966f0e2e1c942ac8582a7670a7c7bd4cdf9f8a251e4a3810f0096022466f8701053246243fd87f522c222b428f84f521720b0c9d9830699bf022466f89469a6331944a34cdf81063194a1882bb2e2d251e044952d128e337c6988f5120125c0637d84fb2def147c976c8ad0fea456a698cd3125da1bec3548f5926a3052498352ed924a3decb318625097600cc140867b25da07d40fb866a9a6312ec492808726121fd431288ad295a1becb028f9699bf3efc4928cdf1ef612ec28a82811de2326c64f935099bf3cfc09c96f6928f119c7ab900719be13dc0a88085128e4c1c3fa85470c4a22b428e95dd0bda404425d85130cfe19d42c3857f00d234c2b7bc0850fea22b4a31552d811254b48e1c70105324624a5787f5115a147c29185ad23855816140867eaa5b54b404452edacc652b431288ad25da08aaaabc55b0afd54b604184bb2aae12eca9655998a2a577481f81a90b32469aaabc2bb28622842a96c2812a5a1fdc444964908f554b68ad8f4aa0ff00cc83f543185223e1a9cfd4ab230949660b891308f5f164492c455d806e555a044c55d01121ebc24c939f231a5bda484c033223920b6b029598811315743d7939f2e8a5dc4044882d002a00dcb0280a91dd63c1c28a90a70c620a4c794888d22a24222416c0890f5e4e7cacc855d1df102263d7939f2ee25d142ae81bb08ce02640448015006200dca0780a909ea1454484882d2d5e5e1495f85c5111a22148a888912d325c04341945f2079022603d97450aba5dcc04485912a5a119c7c8900f2006429cbac888481135dcc3d7939f2e8a157423395571f9a16443ca8fc11f9a01ec044829728615dce3d797710a2a02a402880ab28a2157465d8cb72f115dc63d7855d2ef6064c77c490988ce402c7c8900f0a0a2422a18d4311fd55d960cf8d1f1a3a4562ba2c55d1fd15cbe289819f015d4e7e2ae8e2ea47f1bac33b455d8f5e48fc9cf855ca8d35e04a34926aae171a0c371539f8942126c24c939f0062367a8b4d1690d6d4e7e88e8d9ea31b00c488e455d8f5e48fc2ae939e99871becb85490980f6164c34197648abb5dc42ae97731212005401b9605281e463427c85ef19861becac24cc39e1a3e5c66190a6ae4f2214853518d88ce3e4c8098f09214e5a844424909aee61574bb8890909f2566423397272e8a5cba484d7730aba5dc47e386fb09f6521428d85ed1f865c9c289819f281e59dc01e805305860b9421784210bca179c0f484d101f215d4049828d231a1894a4187eb1212018437182512e295dce2ae977d0e025dcabbec55d28825df400a8037281e))) (q (q (ReplayFast.packedGroup 6 0xa8414690ef226609ec18f84591e811f7e2fd926e8b53021c3fa88ad0fe641dc27e97432316070ca7141ad835a36842d480870fee1fb40d690ef2d9916a60d685a904f656c22d4c1ad051a16a4ad887df0c4a4d423efc2290662052407e935322b6000cb1546a391221fca2d4d6f7035b3a040d686a32c1a337c2d482dd2e0a09ec64745a98fbe16a2647c28d05425e7418b47dfae02369a351c1ad0b5343bc6be41ad9d0216a464782dd0a2a474c2d493cd05de021c9738caf1d0216a43ef862505de4f3404392e70fea22b486f95dd124a1a8c13d8c8f05ba4364b368fe10bf606b486491a2991f021c17793cd25ce3f92351cfaf1f561a8c28a87b70dea1bc42718669234e1edc6468c8f035a432469950df8b52021c17793cd25ce43bc7a250d980a64362351c2dd1f5d16a674082ef051a0a8486f827b2f365e7c2d486a323863f2abcfc2ef05ba16a43518fe4af3709ec150828d21de5e6c8e18f40af3743bc03b82dd18ae316c7a296a71e9a1a0caf488ad115622bc44387ed2769437e17791332d825e6c351c92509ee010486f92e70d4653cc04286a9038e532abcdc9251f015b0627d941ea387116418b5133924a43bc7984e81af3644cc03b84671d025b0427e979f23864c22bcfc925051a5e7c6c556c19d02355a8fac56724dd3a0603b84671d0213f48fa87df2387021ca579729238645028fac28d22665e7c1508e81124a47d422c8f7cac2713f445688ab115e1fd483b87ed010a462c0de93229d03249489990ef05de584c9e694af010e151c3fa92e7115a3a447408c1f18363b2c13d95dd1d8e0c7428887b70dea1bc427186692192469c2fd85672d81584e14696132f3f09ec18c5133a2665e6e6d08ea32a0e5bde8778f46a2670b0c8998d572f3e021c3f990772ded44ce16182ef22665e6c9e6808725ce3a82bcdc2c322660a34150979b2c255e7e4928d8b051a0a8491a979d88b2366abcdd23508b23a72899c4fd226640868108086af33079c1fe82bea44b118c91249b98e2e1c843b089b8af2f064c099579587fa1f5abc9c59f09cd1176b3b82d90bfa067cbb7940f00a6144c22e54f9870a53e222ed419253e1174a1450c58c624312895d12b010d4f8e9f186b6af23141c431578f85460c5abc6c88b1022036abc5d01d1b2d5e2632b867aaf070cd4505577d8046006c036577b8ea64522bbcd01d1b15494e92992bea82f00fca0b57738ec21bc2bb8c58b0b695b96b7295e8aecb17b4a715713ae2623caba7c4c90b695d162b3819b0bc95d0e043887526455cfe19a8fccae731d843ea572989fa5aa21ccc5bb073203643c6833108015c7eaad9052ae2f1a0c37d86b2ae171a0c37d86b0ae0b0a7c6c550efa03a43bab4bd2eb026543be96a96970932575c8778da0a8bb517428f56f7a102367a8e1c7f30d36470ab71d01d1aad5a9680e8d60aa93056caa456978c1659ee87b92d4acb3186c3a5867eac270a7c74555ff8c9a1d3c11445a980ee119caf4868309f622b445588630fea221c04285a908f147d601f828d22660b0c18b82512ace017c3549248a26700fc27e943d22a61aa4899461b8cfe19f430d865683cb05c40f2460b8c1647d204fc2c302e2027a295c4d7099e14aaafcc75b0eba1b82acec6050b0d54be224952d8f761f527a8c6051ea152de025907ea83b1bec27d94b6a79b1beca0e537384b257fc98952098be257e28c3c19f245d0436025810d2615022625d907e80c7018c0448fc0a1e318243ea48578a9e162ca3746e588b6057c0f243df883e06be1ef88dc8113018c0d790f1011116ae1f981e4811302248c382992d550c16a97805c835f018c0d78da083c313fcb4c41af835e043c986804b00c6022403b8475230e12ec83f911d00e600641288275051254b43e881e1033a06640c9976524121b9469493cd1881078614c810f261a012c03b8467233a029c161959d0d06078404587fb0fe64544431858b26e5078637e868308ce04d40f08433060a16ac42b559d89b23ed4318959d2256022aacec135027e04b4794552d821e12ec03984750a2a51448ce8199196e482614482750976043ca96512f827244bc90441af835e018c7a3559988e607dc01754c38ad2160a0d7c1af0112461c8c482658ff242a4b6841af8112461c8c487fb22a2015c03181af28da530c9b9851323a60b0cb828264a98702240319187035e530ca3691890ff645447f382990106144c8e995990c4a42247f55599850200cc08584bb009601fc33d87630496416c396872f08e607dc9b7802f045608b421380c3057a0fdca2a5563ac9258f2a61c4bb23121fdc44487fb22a2012c02b927529864dcc28991d3058609949dc85470bf6161a132cfb504ca3ea2a61cfe70096418417092752c7a12ec31896490dca4da62fd89998ace52c20d7c089230e46243fc883300c605c4a6180f90292073421c8fe700c63f34044804b00fe06bc8c487f7101e58f44cc86311f0526663128033050247a4140803301f212ec312867b26d21d8c9b781f5045a08ac017833107ee266423b80daa987530c8c35373a08e4dcc7d854c38112012c93a80631f064fc6318963c8dcb3244649910084cb46243fd890d22c2454414c86830dfa14049b986e52926564418486e3060e596432e959d04c94d562fd93f0a6930cec1b9520982724d528c3c0631fd1) (ReplayFast.packedGroup 6 0x22b4280816f27f212640a880850ff242a427786cd0c8e57844f585190a8e19fc33a82730cd61a44c0bc6c30f1a16f29dac347067e0e3433b871b06b619aa8b1c4eb1a8213ac9da981900ee11a434186fb053e605c0ab808722c61fcc3c6936d08b2361cc0dc5fb0fad605e37d868302a2022c8b187f50f1a22b4aa285ed08b21f5a9dac4eb02de4ed4c0b981989d63692c0bc6fb13d51e8e27786472bc215543d155e189de12bcaf0581589d660546c78fa11e6a604470d58158a02382c0208cf3093e605470480fd00ba50ce3f69432b02b60447a14cf399e65cfac08c49f27dd5fd6a99887526415cfe0308fd72fea46ee7a397e9093a5cfc27982ad012a024c00a981102c246ecc09c49d21ad46ee62093a31e4a144cc0296c92376414c7125811893a05a4b62d6872d895cfe07e814d0a9e435c95f93a31e4e222c8228811103e036c0b0973eb01f0fa4362580d8be205d42ea580b8a9e5e36bc692beb01316640d4812cafeb3f5cbf48f471c5e5fbe24e93ee8c3307c430c57e7808215fc2c3855b01f2125c02d91bd8cb2094433e4e0b89d63672030d7e700c2323c7a34061991e3e0c8de97e9093a010407e8e0b214e3f3444782a90fe201841289660afd313ac6d051bd89d65fa424e8041214e46f499057e98c62352c14f912aafcf323c7eb5299a53249aa53eca7d2aee2a82be7c38504c15e763ca85bc9c17429c44588110c620a7470547898f2a1e22902c74f068d10de21b9204a58b00d496244eb8096423c275452d91f65c2a275c52d09d632aa9fbd3f70d615c660b0901a8a5b13ac025807f0a5a329cb84c46f006a4592b6cc4d902655b362c98175027201dc282912f010a003c3f987f5114e5a6c45685d50da25532b49c03509624dbc03656659efe0a7c715452dae3214b2aeac14b066a0352296d01d0a5947767e4829b1efd421619a820e8a5b0a1cbf4804b211e14b427584bb00e603e49b782d5014e0c740b884331fae38ac7a1915b0ff220cc2fa81d29c4b0aacb32483f82aa0cd441f808a8b934774b8544ebad9a5754b6c85c909d65f3cb8c8e248b93172424c828723b5172623a852d09324214be797f489d74074bf397192db25f3c27596cd1c3d13ae27585c900964f0e14390e48b935b64be7801b006638045e68bcb0b920b64b848e210a264f0cb49904f2fdd5c2637d9709115a221cbce847a8b935f3c5e58bcd1c021bec27d868308ce012c85c80a70a26387471096d32e1237b445988ab034e068c4868891209e12ec039936f049e19643708493091e1724000949ab00f3d040b096a11dad601628993c2b0073dd42f7854f3003162ca3356d9adb25c661439718adb35b64aea97cf1c695b6680e84750a5a0a1cb6c541da83a429ab6cd6d92f9e600428993c323be0b5416c84bb00e6044cbff5801af9e38bcbe784eb0df6429c44488af1c065c2471844ebaf9e38cc80e84ea97832f045de8372afff2f445e78372affb00ccb1557fbad5e37aabfbc82111a61752bf8c72303f113aebf884992fee143c27557f9911211f2bfbd7f128ee5b66be796d8afeb387c24d8e1cadb35b6471757f38bea17bc70757f1a8ee5f3c02597f3015205c4bf881a92d5e37babf9d7cf28ee144cbf8ce312746380abf7c11327615fb614393b0afd755dc03957e980960b64053842306395f9e23a852d897214b2bf2c397068e1c643a7922cafc759ccad986c4afc315ec03557dfa5da518abeec16f02615f6e099812d02be0ea2be7d7cf25a95f669b7825100e514b629682d50a1e13ac84295d5050e5e2472357d7a9aa2872bc4c7630e2e1c8cbc457d5ab623fa2be9d465010d5f469a88e46af9f0a1c24c93512baa5f3c146831905aa391abe7c2872c96189489557cd82a23142be5c03f26415f269ec8130aef75dec113426b84ee09ac1b9506b82e641aca9a57c7878216eabe2c3dd02655d6e2c885baaad74afc44590a91022153cb5780b52f0205c4ab580d6ad8f5b0c7e6527f854e49faa27c4f7289d4ed60a481551b0149fe13d86492d8e547a7b4c4f700ee22b445588af0fea221c3f6927f1ed211ec23c93b50e8a1524bad423583fe08d2b28d3331fc14c0614382ab2ca11e8e15586c50f464c023c8c7911146243c38257c385565462b94c0870fee222423d87f5115a1fcc4489077295e5ca4bdc94e28c2341dc44897b8846b08d4308884683cb13f4a7181e501415f063358676af7f141ca0b57a5a9525e92bdec62524915eee0b99534af7344ccae6565dacba5a420e3c6252a3106fe0df81c7282d5ede3cc873283cb17b40f257b588b21e843eb53cba94e4f2c8a957b3807e529c27e93cb21215ec68898442af5f42a4b5e57ad8fd2424abd5c17d276d5ea625d8678af4f06ac48c54798cb251e2ae6d47f29ce4edc840823d11ee245cae657a586e60b5c18e97a3884a1bd2bd0c6252c954b9e0aa8fcc85af0b5c973579d8c4a5e72bcfc2a32c195e76143964aaf3711148c9570588b25c72b80d0812def0b0c8e156cd89764212b15c329065a089ab06c45924694ece0b893b6a6a31d8c33e52e785b60dca899d0810dae51fa86fd05306313d4614f8f309d03114418e4d33a0a619fa647c4b52a4117e625a85f906a506b60d68c8f010e1fdc3f684b5295e151c98486251ea1337e19493b2991f06b46478151260e1aa425a8a56991f)) (q (ReplayFast.packedGroup 6 0x38940b44a8789d62a1a3c4c7890012126c326820f09d617d49d197851b4a368c6b584f3055a5a1c00a80929793238449487668f130024020849b0a024b8c9fc464d841e002427587890c9a127c24c8bc9055233ce85f8d9c979313ac6ce9233217e544c485813502d20a342a3862526c25c2c48090a92512368a326c20f0c9a0022542c6252571193627587890df62e9432686fb174a140423484eb17920aa40b090bf150a17d49fa4bc98df62e9434184eb02d2367485f9361051a366c8b58da28f13126c37d85010f112e9602097f712592a2624d849f1b392a1e1568da48c9b48cc6ce40618c9a13ac6be820f054a00dc13d962b0c9a49dc09a9635218e002424f8a871ec6600c6388060950f0024107864d2c6a3d0c37d849f11f2134426682a524ee4afc4428889112222bcb4f93e90ab62a1c9a38f488c9b083cb1a800909d65fd4326849b1b3919361078009218e0a9401b827b2c565fd4b1a84eb0c9a36fc5d693a300c2373a326c20f00120a94bfa92770a021bec3268a87ac1a05a2542d6a11add1936b1a927709d605843268db50f1317d4ac2464dac6a13ac6ce85f50f110186c028bc880133d1c27580091b421264326820f01fa12746799233217e544c09a82ad0552151c7e6816926c23fa47c1833501b6203c464975c8013193410784eb00c233cc91990bf026a0ab4154816926c236840048fe88e4b151ca8940099f9a11a47c1833501fa3f9c3ca858b241223144649759101e002406a43718eba549a030c64d08ea0dc40308fb286e3193423a8ba501fa083c27584f3055a024c00a91bb2e7e1d8c1b8835f0e2e1c943b081150ab2153c5428a890daa2a1a8ddd6bf21ae5a1c775510b8a8e3e86257951299e733cc7d04ba589d636445d2973e9f6719341078fb31a4e46ea326c20f2c6a19347eb84eb2de9193610796350c9a3f5a5e4c27b179119369e2864d041e49dc152803722154d1e0b081a9268e5a02885c27b2c1a48d40b4910b044e008cb6253c5841e09ec01b807f054a4bc490395990d9a23e426690b920b619da5abc78d0f99083e5ab820f1c5d15ae2f3856b0bd54cc60d480ae841f2d5c10797e89a7b5fe43fb420f841e2d5cbf78f46841f2d5c10797e8978b126413d86798c9219fa107cbc5029203f469e849900ee2d5c107850108d2456c3f987f711221fb44079331278a1a0cbac85890cf21934327936d0b2240b478a85130bf606a4bf385e30ac6156233cc4991fae09ec366803b0912151c06d8331045a07dc0fa866b0cf14f165ab8fe8a66312641078b5705a63f5a69ed3ef178b3d1c5abd33116ae126c28084eb178a589c69e4bc9a46a0c6416ac2d521912f165ab8bc9178937ae28993c4978b4cc45ab849b0a0211a495f888511122244457969f0ab62f1470886fb2d42146c6f585ed2fe64f962cc81a927c92f169988bc516ad4cc64528b56a2c703049984b5796ae083c8b184eb2baa351abd8c27b251d458ebfa8b571c052d6e457892c96af083c5ad97d50a0213ac8ad87f5115a458c8ad87f5115a57545ab8dbeabab09eca19516384f6192433f849927f12d6e5a1820f16b609ec8b154338c9e4a3e257867ea2c7055ca3089350fe61bec4488f632c4a193c6c0c659303d2d6e10782a704f61924114966d06521c547a1420f89d6083c5ad8d811e6e3644bf78e1e9b03140424d88a52c4e38025adc20f08ea13ac5ad973f174a31a4bf78bee96b72d6c5e4820e9af7010424d92e29793126c280962696b72d6c7014bc58082126c23a8501257e2214447888911221fc445796252d3e017402f851d0cb2156c07c82510bda5fcc2c086770a2619142ac853b0bc605c40d497fa96b722941074b4389d635f2452c49b25a9083ec0a820f1f0613ac4528d3f1af6052404287f5115a14045a18d9516af1becac04b4389d622946bd8d3f029202143fc90a9170e2e142778b430932578432387150a8e121c33f96a3002a09cc142830d1b264d940534b4389d6229469f95d51af5229624f8041114a50cc70048a5893e4fbc7984715a51e5782107d8151b02083cbfa87151c060a7c1468f4b2bc249e462e8c5925191c56bfa849f0e2a1b3425788a51c221bec5ab8e0722c60cd45a14b57875e0bbc22c8b5b16ae0e04bd8876a914b2f245e287a31c0e05bc19a815930391c5624f80410a0211a403b8087128a5aa43f987f70fea1ff4128825b11221fb440788ad2c4a5a7c02e851d0cb21d7432d86cf01c222a429a85c10abe2304498876b0b46163c2d083210e2a0cdc4528625303f12bc33c5819893e0104af497f7915e1fb499057f5893e0104a19d321093e1404a1957d5893e5756280941e841f3d1c1078e2ea76b24ac3654a7d82ea4e642c997f6841f60546c0820f14fa32dc65d87a294fb5f5407e815100ee010428084690d9a022c3f987f711221fb4407932100b6126412891b1016211bc275807f26a219fc33e8e470cb20db41ad8053048e125c08a802f0ab612042c1420f81fa05440208fcd02de0a6c19a8a7d2a665fd43fd87f70932210440795d501b600342a3820f0c4a120c27782bea2c70d1c3a993b49b036054bf4981909d62e0c5c091630f4634f40ab86cd02de607c6c05819a2c613acc0c8b7916ee1e8c0a686cd02de3514c0fc335303b191c9da89dab0336064be1c6472f8560660a880850fea) (ReplayFast.packedGroup 6 0x4d41b0836506560cbc0b08bf92a26151c2db85bd0b1204cc0b881b9039e07445ca85fb167d2e5607e8b9497f32fe42fa8c35278e420c5cb4c358bea57dc2a791f317292fe667d95f7175529064558bb524061cac38f8bf927b204d40b087a5148230d4689946319f530d62fa88c5105e13f41948c35278e33940e7879523e6034451d4c358bea521c2a791f319d1290625895130a8e0a1c03980f90af22314455882f09fa0cac19485f52b02073c2de8a0503aa28cc5208a6b02f60edcadd4bf99876518c2c98c34976b480c5de8bb527b204d45fc85f52d76201483b883303a210cc45585f52a8a2ff4a61858b2e3a2fcaa61c5f50e620d9441788ab118a073caec95450b6e16e407c849917fa151c3c691e12985480e0b984fd00f2480c09b80b50bea16449329535000e209483a88b109962314b609580ad9b200483b88ab235e13f403c85f5027a1644ac088672d831a742dc56b989fa05cc8c59077115620048d7803f00f217d409e859124ca56042dc800f0d3a219a901c4fd016a49940238d1280c30a9401b80609783316405d836306c20d5c1b2920317825ffc605932f195d4c9683b907520d52f069018c9b18b202ec9928bb52d72059c5e092c1186a5f7c61d56b9a2b61fe4854817106560cbc9ec813302de0aac2c481490bea5ae42dc4bb582e20cac1978bb5177a05f4099859917e54c9699294a4ad774edc5f256b98f1a5ae2a52c36106ae0d941b197fea64b4c9461893d986c20d94195832f02564f64b47532582de0aac0a4915b0ff220cc19583290bea074421987a108012f061b0836306ca0d5c5e08149022a4c945bf53ef893632ba9e5c32d0652194c11752039936316405d9477240657dc5c55203a406126498f8ca6a40751dc9018c15172e4ff49e3c32b065e05c40b9817d186a58c467a520386c60d94a3b803900fa11bca52512f8f2a55a287cc32d0652480a675c4fd0fe61fdc83b87ed2795073613c97fc8177316464d973f017633ac0e697c1093e34345f285170bea05448ad87f70ff2203c41990a921f2344c0d68d1705ba44bc90585b8a25f0cac2c485912d7630ea87cc32b065e57842a380fd2106035c2db8171016a16240998c3a9edb151caf041cda1f23db45f28d0d22b6052407e93530ff200f4419912f1a2e0b748308171039944beb608be49edb43e428b800900823db45f98bfd26420b743f488912c4a196483450f989d62ddc7b68b9a99d702ecb9f8c9b09d62734675912f21f25f02897d2d517c943e6275836506ae045427b80412fbe2fcc99087eb0fd2221c44895310922151c9e34ceb939a2e5c5ef93ef19d927364e58b97093e33b24e5c4a121f11fbe14d8ca08b2742fc1548169246502ee64d973f09d60d5c1b28115017658d427890bf05520ca45c580fd1396164c19a8c7a8b27145c6748ceb093e273205dc4eb06ca0d5c08a80bb239e00f48bd81710b262e2c65380fd0652272c25094c70fd61fbc443883308f2034c0e6c1cd0ba710ccb8e4593974e57dc67a40bb9992145c0048cae8173164c0ba85f309f25b348978139001e02ec05c80850fe61fe43fa9075114e5a6441988ad023e174c2ea877903a2577420587a9093e252c45e8560ae7f326cb9f95fd115a22bc3fa91af0fda456cbea97e7264201045f257e7a35e1fd48ad97d500fe4e8c653803908de459401e9320afab13ac5bb93a3029a2e5c8859288af3b0b7428a868f0de55cfe275835706ca0454b9f979d2f8313ac5c5579d8652127c2508ced01fa58d485f89cb191a0aa419a8ce8ae7f13acb9f84eb06ca0d5c08a85bf22b61fe485496a30a8e5d7624c873106ca530ab9fcb77093e2f92b40c5992d015b160259708ad7f05c4b18c599026558ae19583292c1b27744ed83b113bd574615a95d0ab0b02d49324b3f86560ca41db83c9167d4fd65c886ff175d4f1614f940d26c341c4b8552eda5da5532000c001000e526a9a3c4a125a94b8e3128547091147ce0a9979c835b06b40048e2d09f646ee37d965aa26f47cc93541ad801213ac0d68dc29c8f11643e741ad8012394c0d680091a16456c3fb87ed0fe641d407e86cd095e46ec27a87d11c8e05c40d491371e3946ee0048d0922b61fdc3f687f3029203f423a92e3237640e2971c14922b61fdc40796310ff242a43f980770d064db4944920908da001c23585510f1e4d4c3f38897094546ee28984af0012342c34186cd2376391e054803d00a6016c1288e46a37705c40d492011e3906b68dd8009035a1bec27d84eb2cb635220d6d1bb0df613ec00481ad2cb639220d6c4eb094206b471651bb80123f7a8b5c27b0cfd3ece3128ceb1215389685585bc9bd75a844554cf39a9a5a1c69d4cc38c921a4411581f52f812a1e14f93cc8c9b072c02d420fa83a38ca030c27b2c550026275864d1afa083c3268061150e42fc7a1820f001219340308a87093e3d2c2798093012a005409a8c5918ba37ac2a78f490bde6002543c2ad1e95018632684eb1afa00243268061041e127c7988a87198642fc7a14cc3893e3cc454386fb051a0aa47a18f4124661e540b4971726c245447a488b327d12a1e37d850108d2330c853828d053a221444488af0a36601c2f7808f2d423d2400a96871dad1e26a4088ad27d11936004820f0c9a1e24bfa84eb150e33ca6f5c513300a5a1c6f596c920a6))))) (q (q (q (ReplayFast.packedGroup 6 0x300c61482990d7622b43fa808b28fa04d49ec8c008d7702ec03483bb18521c046018a4118350eee27e8c5907761fcc83b8bc1008e32ba1ddc0bb00d2462466040698d320eec1d786bb00d21e841958329148628e45148a7b082656fa196c7c30f9901a61dd87a101761bfc5f986bb18b20bbc1b1835700d205441968cff17fe4b043238bb505161b144ff89d505f60fc4500432dafbe345a034c6bb0d1e01a427a84f909ee1bd43db8d0c80d31a3c51387f5115a1fe441983bb0f421aec62c86990e3e0d843988365189217d49fc906900d201fc28a916d0dea05c43db81cf036a03e409392f50ab25d72034c0bb05de1a6462c83bb0d761e848348499185e0d8c1b0835706ca480c4e282b1145a0bec180896512c627fc1458069139207048f081b913e901a6196832f00cb01a4032802e945b0eec35d8c2f09321a6462c87a120d2480c1d7832b0652075451f8a2d149a0de43a187730f2e24fc49587691495480e34787a107e25354b2a87c90de941a61d7832b065227bc4ee89db0e861dcc3cb89ed127e24ac4a14c4997e6054462c4a2797e60eec6178a2701752fce29194a4944f022c98981352f9a0ac45134bbda0ba19f23a3c49b260d1aee05d836307760bbc1b082e50d1e30bc62c8523177a1d1c45687f5110e564c3d08a470d764afc5ef4bbd81760bbc1dd84f909ee1e841b1836105ca4784686474798b217d428e80bb06c60eec177836105ca30bc29187a10d76564c3fd91610e8d1aee3478a470d762f923a3cc590bea14741dd87a106c602ec177836105ca1a3c62c8523148e1d1c5ef946317c9291e27786470d851d1e62c8c2f2b261fe4854883302a202ec177836307760d8417284990f4217d4161873106ca32bc24d91e10e8e15a4219830303aa094407c867f0b06191c2a3928919e91d1e39787cf20ba19d43238ca68d77126c5ef43bb995e02ec62c8ca10872148c1779069056e0d841ab8465065a0ca41dd8033240631221ddc0bb18b2328421c852305de41a415b81fb06c20d5c232832b065225c46248a2d147e1afc35d86c1148e29243a39325077658ac5de811702d52ef605d86ff0f1a13dc62c852326422ef45fe909917e648248fb93f8a64330bc04587f30fee1fd444887ed115a4c82992c49905a62732990c0bb0dfe316434c82ef2bba5cc45bf93f521322e9a901c6bf274941a605d8c59185e0bbc1b0835708ca54ac6504c2f8a4602ec6178d2da94a0a546504c2f8a460d8c1b0835706ca30bcbff4c4d8bea589c2a784bf28cd30be05d828d144e04d41488c7b17fe329c04287f711124afc5ff8ca7065212845fc8b8a97ff00ec15893ca97f30ac43248bfe8a4730bc018852300fa02ec177836106ae2fe46538c59195e34b4605804b22ca56d42328c4d194134b624d84f705de0d8c1b08099008e0b8c5e0880320ee2254455947f2bba53b432c8cbd20d233225e0c32b065e2f025fcc523194e02ec177851700c6302c62c8bf9017533ae24d944097f332bc27e832b065e011c66087012d1a22ac83b8bc1a66602845fc8bc098a313dca434c4d887225c2617c5231716329cafb8c5895031284a204a2786560ca4202c7a1080927164e28a27141e0bec50e4a2785ea0bcc52449c59412289c17f8a288a470cb41948039189a148c157864f045d148e4e28523009600f454093d918a12a06291804b189a00f40b08c50938b313454082b5017631ec4e28b8118de0964380956518c5271605d82ef18f60d5c1b1828b171602ec1b28357022a096407e89c4974b127c5d24c078e025592540cc2f01760bbc1b1835706ca301c675828b022a31645c580fd150133ae626914b02c2148c01e804b18a330c460584fd016a499462c4c2f851a42fa603cc4d2296058409a852318a230bc2fa8591180e442c2db4c07807a2314464907720ea1fb499b8c0700962e146468ce5893e4c82626cca1257602ec62c82ef06c20d5c232872b0e3e10e43d28c4986560ca461aca2d147e0ef45264bc1814205cc6184bb5975e096464c4b95973609646464b3f899216ea0e6c625236d02ee64d80bb18b22f040e64a4189ee5602291c07d08de00e48b241cd981629042918139172a073459f8084839b0a340e68c7b053e33025cac523148204e427e808b264a1fca59fc52302e6290409c87f320ee4edcad58b9a8a4729046578469008e2ed459f8523093e16a2291cb7f0a462eaa59fcbb5195e011c52084fd172a1fcc83b8b3f01412e565ca808b026a4f6259fca41195e2ed4023846902e205f459f8523172a311c3fa88ad18921cac38f85f52a8a3134b8e91e1186711643d2452389fa01e4195832f27b204d404587f30ff21fd483b90a9115a02840b8852302652ed66578a41051a06fc660828d053e2e2c0e68c7a837f13f424f961319d614740df80848a4716242fa85232b012e56624940d185e0734151828d2a6630ca59fc32b065e3124b188d2c94831cbc38f9203176a01f45208b3f006230d45ca803d008e5c248b28d13191a195cb7f8cec972b13f483b80a102e24ccc5ca8c30986b0a940e64b9586560cbc5ca4b3f948213f459f8c35008e00fc5cd4c35a0ee0cac19780a126662fe60b88b958266166465e4b3fa40630c2520cbb5240620bc45588c514822cfc9ec8b7f172a576259fd5d9167e2dfc5cac49f18752cfeaec84990bea) (q (ReplayFast.packedGroup 6 0x162c2db88c5119e42a483b8835116202940e882fb2a9d333e312950490af056442b4cc18a8e4bda49dc2a102aa24ea64cc2dd243932362cc854098df1bfc83b88ab2b01318e410907720d531664008893115a44cca5c4c4982c2207a617d68703525a0402996f123a530a634186fd242530462728942981706a42f347d38c061f4a600c5950b2e138c28887b7286a1b1c377879d27792ff62fa87012b0222b48d7839d2c152fe615a87a12869228601895b48c1f183c350877111412f9637f84fb0a412f560b0957c9783012cb3a4b8182e64eda32ac08b0ff61fe48a890a90caa1ad25bbc29b1f7503a607380e90151188e0a18df282471a4431140ed81da048c9384b17a17210b40544b1180664d1403841bf893e06fc14685a88a8314448d340ef8a8203bc0614b0f8d1e3f7252ed01f2c49295603490ef1482329a0f2c1e500d243bc6538c7b148300ec13d90f883cb302c034846301760a7c04387f5115a1fcc83b8a41058601a434c808303f62954ba1803f0fee1fb4a53825101f2079418b82bf07fa538c2f687d694ab01a49128b8a9483420465742b39042047205dc0bb0566329a518c4fd22a50ace05d8cc10566290496a8a309483128452a8b8a944f1664195832f144d28c64e68bcf00d21c7c398931902c6156463d83291942153c19a8a30939b0ca4441c2a704f6192411442b3998202ec52e82b31106326c37f89cd218e2ff41b1836106ae0d94a9e97fe939b29749a38b8a91072e2c1ab83630516220c64d872f06c619ac25086ff1932345c84b97bd0ced220e3478b8b0e3e1cc42ac88830a2247843db87a10dde19644e696251126221c512c54f2a6127361ab836305160ca46468a4119d2153c19a8b0e910701a4304835706c60a2c39883650ad2160407c8883148234342a785ef162d220e020962929961fa43128891208619da2a9c659230d0ace52e82b31396154c1b182b306c20b9452e89cb00d21cac19496770f86220c28f88ad115622bc44388910fda11e45c58caf139a5894b1480d1144927160b195388aa72e2c6649543115641dc60592311935101625094ed280248c2159ca5d017633044e2806906560ca415985531622058c15a840496232974159835706c60a2c4e5832916ee32345208ce9066a2c425bbc6cd14ba2e2c4e6c4f72d1a22b4443847908f61d1445588912aca589411c8c8304b2326a2a9cb7717aa2f94af78bca856729744e580bb1982271436681fb139a0acc5bb8bd517ca55944968255115a22ac44388912a6211ecb1285531905273619486492a7a08a45bb973d17c927164e289cb170219244e64b81a5a632ba4e6c329051a08a41288b8b2aca32ba4e2c9c517022734b544b8189ee2e025cdc259216d2e061ab836305160ca45cd8ccf191a290458889cb295e03449b94a5d970200cc5fc8c0b17822974a524bff86ca2fca5fcc069261a1cc41b2810f09762fce2b4922a970301a45c0976318152ed690585ba9703330452e836306c20d5c1b28b812ffe2ed45e0c9c527de5ca46574bb586522fe25d5c547172b043c25d926c9703297464d93ef195e34b41b1836106ae0d94b9497fe94bb01a4657849b2ed2302c64d8069008e520c4008893115a42749db947f2bfa33240b88659245e32f252ad01d00d12936275806287ff0cac19482a907fd292e195832f02ba04aa521c4f112d7057498e496792d6259c1d8896e827f04fc5234a41972a333a500c65907751fbe25782d2817702ec66084ef0c8e4a6a05dc0bb18161fbc5008a4119810ffe22b83fe948300ec01a8b8b007e31ecbe18c9b138a09644a28a2d893e32ba500c03929491fbe01c94a5007631ec05d806906560cbc3f780870fee203c5008c2918220cd40aa95e10a8e1aec06c8c27016a30042cc8a27832e04ca500c7ef1942280404387f7101e1fec420833502aa289c96f820b04221264006862501b2151c24184ef1981289e0aa8335010e1fdc4078a27001a03642a395e11981289e41f8625140b094494740bb8176280601a8b8a939313bca08413f8f420ada05dccc10072529405d8069002a0a34a07864724f24a8c0548681032601dc6578cbd186211a4b4d813f0fe602124e2cc9b052231ea05dc0bb2bc212bc2408357006a0d8c01d828b0cfd02ee00a8069281e02ec24f8d0d2bc2258e2a386bb8bde586a05dc069002a503c8e7872b06c21f0c39783630cd6220cb5486bb0176345a35dc0870e5e0d8c33587f70fda424c326c2510777191cc0f40bb895e295436a8a5c80d301a432683bb01760bbc28b806319f6148c5d58c6f17e66044689464d81760bbc03485170776018c4b180bb17e60a649f080bb0e021934a56915518c5193624c80bb0c9a2fcc14c870107760cac4e486bb18c63234aa68d0d2d02193c61d85e9027217d42c896828d7702ec38086ba8c9b02ec3808bf326261fd445689c50c9a1aee27b943f0a4217d45c0464d8d760eec05d82ef138a0d5c0fd836305162fcc98987f5115a1fdc3f687fb22c20a643808c63172a2e6caa6830b1a1a144c2fd90b9140a00f432649c981760bbc03485170776018c4e694ad19d9271605d82ef00d2145c1dd806312c51aee05d82ef00d2145c1dd80630d76258e2918ca68d7702ec5f98701058642dc12c8b8a8a4701fcb6243bb8a460d8c1b0835706ca5ffc03480bb0776) (ReplayFast.packedGroup 6 0x299609a8add304127ee0ac8fcc93ef133426885e68b9f173c53289fb0b8627da69bcd371f9d29962e285c714c960a61c79828b0770e3c2109829b052337a9a7c2e3269e0b92c1cc38f005e55dc0198114b06f0764c1ac42303690926210824919bd44361c7910cb0570e3cc1541f583ea08aa30fc61f0cd5298e2318a628c47055c0ac862294c7298c1c784bb022960ce11b94f8b0631d8c33d4a6f954e2b141e08ad894c745243a98717065219fc22690528b9f29bc53185cf13f160be3b087cc9173038c2e788b8b05b60bc1e08acb156e60b454b582f952a2a7c558982d846e2b6aa7bc761084a337a12fc38529ee097a862c4210ec6092c66f41b1a18a06c2c15c1db022960a638b8342b04f453408a57c985423f22886c3430e3a030a862d7c902552b1e5748ac707822aaa571c153053a1e548624add8b6616c452f4adbaf9e1cdc8868766952715f433f4a8f883e0ea2546ca8d151e2b6c2e78ae2951f171c2e28adc951b2a3c54685c31525536e02994dab04b0e3c20f83430e320ea2c11d82113ce16b44f1582193de29842d78a6cb03f607c80086fb1ff5607e38086fd2061607602980a6a0330e1445c4e43a0320a5c14c8e42b02b1b5c641472589321c928f2c10f23c94ec608793b0b00f01f4b3a452dad4214b2c01d2c105714fa62c585ef0a9e4afc442888b1112579c85488af0b6a1a749f458018976449abffc69709cd449e880962691a705f42c584fd0bea200445688d3014a449cac057fdada205344678835039d5fee0a69380aff3579c34e9208afeb59d47e757e981f248aaa48c07920ee218c050858929215efe0be97beafcf41e49995305a60a4ccabefc4e324dd5f563679526a5df011c28192eea3e3456c0a891f0af9b50642c256cd89fa05cc93280a1001e5b32be0c03101255ef60be9202ab2b145402580ab00da01bc58b80e92b295ede231971caf275c7491596ed01595d8e27e8885111241dc44888af2ebb4edca7385c50a394a9e10c92a6aeb30ebc3cb556b8db2106c3b484e50f5934b63188d2ca7cf153ca4642eb847e0baa852c07f0a2a42929c7c4ab09d241ea921c1432ad546ae94586650ce946a62fa93e727f1428e9b0808aa09f043c921828304e2413c0d090a2a09f490c087976f03d246ac225806d15aa413a39ec7bb085a179a396c73d12864e3c494461d8c3a4c0c3ce86450d89187636386c90c8a18ecbdb41f98c3a07e2393c72d0e4e167a862d0a7218a222c26491a8960f1c64393865695fb2c1457e86d9160d188601681f90e5a1c9c3109792ae7f226c253573d8d9a416a4a6c91112995ca61b3835905154d2e2379387269542f627e8c632bb11846b1c9307217a1fd43089728ae634edca00944eae5322b4a27527ba4f651fab7fc68f0a224bd2b77c19323395b162c5947d2ddd4bee43695bea0e74bec83994e0ad77055c89f569b866a28bab41c4e9095254dab3ac0392cab4dcc27885112775484690880d68b931724aa252c780824b1ab18d5292c57138c97c53c58c624f12696c29f1a59184630887f2ac4f01cc037804f26dd4eee23793bb26b94dce2699372ac370b84830550f8b3a166c8dc52afa55e197aa59d45b028a543a89ec7730f2e52cc89e50e1846e0bc487052a7871a56ca866c75d06fa08e486650e7885e4a9a21fc41521cd0d262218349087d3fde38086fb1fed584eaee94012665582e99994012a99575e278931cab9b1bfcab254d184b2424a09bc175026d4236a68908c96ef0a445bb55c18376002286cc26f21b1567625a959c83c311a40f045378b1614da82bc50920ad0ffe0b183fea1f300ec87c55bf882e57025fcc4f317f14e7e288939ea96f12e4a5b55b7854e547aad5c3852b6d319e0348c669a4702ec69140a38a06028a911c51124454fb627793ecaa871fd4989553581fa33fa987c0b502864c3aa99c259262641b43fb80052b3531be27b8c6f217554ae8dc928ea98716640d48540a973193c8a654a5a0ee2244ae6540389fa00fca0194f2a503156c2a3928129cd525602387b70a224bbe37a86ef05861964977549389a2178aa43c50700f241dc43180072665478e28a80ab28a24a7a09bd3990be604dc07e91e28d3f1bec34f547d88d25d62900c1450a1205cc9008f018fe6456a735cf0109d639aaa33d5170ff61fd42a39151115a5252846d0eb1fa1186643186190b1a4232a18c0f924e9508e087941b8976590aa08c4b3233d4fd68638a4c98c722b463188aaa7df096402f485f88320e0c11b80fb10bd4f66415818ca7970964a5353c78bea03f496353bd8a3e4fcc99153a98cb24e9e12893a5895e19f29b9c69726b94d163c6933788c6451a86fd1cf00a20b74b6490dea64b22b42d19544a643473c0559422a5ef017c32c8251303d301e12c8c06a58f13dc24f941a90cb1a0c4329088a537446c17152878d06524a938d14f006a189424286b524af151c59f522589b61b0a90ec4ab2939480e28493a6a34f00d496351558972575a881c01924ad42de14c9430a15b287451086a7143141a60ab90ad010d410e0ad94dea03f4ea41154f9b803200840374f8b9f163e6a6f9c023003601ba69ec421085a07a2696cd3d0115345e14f82991f19344e943847c90ab21548484d0d89e625aa67fc14d271533ee0c3926b20e64eda676c1492206456a674c17d0bde))) (q (ReplayFast.packedGroup 6 0x2bdc56c8afb221a42bc3bb841710da44ec20987a915821b548628aee92831dcc3558797221a1cdc56b493980ce0ebc1f783d907da0fac2bc87c9154624fc49c8941125621b44888a9b153a2b243b995ab08262afc8628ac49593019c2bc83ed07de2bdc38d8ad8958b0bf4ad586ab15da2be436a8704953b2ac4ad58ab2953724e489d8329071e019c1d783ef07b20fb41f5857908921f245518a9d15362bec83384170eee1ea436a8aee953b24e44368067075e0fbc1ec83ed07d615e43e48aa3153a24e489d8329071e019c1d783ef07b20fb41f5857908921f245519067158a2bb457c84170daa512a562c93f12562aee39b876695472a8c5648acd159e2b1456586ab0ede443476d8796953b56fc54e441388260e6a331c2fd070a1c6c493892f11d6213c425891115762cd48628b4d04721b5433182670e0e127c2be8b4495770bf436c823708360b4255bc06707de0ebc20b877702325134ad387a9022e16fcc1b8afd160a431436a8b0294db2dac5b38a6d124e570a536c77710da44ec08c944d2b4e2c0408b85bf306d296e39d8766929b055c7a847418a2610222d7c1431be909b6033838f04da019c1f585af0eaa15ec53641f5806607d22d7c06707da0fac1f78aeb15760e3c4a6811500ce0fb41f58ee1304e16bc55b83ef15ca296c3a089ee95cb1ab43558b5d0b662b927a8c14d220925364a6806695cf050c6f84ad3a1da0a4c70a45af80ce16bc4a6c1df129916be55b85af00ce0fac1f683d907de0e3c08a98271dc238447278ad315cd3b86018808e95cf3844727854f029a2a9a569c54f029a2b9c5694edf9ea23d2a55bc38f156e077c08a806707de0fb41f58aeb156e077c2f68abb0b5e10cc07c954b02ae27bc4f494dd010a1ab43fc91ef1ec52bae51089d70b66284a54bc42308422a5a574c49d25a92b9e56c8ac515ae5714ad486ca958f09e45324a6d871e29b41a24abb8afa2ade4a68066955f116c0334a7389fa4ef2530c0631ffd25361f683ef1299296e5308a7308ee296a549d0b721d909b622d811483eb09b40fa453d830e51a2077c0ef018614f42bf4a6d85022996903907e94c70dbcb5b4a5f8be25ff24a6ca6530451d060a68e088b5f019c1f783eb0d89102602980a882cb055ca30931701b5019e88c8066811b26244b282f912b9019e0b2808d0b66019a08cc4150231019e1c78a6300ce0d9c23281df14da02342d78165ab9629841c78a6300ce0d9c23281df2b96297c2d8808d871e298c033836708ca076cae589e3071e298c033836708ca076c0ef808d0b5a279a046ca6300ce6094046409d8e761392046c38f06ce11940ec81db03be572c4f787c708121d02033c08d00ce059454995cb013a10264f1873b13d9027604e87cb011a019c0b28a933052108ca7b982508122532555c9f729dd2a5e02580a694df192433b49d98db2514a204cadd081227724a6ca93011a019c0b289ec8f5744ec3d5474193ba2b744f6840989ca27c204ec09d011a019c0b28a93305260eca7b982513b20e3cae58409275e1d044a68aeb15a62b945739065221a3b824a6c9eb071e10249d7874113e241944a5892b0d9627b23a0cacd15f62b045748af315ee1ddc36c8a6f0f510276046806702ca2a4cc1d94f714c660943a08625013a2adc54b86c5129a2acc57986a91f8925364a686ad211a38fa4a6cab5155e1b6483286a7129a1c1254bd82530762a4c046806702ca298ca7b8741013a2adc54b82f515e60f045644a978e826094549808d00ce059453194f73076027455b8ab3156a3b7c557906514df4ed44a5409d8c4a02745598ab515464bec49c95cf155d02763628fbb013a3f423a0c08d00ce0594549983b29ee298cc128a6f1f76572c1c7874115762aac17a8ae48e8359cc1108741013a19247e8474195662a9c55a8aa315622a543a092fb124e571a537c08d00ce05945499825158e0e3cb39822103f6572cc128a93011a019c0b28a6f3076443454b4edf95962bdc1e08ab0952f2adc54b8af715363b7c5594a97b05a2a5c54a82f9155d2a5e1e082f1152d2ade55b8ac107822a7a886c73b0e822bda0b2c1db02c93b7e17898328e370e14a6c4067871e0234194982906d6459c0b4910d2aee045438d84cf1dbe00dc03e8067005e085c0474edfaaee0e3c1a18753006e023c10c867e8e3755dc01b8090811b60a42119825011a134c271812f0266076cc1580192aee05bcc1084bb1f350236c148423304a1c6c268812f0266076c8a4982b0ea655dc0b7808d0e3b0a04978471bb052108cc1295cb0e36076c8a4982b0e3a55dc019983902de608425d8edeb08717c42f78f52b07f17c42f78f46b0731c6cc1581db2aee45243a980330afa05bc33f98218432024a76fc57f1f3604cc2cc893695bb279c4e985c713e113963b384e52b4d1c6ec1d98253052108c09784d9071e0d0c3a9871b223253dc37a87cd0afa3b7a549d829084660eca7b9825071e04d456e8a93025e0d0c26c84e30e361d4c2be86f51dbf19ac33a4a9395ba077c09a910d0c0201f476f84e109a62a4c04b8015003660e2549ca932aed3b7e1c78add03be1f2c3009821307e4ebc76f984189e61b0ac10cadd03be1804c10983f826a55dcc1ec037011d6086531982115270e3c9d78add04322a4ac10c69905713b7e7e88153028e3b7a56ed1192b96) (q (ReplayFast.packedGroup 6 0xeae1f483aa94831e54b8b4a358a8e333a4a4c949009e0134aba494980da01bc13a81068e5f1e34942452580c204ac653406180c202ec55744ad893a549a030cc8f00c10ffe34185091151018665b8c9b00d243bc5e7812b0e5e1c7c34c8c9b00d2018432b83ff065231ec6508631066a28d2255c4ab203a326a255c069155d04ae64d832f025512a62a3914c865f2a7c27584a9203a0cac197806918ce30840a8915b0fe641dc2558d1d1a0e4cbc9db96bf188112ae83b90b12666310401e80812e1112a62569520825704ac64d81e5095212ac2748a9f01060d841b28aad02ae54dc5d381b90c0a13a425595370e560d84398836506560cbc292949d09b254343e1813302ce2a32254c12b155a04ac64d81e5153e13a41b0836506560cbcb4181b9129212a46018c6b20e630b409984d9218525261ab8365022912a664d8a9f025607941b283612d0606e42548365193604ac0f28361153e5a0c0dc84ab09d20cac19785ed0a4a13d426c813322b617c43f98c27188e41dc9bc44a9a2b61fe485484a90a8e5672254c15106560cbcb5185b70b1216440998c4683cb13a4254412b993632dc05d8a9f148204ac14f8c7a8257326c54f81e5196e01a405d812b1862021c65784f708d202ec0348a9f00ee1fcc52a93dd1292494252ac7f3112202ec5c58cbd2c4a078432c8681235a2522095c07706560cbcb408ab3032616248bd812b0fa204d404589490fe6218c2348cae945b0cac19785992a15079664d8ab5145a32dc54f8a5503ca055c513832b06520cbc54d81310b122af422b84030f1a2aec65e4abd81761a64395871f0f4a4d14579851925092a6e05d8699144e020c395871f0652057c54d87a5268a2aec64a8fcf066a0afc5914abb8b1617bc9424a2d99362ad454f8cb702ae326c55d8a2d0f1a115c8a34a2d88ae2a7c52a81e5145a02ec04287fb22a21fcc5bd8b7f170a42c414f8ba72e2e5c745d74abb953e079455e8abb16fd2af654f81e5093e30ec55dc5910e561c7c05d86990f4a4d14942851914f52ade3c691c0956b2a7c0348c21156a319c0348c41265e341a55ac06918422e846338ab502e2456c3f99077276e341a55ac03f06560cbc099859922b65f9c68e4ab386560cbcbcb44a98952426a54fca9f155f323c65b4aad8c0e12a41a94aa3a6f61c949be4a9f80d22f3c1ff80610e561c7c05d86990f4a328405d83290f2a55a463d4a9d895e295a54dca9b053e0a846444a9b97960a745ed4a998b4651f2548c2e52ced22de2f896408b9b17340434775810e41c484445cd90ea4252000c4fb0d0623ec45b95f9120a216c83b82cb20ae427405283092b22104400085cd2b461dd4a9f4a7789f61a0cafc90770596415c84e80a5061256443b7841100021734ad1953e94db00cc8f44a458c1a23b4468863892931a0c6644941808e140c1658854927f02ec65b4939949a148c678487382c648ca37bd233217e57d40b182b88cc728ec1d88a448b67128401f84fd0d52147ca1e8a732ace22ac11b838320ee16cc8704651a87a29ccab288ab046e0e0c83b82610b67028442284498832037c43044138ca24d2a1f7c03f2995019e033838f155e045212fc1571a85019e033808904bd0466c218f5480cf019c08c83ef009e53dc3e6432388e613840c1426da26a11f2133c47108de156212fc26d071e43ea119c78b22fd060e23784cf0d92195a08cc1df0af2019c1f583d908b21f240c1811904be16cc19182330ec6099c5848b2f165a2c9459595ab082e1b54ad6892684cf16cc1ec83af0dee053462f42338646060c12f85b302321f2403384490af20fac1ec83af19be08cc331805704ce1aac37b814308262c4c5a4871bab560e1488a44138e361cdc5b48413289a2d7c43790c51292419459c471b8ee61e5c89e893f082e24ac5b495ab16391bde17e82f5163a2c4c58590c50dee1b5458c426796122cbc5968b252b560e143b78737082e249c49789292276212c46b87a904ce1bf43cb466383be0e3c08a4413882e1b54a2688732895097e033857904da0fbc12f84132b4a2c6a209c067075e0fbc2bc818304be0f645a587c914d9097e08c87c900ce0fac1ec83ef04be2c9c5a88b530646198c58a4323ab4a09b212fc1190f92019c22481df07de0c8c5ba873b0826337c3b18b6f00ce0fbc5ba83eb166609b41c790fb2b4a04540fd8b1f00ae0bf411c825e8827019c1f78b7507d62ccc136838f0466569408a8b1f00ae0bf488743238232060c3e4806708920ebc20b87770646249c20987a9129221bca2681430305104e03383ef0db21b54209871b167a43145b6441380ce0fbc1c78a77065243148338b0c864721b489d8ab68233060c3e4857900ce0f641f783af08260c8c493886d227604642d98b73156e2d3a08ccb65168e1ddca2695a70232045c2df983715fd104e5b885b316c10c8e033857907de1d9c39d873716c5060e03383af07da116422483ef07b20fac2bc87c9154624e45788af515e61dcc0c189271575060e20b8759064621b489d8413289a569c3d48abd022e16fc366983705ca2a44119823f03062a641c288609273019c1d783ef07b20fb41f585790f922a8c49c8ab115662ad439b8773082e2504493913b0f52419436a8a9f218a2ab24a0c767156124e649c8067075e0fbc1ec83ed07d615e43e48aa31282) (ReplayFast.packedGroup 6 0xac4bd87d70f9a116422f93ed12a22ef44ba949d29f207ec224866d1302081c4b483410eaa5252224c9930fae1f344c8873705de2574a4e94f9226a259426b8025217207ec9f689510ec21134231845f131256ac4978911124e0e143ac846f0a4a138401689830cee1bcc12786d72192331c38284490d32255c5838b25034a1f0a89ac1fb12ba1384267847308de0c3c82e89610d9219dc10191350cad527623982370472259482e8982977b26444ae82ef0932515c5de823712c94fb64c987d708b200b4015801d004a25ec4ae89891322133c26b90c30af625d428c95ab125e244417793ec8af715eca4ac5ad12ed4fb67e687950e112c963e6876108e611c4b3781b30b0247843d9866b0e661d4433b40e781ce2c92214c37d08160edc21446058c0a14aa4e6c9cd27d908ce212823296db1a4c5b64acf89d62b3aa47c2ab2b3d43a62758d9a87830f04874461f848e187a86cc2df21b1332e0308cca972312ac5c8547b86b25f927b4c49d1ed151c62819494a8cb1becb734c0189a2300241fc29b107d4fb601d93ec989b053462641ad837606b2a26c4692ead5116098894c977b11cc5de40cd92d225841f880cd12a950e64c0897508ee25da9dec1871dad4ed60cd86eca70f08f44b241dda70e07744aa5387805a0074012802b12f508ce27084df06d6107c119537d87ca44b29bdc7530cad4d36b328fdaa697138426b933b88425e8a4e0c4b52a6d26f635389a28d5b26f435689c08b5f055c2d742698e9a1562131c2690696098a97dc3872c3d2dae74f8b6b1f794b6633786c2a2ff1d843bd917e951b0ddc54652a7893e021c928c7f5014549260be932ca3eb1a74af351ef82a25fe28f4c75112ed4706bc09335038649aa2b9c4df09ae15ca8dfd2a10cbd465637f96a8a26741dc4489132a2d3090c335513d93061b544ca51358ea625a24cec3b30762267288bc4cf003a024c1f8809096e717d45b9511598c65602889c969076225b2888c97113260f244b4510f8dfe5a32886d3b7046e4416224884504c143ee006820a8c23126c28180770c2202121cbd419072d43b608784bb291d438612880f900d5437e0a08b32a18b022c85585baa16f144c03f85972ffd104e2778412a167010424e92bf110a223c83b88910fe242049db947f00be017420c80df0472040442850af842e088c017509b828637e284ac7b10f1541ee27f804702fa0284838d33b23a141b6250965ea09f2c744564ff58b1654927a8d6190b753b6ea359216941328744fe82f914112d2e5a584ef090d384616d891e9a63544c48585470c4a45a42dd42838dfa0a641658d3084e337cc141827123265a4a703d7e722b537ce01a84b12c4d2a6e1ca8a9a95cf055c5734cdf8846075c2324ccf860209841a8844099930abc8a54caf82b232ba65ec7810f4932be0a681571c0d3286040804d2dbd302e2cc85131815322607580e70bd531ee211842123a531ae06f840f10c12bd611e981491970c4457a4429860210ea1d5c6bf1195049609284290755311e1fc92a6874f0f941d34c31843255620edc1db239530b61c8831308c9309e206843a98070e2c1f5846497b710841f9830f08c92f2e1c084412226587a5d7c4b122f12e9ea60808a970b4d340574b7fa2221da25bdc76304960dca5bace050e02384246cc6ef04961bd2469c4ef09091b462c584fd00f217d446994810da61b4405288d90ba92dce27e8c630a412dc63db971d0bf6247c378844d08be138c33491f506e52dbe34786ee96db1e64361414f8872053c8594b6b85963f72549cb6b152638ca5b5ca9315a52da63418fe496cf1d942c2452789b213442934a9b847e2a6a5b2c45b228d2d8e27e97d296c351949894b5fa312445ca4c4b5d88b61f4a5a9c1992c1d2d468c4907921392d3e22d87a1228d2d3614895328d7b0e542c246b98d721af42734b4ba70e5bfa5a4c29d066a5c2c91d80d8968f0b0c4904b458f321e748bf4b3d89921aba59cc4a1279d2a2eb948a8a966b1d3c1a147ff84b21ffa599c0b50b22153c95f8885111641d440890a928e12cbe27b849f27f12cb60b082a922952cae11b82f92f9d1b7e11e86df11ed2c9e0758568964b108c0dc4b2389fa0284a0095d8963f223c3f8888520ee5eca58ed1af10ce50e42dc4b1b8b162aca58cc5ef0b164ffa58ac59902592c4e2588b0d8bfa413a585c5ef0b1653d2584d0a9116257f2563c279158e37ccbbd8072960b1444442962b15d92c0e143919512912c062a395e48eeb0a643ba4aff8fea5cda57ec2931f752b2e149825915952bee24f92d895f300fc27e84a12bbd2bde45595fc95eb0e4411f828a95e7244ca704af18c9e12bc2f44aefa3f25262159c2b310012bb624d8885111254a445785ed289d2bae14c8f4b15d60a443248f3095d70a5414695191e81183e39f860e95cb2c5c0da4ad9a492529a0f6c1ed20d9146e8fc851a95af53b46419624959f52dc0314acd8b464a1a4a0c6ff12811ffe01f94a70ffe4272565c6fd2b0500063808000897312e4276907a95931edc8df971c958b145486f4ac18706214255ed47b01512ad6afe8f4884d742e402883192d9209aa559c0792f212abe4ea89eb0602277a556c38103925114a6c4a9b885a5c3a546c74307920ce252ac5970bc10fa61f59576874f04941d340f581ea3fd2033c0e500cd)))) (q (q (ReplayFast.packedGroup 6 0xd044b687730e5a1bf438083c11f9a26543e4852a868344b44ca82b90ede1a643964203819a060c4ae898905fa25840ef808d084225a44c9830f09c2009426b83af079e0ef44b6912d074e02a49a788d905cd03360c1830f07d2100c0fd895d132626244c88969137e080c066895106820ebc1e79111077a076c20f896c86830fa420181fb131226444c989bf030625744b48203019a2544ad58933110225841c2830f08e63eec1a0867d08861f3c4b8905d184e2592221c4df0056445c1f883db12aa04c45734341932600b400e8025005615f42bd897a819b060c4ae89932b56249c89d83410e3624cc440892f122225841c2830f28ae25d433684491f76033407e844312e111264b48993061e11cc23883af077a25b415c86990c8a1c1487a913c880f018c7594403830625744c9899112d2250c493913b06822b6a200c6fb1c810fde24d8dac879f264c4b483cf12a90fa60c1802d003a08b427084cf0d860c3c1f483591f290fa60c183cd92ba25a4103898086b3105c4c942098b8e255a0efc95d13120c044b84183932608240c181df04120d2c4c941df843a105a0c1c18304121a644c9830f03be0b041a541df8306082434c830f099e007415c80928307082434c899308e611bc0c1871f0cae105a0c1c18303be232c1878421003a00941ac86730ed201b21acc993082e08220c1c2090d32077c11f830f08e611bc3e7905d03060d5c38f828b0cae12ec33a418386b20d741e681830802077c3e7842f0fae082434c823f061e009426b82e30152176c20143cd9326082434c830f205e0d2e1a5898886b3077c11f830f20aa0a2a1a5c6ab12c1060e104818318620fdc34c8219061e133c00e89a8844311cc237937a8307138423983cd04421d4c0c1420983be0fa427084cf04121b0c3e7842f164a181418791e70f6211c449f912284130fa41a581df047e0c3c267801d004a235c832835d06b20e343e787d7269e176c20180930412101a201c30f205e0aec201816102c606d2104c13513260fa4832838d0c0a0c3c4b8846f13122584224896905fe08248038fff1c7e1d1c806506583be08fc187834b0516181469183e920ab2c940ef823f061e00743e7842f05c6479c25d9594a05f133c00e83e51353024415d48d786960c3c15c84cf003a024c1bb896087d3077c187834b1196264c27084cf003a009446b86c30d9219cc4c8806d07d225a44d483af07b61cb43b9896c9353108400e802500da26a415b48d78722232c210802511ae445c876846491af0aec38443779fa23e2ca5f94ce8697264c0fd834b043a08844c8896106ee25a2224c97113225cb44b4434b9326077c23984490696235c82e87ce964b1d843e748d783f625444b8898113060dfc39f905511a224a4b0f89908697138426786c30c0a077c11f830f08de0d2cb2380631ffe40dcb90902e8697077c2108391089207ec4c9830f08e625444c0873f069641743e68991132a1dbc97d86091252119446b97588893181427084cf0d86348c0ef830f089210843b4434b8e7e1b344c190551322320c468834b12521daa3b4c23f09c2009426b934f23ce52a454d44498c0a138426786c31a46077c11f830f004a1f3c3b0842f15364d3a20bc9810d4e26221e0c41706471ddc119d0dd1285077e26b84e107821bd482d830f132626544b28989130641944a588ef125657244c087cf0f9a264439b876912860e1c4b48951065208843a981df064608cc60143c1878210943dd8993089225c21e0c993164a1f241e0486d9f820b2c7514703a1be3c1a1e0c52b0ec20094016801d005625944c4897b13221cdc381905b0782260c3d986d70ece249c47595c9130221b428c867312e921b623984711a521ccc2d691e88e071cdc4c484e109ae1b3437986710cde1d9c4ba8981125e146435389110e050f0639b847308de1f0c215871912da416c4c186d70ece249c49788eb10da2444ae489810782258410e86570ce61a644ba85190e05416e2399168964b264c4b8981b089325944c482fb081a138426b89910e6e0e0422486f3048619c43378769296a2c92224c3810e6e10ac224896c977b55fc0b44abd88e203cc2b449bf8e861cdc4d849bd957a42e24d4c4cf003a024488b81da934b00b400e8025005625c44bd81cb12a11c2654989608d5b3aac24d8eac88930edca1043cd879a26a44de89a4879b1ab435586a9137d0dde1e69106861f0c3c177847308de264c4c4827b04e6264439b8767125e24cc488888108922c9438486990d56195c4b0875306260c344b4897112ca0ddc1e48c268e130c3c177899304e6264439b8767125e24442248b250cde260c4ba827b1312138423987090e0a1464366913d0dae25f44b285fb061a10bc3e1871903052c964c48473130219d4353866b0d9a1c12224c30f1326264439b87671252235c4978911124e23ac4c482ef0ce619c44c089830d4e572438289650d9a44f4186831112c21f5cae285fb085625b21a0c47306a208dc11c949d12ca260c4ca905b0d9a512a187c99312ba0bbc2398989132256ac493892f227624441a084490f9e26548328965061e258435587050d9a416c89e444992ba26244c895ab1266220423984710f9225c418e842920ba25b433e867721ea15f42bb875312a225dc06889688683264c4ae89910e6e0bbc016801d004a) (q (ReplayFast.packedGroup 6 0xe9e24f94d0870b01dc566949a86fb04e495e8b8086f70f84ae541c9879207221afd6250d46021a1acc4eb1ff10d462f78fcc8697055ca884343852e3e621a0c29d15f90cfe5b59080867331bc74f40018d060004358432b893e0ba2194c15124910c8e907849686231ecc3e6430d85ba248217fd60b05f705f436842eb8bde5cc2133c4f7289e4fac249423389ee35ec28e422f80c63a8a112c0472add08260048fe284070d942b4410586fe43fc06f829b020a58b4635881683bf077c24d84a11b89077e175903883931d0c54687e50f2d06be0b095d083070df445c4125a7023d1a046c9cb2e0500b6016849d0936372a016cdc7094240ea015d1010cfd00966c1849b1b09007600e81af011a1384239847109ae1f1418880250cb21bbc4c88381005a0ca43a7802b1312265489e8411024a10ec1d78183168a1ccc3b687810f5225b44a583b312562584b0f820283070d7c67195b304f648d41128676824b21fc4958311288e2642015c02d062202340d7802a805b007404687c5132a264401286590622007404687c5082200b417f82fb0eee26244b4913d046500b64c8802d12d23044188841113220e040128659003a02343e28989227a25b43d489432b721c3449383c511d6258432f92e1270d00b61888411132225a41c083b12b7100964c8898913061d8c012802d0622007404687c508e611c44ca896912ba10444a195bb125e0f14889884b12c20cac3c092e10e6625943a583cd165500b6012802d0ec60c4400e808d0f8a1384239847109ae416c33786f50a4a45dc0928969130225841e2971a824b0c4404692e1061a444c7dd402d8622007404687c5035e077c17f905b05f626544b486cd08160c8a015c1df188e0bfa012c01d011a1f1418887630e9e11cc23883290e661e0419f876d004a249c89d899513b21ea4b9e8964804b511c188401d830600b4015801d004a25ec0d7808d0a565ce40e481af12e22624092808d003a133c049809107fa0bec1d882091f99060e11781828407080c4c0422f805a00ac00e802512f606bc177808d024a07264b483290e9e0d0a092c1af12e226441c0808d128624cc440905f11ce255c4b6812512aa07241e38348830706bc4b881af2e7214ac133808d045e0ff40c18fbb1f9a2624104c7011fa202ec5a2418384ce08bc10481bb03060bec04683fd12da1e0409283ab12ae26042078bcb13210bee046896d13124b8417d8964830706bcb9c808d07620d040c18b45065225a20c1c08d04ce08bc1fe87a50ef626240468267045e0ff416081fb076208240dd802d003a0094015897b132a060c4b495a707f6311c4a5894f12a22574424888106fe333a117c1af2e720234239846f08e20bfc6659177168a08bc3a78cbd067108be10481bb04ce0bfc23881af2e720234239846f199645dc7dd899d168a00b400e87d522fe1d2c117834b06b2268c1a8840f17950d661e28377135e1aa44d64351933e04944cd434b93620f144d3433f8822102c4d942098412264217fc96105fe262219ccfbb12c20ecc4b64209867e082419c81af011a0d0e8bf87d48413023413381af134a08241fd897d12e202341c081c512ee25a4a6c89571252049442e896d07620dec0fd816f07fa1e84384433f867e099a1a0c08d0e9e25a219fc08d0f3e05ba19cc52b18cd0c460d7897084cf0c4404684df08de25543d0826719965a3c4c4852b1a461c040ab909a84cf00b4015801d004a25ec19c81af12e225541d7808d22fe26544c88411155a099c4bb43398f3e0232188c08d09be00ac993862312a90bae24e8dc8835f02340d7897704131d3413341b1a1b623a20d7c1b1011a00b400e802500561f1c3e58989132a25ec4c883850e76060cab584e512ca25b421081ae8307060c10441b18a8e0234016801d004a00ac4ae839106721f1c82d8989227a1f2c295897b13221cec3b38927125e23ac89d891105d626043a58673011a00b4015801d004a1f2c4bd87c7227a11cc237847112ea14646958d290e0e40c42bf858722ee2d1439982ef164e15cc07580630f02108c0ec8cdf03610bae82d8983011a1f1c4ca802509ae1b7c47b896506a20c4421082eb0f5a060c054433992ba0e442a3808d09c2137c267846f005a0074238802509ae00ac4c4934b06721bbc33786710a5250e44ba87cb12f6146467890670afe161c644893686731f1c046430f8bc23d52110c5a310cd077624e83f6830716fc2e18abd12f103361c5833e811b060c2398471019a02340ee895d132626244b8837d0f9e1f5c4c885fb0ed624bc4998911110210a44b690f508561d4c36683590e09080e112822083bb133c27080cd03ba0fac36483d90056137c1f68131222e0234187845b13260d2c4aa8f571c7e04e478541dd819a080c1c5808d067e0d0c0ee81fb0e6a2594c198990840703341c5830f0842119404680cd030611cc4ae89930c121f344c8949d20ba2b6c33b81fb2ce507760c1895c811b060c4ae8993019a060c0ef838b061e13842678989011a0bf4210896118060fac9d786c3082e080c7e8896d078625540ee95a12929080e267801d21a60af40ae8090819b03340c181df09be00ac4ae898905fa2584101911708b60fc41ed944512a9080e0c1895d13220e140668993137e25a4ae3892910ba080c19c81fb13120bf44b081df061e) (ReplayFast.packedGroup 6 0x221c3f6847b08f2017c0ff83048ca31714a2f45db80f213dc24f8469115a22ac83b8891226642049db962528be559416686db059e038c12d886726da19422bdc079008213dc24f8469115a22ac457907711221fb484093b72c4a517c02f823d0832038c12d883910d220ac47a865f0c26219ca4085910319137e2ed8f4506960b542bd8f4b0d9a137c03e82ef093e01a415684f3286a4a5434786250e0e1bbc37395fd28e23d82373c01d0082127c45588af25f2171c3f684d90dce017c12896668e0f010427b849f08f6532c442888f111222443f888af2c4a517c92a805e8ddf31845628e7e8af73d1426f834b1e8a127c28b8f431e9a002473d857b257d1b7e15689c889bf176c26f4651907216449ec45dba5763d2a16ac2d50bb657541a544178696105c7a645db8bb60b541a582ef1e8a313c6298e010dbe39e4953828d0ca23cf44e491088ca3176c7008f4518a6313c1a582ef0dbe39e4953828d05aa010427b849f00d21bbc79d86fb0ca257a2377cc550e291b7e2ed8e0106963d1420b8f3d05ba315427b849f00d22dc479c86c98bde5aea2edc5db05a9171e020907711225314a3c96248a5701a4237442994ba08f424f956514e60e0c88242d59e860b542148f4489af4d945c24429914a380a201c4032b6d0b5616a8f4284d70a9416e851504d50b567a2834b0a56137c3648037054a127c28b82d50d9a002437d8e870b8e135a16acf45069614ac364827b054a127c16a86df085235ecafe86ef1e9110a613d849f00d230146bd82332bfa17b42148e848ddf09ec8f0971d28e257fc22c86970f491b7e16e831885ab09ec01b82a505de010424f806918ee31cc63a8d7b2bfa3ddc16a8e8909ae1894a65847b15b20e0c4429077221a531226bc27b09ad0b561528513300a09ac16a831e8da3038c0c6882b117a157a364c49f00d2315479d8f3509c21bec79e8d7b046657f42f68f392e3a2dc422f82dd05ae39e42b397df28e114ae1a5852b1e61187eafe85ef209d181627b849f2ca65174b458a5d2aca18343a288af04721fb4423838329fd14ae01b84f3055a49f413d953d19850d2e7a28041093e0d2c29586050c3e38147ab8925053e3d3c355c94527520d7a30fcafb04b22dd4ab246058082127c3028e051e663d5c30f8f4f0cda193c257867f14a6094435489448cdb055c49a461f893e4b52302cf4b287e22b43fa91891c0514ae1a58f450a56181479f807d09ee127c03483a704b21fb4ab288af0e02139428e8c710bde59d47ba46059e8a0d2c29585dbabea3cc2295cf3f093e145c26f87011ec6018c7438af9257d139638086ff1ef1137e24f892d088722b444392bf1e850d2e7a284e508860d2c26f849f0c8e317c70284ef00d212bcaf0928d02ae27840b791210d85137e1d387e91122191cb1284af241d0d2e7a284e508860d2c4e4828d0c8e010424f84df128a021c12887f311223604b1244df8fde38021a5c49f095e0b4c26f834b1c01110e2728f45093e110c2ed852b03f61b3402b84f7093e2bec1d38e090fd61fa43f68887112222bc23d84792c4a517cafe851d0c4a151ca5286590ab6383c2f685811baa19dcb8e839301560a2a2edcf4509ca127c29584e508863d142ed84f7093e01a430295fd0a3a17b430f8c611e6a3d8431f843b8a2210ec22497348c3f3d1424f97771e8a010424f88912c4a1964a4187eb00be0bf48f686250c924c2470046058bb6010424f88ad115622bc3fa88910fda589402f865904a20bf40438a6f1c01176e24f84e11c122bac969444389ca3d142218f3f15f60964ae68e128887127c34c84430a57381496a8f4e8887010427b849f0886138437f8e1318e631d41ec8aeb26123da43f98945295e1d14448825515ad110e7b284431c11139695d84e51e8a13cc03e849f0bb63d3ca42801d18be1a3c03495fd0a563d522edc5db03f613dc24f805700d20e9c3f587e90fda221c44888af2c4a517cafe851d0cb2156c302862508f6187c7b0460589e64a5415a86048c3f14443db8b6e8c0b18147b0867715165c72302c5ed0d9a11ec23c8547294a18146028e850a22112493746058d1e14545b786f305be48fcabc85808bb7007434784f300fa127c034953d18aa3cd411985ef1e7214ae288844909cd139695d8f4509ca14ac7b285291e9d171e31285c388f615ee89988848a573d14272852b0af61bfc79f457b9e8a127c7ac8573a726425a295d56504b23cfa294c2592b9913967a290c71e6a137c270c4f7093e5d2a26fcf3d0dfe3cca26bc22b0c3e19da0d8c4f7093e5a2cb29945d14ba22ac45787450c1a08e444887ed0c6e320cb4f94ff11c603840d844cfa7e657f2237c01d00724dcc278807d05ba145423784e688e71624b7f447182e206a49358ed688df13c401c935d0f0a1bd2224c5950f6e10ec3328b6e88872bac8ca443ba3c21e6496143cf8b0e0f3c2c244298a225c743db91e116e2116422f95ff05ae1e942b38a54882f145c207c0091e89100e28a868f05ba0a9c13d966887ef20b47174327a25a1f52192c325064e1f621a2c755071a0d121f5c3f9275d0fa620c80df21990f6e40796fc87b32bac04343cf8ea246d21e6c59112790f1e19a96fd21090f0eaa884bf29190f067fe80631d5d07760ee9003094236aa1d5c2b70c3909361f982bc848f0074123824d005d))) (q (q (ReplayFast.packedGroup 6 0x47847a4499b89621454034914d0cfe19d41288665060e2d1c94549998e022bac28a807f00d231549b980872aa21fcc2f685ef20ea3ce43db93bb08e227da4cac1f901e9264e2f78d87143a4784b8e876d87e60b020f6c78b00fe21244a782d500d207b46bf8c5f1eae00d42588b4b11a6258c7aa41ed929e0b54424878b0eda012c01a851509ee01a49608c7103da3cec57882810c7e436493a8547251658542b785790d761efc52a8f7483db01a401a92c118e24dcc258804b15d6145403f93130ff21fd485488ad1326248cb76936f2c2a094488089950a3226642a384890b0618940f680f49333055c35d85bd24163dd24cac51d2bfa17b44cc8f7493271fd445687fb22c2553c5648f748edb14546c484ef13021624af085470eda523200ec01d215d264600e8ca09313007485b46b9803a1ae24c1c01d24d1019e00e806681eb007407a4065803a0192072c01d01c9260600e90a492fb0074994497b803a5b2a4bcc01d22c91df600e877c92ef00749a04975803a4262273c01d09cd25c600e904c805f0074017478b8f163cfa4b6c6830df601dc14f940d22e61fcc3fa932528f91e2e42483f91e9a2bac3a3c6830e0201dc27b8b5f231245cc54c87f287f31d1c4a7437b8966193c31f828112da590c8db954b14ca53c426884d32b960dec1c783f923264a2c3df878a92db12cc83f496984a209d41448307097a487a4b2c8ab2a9d258625882d292bb1c04b544957897619f24aac27900660224bf680232ef6481a4a7c94f1e8525462cc97c51629253e4528848927f4be444249138562547a473d36702e245b2471c2812c950bb613c84eb054e1924a09831903ea0bb244ad5592fd521260e68e02902f180488f47ada46604d485f828d09e20a1c259951300e6151c07c80db1026203c8a888c924e1146e2c5851a8edf0a04bd446e78dfe238a175c91325a107363a981cd05d624fc85f82a92c6a48cc09a8f411e621e5419a8287096601cca8980f92aee151c06d8a2f1472203c28c88c90b790d2e1a58a2e839b3d1417588170ea61b9c3d681cc8dcf1b9c17590bf0ede1d4a373c8e705d73d147a18753102e0bac424893f093600c49c6894f054a3cc444a88bd0dcd253e24d80790062024c26684d127d24afc5768f48927f00c49c68f4a90931d4c17588491e89244684082872ded21267a18031271a126c7a58f4d0f0b5214af444439bd657a2175cf451e7e0bac40b8f4309363d2c3808442839b073479f42eb9e8a1e1440b884905d5239e96087528ed313f43b448e3859650f246bc6592f51232e2688540917b126c5829606898f126cbc240118022131c9fb820c8f5b00c427887ad1dae317403491b72a1e22e69b9935d07461e6c84a47ad80d233ec45c44e5aa2a0b1448b88f6839b22f43c28f45102e13c43d68ed702c2452c14681cd09c91eb640b859100f21eb47a648bda5822fe43c248b980fa3174b3a8f48888713f4221851e912b3d0c7a596071e6113962728f4d1e96315c000484990923d1242ed36b01b1212e2a785b69093212424d8f4290930074279932908862ad240bc6d51cf5200e27b851f115a22ac8d7839d0b7616e4a5286b685d73b5c7a1849b05d63d243f2c68f28e10bae0c382ea8f5b42ec400944d1e951e1636a96a71cf63d347a18f451e7e1da685d9401221d1b5616a8b430daa1d4c28a93ab0ed2012c055806918ba5a4a3b4c7530062145c3c295b50ed11e1636a87530a2e1e143b48797803a4b3c27990a5024e4c723c2c7530a2e1e1427987688f0b05a498e476d970601a42f784491b0d1d3e2c585ef0b711b5636a874f0ea63d1491990bf0d323d343b681610edf504415c476d88d20a3401c84f11dae14b431284b1090d1da60318f428ea70b546be474f8daa1d1e16a8d7d25823d2a39dc33530151b56b538f451e7e3d347a186ff09365d2a2f0c2851d01137e464880f01b50d2e2ab834685ab3d1416a84df06961b54020849f0bc21cb614f86aa8bc30d2c7014417a37245f21a5c41705aa3d141a585e08e370104234871a8bc3178473d471b91560c94455857b11221d74b1245e18d9a127c38d95fd0bc23d2238dc079008211a445583250e351786288804109ee127c28e85ed28e21edc27185e70bc205c42ad80a12252517a38dcc5b0af51b9ebb18f4886970d2c20b84df05aa3d1416e86e70a561c363b197728e0f473c00a8515158a024c26994a88dcf01a437387071e851c26990971c8e0f0b7424f80692c0e18c49e7888504a2224418e96250cb21bc43b093208dcf0a3462e8ac4882f137c16a8f45082e1b9a377d0772e011b9e020849f08d23d3437d95e914ba22ac3ae8e7b00f20c942ed44df9e96137c16a834b1e8a010424f86e70c8e1c3436689c90d1e0a34377871b0e0e1c24bf98087128a1fcc12885c725f21ba433b471b8082127c6ea8a0512891c361a582d51e8a127c20b8e7b0e1a0a34155871b1c064b5c62c471b8082127c70989451eba0944500927a8e1b191c034820518ee1c52384c4f7093e4504a718bc7178615ea383c49f28e11bbe27b849f2f3a1964b128893112a1fd445780870a3a4734bf946e789be1b567a2849f1c064b547a142058082127c36286e722661fa402f825106320c7c16187c7298a200c44a96250daa288c1028a748dcf559450e820514e10c1645688ab115e) (ReplayFast.packedGroup 6 0x151c312916f23e5266e0238da7171e01f425796752a26266c6d14aad82c248ca54cc0472d9a35aa542d7ab26fe3b72461c047278d06f659788ab20ee42044489625047a1d7424f84f728be22bc3f688ad235e4ff40bb817b008e584c03c85f508d2529c991832504b606f4461452b81e217d442484f708d226c454c8d9d0a565194aa288ad073a362c5428aad1ab2354c5968d5b14830a745204aad8a2e00246cc4a8581e217d4aa288ad073a0a4c542970a8a572ab42954ac985ba1c32295c52b1b4d2af63ca91a08a5736646ab8b8f0a552ab627b80f10bea52644568da7235e01a45564ab58eba1d7c2474aad829a2e3c03e84af2cea544c9b18da2953303c44d88da4951b151cb7c414b82960f1a545c5112956460253ac0fd2f7d299e0048dd2920f126c02092c72c4a017c483847a94cb011caf486fb115650f483b8429276d26fe99091b28d171a2c32f43bbaa6211ec1d394a50fd10ce619c83bb01e231444df4a558a2212ec347828728ee4edc840817105864f4c37983170f8219a44ec936f1401294e1f28316940300649ed49d9962a25440b749bfa58251dc71543bb867226fc078884900d20eec5bc8d3f1a8e1e8caf08d4502de05342ab8335068e276a1ddc49f00822cbc45588af11221fb4b12865900be09441dd8e2a9397126cb279462937f03c495d8c51136236724d9c0f9067d26c624f80412fee2cba4d4c5110efa26a24d2c2ad0e0d0cfe19a80da82471994091433990920cfc19c494fa6ea19d219fc0f1067e253c4d249ad8bf6279a4d2d2c11c55253e25d92c10d1e13dc0348031129e26947558047135a3eecae881612b0a3c0a4d6c04700d2054c4d68ffd135f55bc4d1d38b13464e024d6cccd0c1926965fc89a493531444a54909f09cd269603492c109761a3c4a785f509e626940a98e9f20f63f6434780690a2252a4306487982a621e490449a589ee3ad4023814d2b0a3c3c4ba8fcf2ade33fc67489a38ab65b72306c4f300fa1a3c306499b8a8e4e0219fc68f09ee01a44cd833f1c6e350caf08a47093e05342a3878d23510cfe2fa89a3095e13bc32395e1134a0cfc5bc89a796da46aa4d2cd3f01fa4b1a4d1cd47067e386a4cdd2bb1f7a4aec7bf92bb067e36724ccc5790ade299a19fcb2f27e60e9a19cc84913324b0471592c101e20ce47de85f525822f947ee4339a58222ac45a88351f7a17d483b84bb2582266c19c833e933700c4279804b263a56d4036813501f2075421c8fc8867f0cfc7614999909213dc0788999133656045978d510dfe350a4cdc8af0fda266c6a1899f893e57c24cdc8ad235e17d44cd8499093e351c6a884ef0c8e578463784870a8e34e400a814d2df24a24679499b915e1fb44cd83a71a8e35442579722933757c469f499981e24aec2fa8999165e36a45f28dc093334aec7de8f7f115e1fb41d38d9c929f1454a54884780625652306c5110892139a272d4631156224483b849b008e584c591908128fe1394a73410389360104963962500be040c306823919061bfc423484998a203c23a9c07b27bd1ae6891802a85ab12ecb76936f23c211249b486b9005503c67a280f1129e1d4c259828713360b521fcc51109ee021c8a087f30bda58c216ac0f105aa253c3a9884913320fe23c5c0770f152666034803509660a1c9a89373258213ac76f80870fe61fd4456907700ee39ec84081570586247c7a4878b9576579c34e954e8da30cd43ca89ef240a276a239c4b3050e19fa115c4b3050e00d4327822b2a9608b415195ca85ab03c43a98287129e50cc1fc88491e6225b47a641ed8d061bec023807909ee11a4af48443287a2c6445688ab059e513483b88910b1a4edc368849081e307b40788e7d10920b546bf894f25823d5c0348c5f0f160dec799940d0fe641dc84082c3276e05c4448829f008e00d403b937302ae11cc5b1891f133d11ce27b85170bda0464187c7b7244503c63c5894f05aa03c4034864f1afa12cc1bd8281306107360b882c3244503c6187870110922bac0f681cd0f16253c27b82d508e62d7c8c485ed0ff6454407886250d6e1e344cc85ef0b621e543eb89eb197e3f3a4ccc70123121fec8a88aeb0c4a482c35b40f1a3121fdc40787f320ee13dc5af84af0e021a64575807708d201a48a685470aae03c42f78f391d0a011c9db8157143a29c44f5867502e20b048ab816707ca19940588c6d2d2d03c68db84d1099a46243f9907509ee2d7c2f68035095e01a48c080f10dda246489340f182e203c4935912703563b5a4c9d3b7119705c42a044738e021a64575899316bd0c3e4248aeb0f16253c16a80870ff242a47a584af258213bc34786472bc2121c361854702ae1aec00b878d1b0e11cc2dd41ed85aa26646bf804b129e00d4034878b0a2a317c42481ed15e20a0432790d924ea151c8db96150ade15e435d84d12c3610c418741ed80d2266462f878b129e0b546bf803526e6012c25881ed109201dc27b8f33281a1fcc3fa815720ea22b4465852112465bb49b7961522024da44cfcf5523ea2aea465c06918be4dcc28a807f0a2e046423888cb277526664a782d51afa12c44cc899d8502266e327867e9333253c16a88490f1607b46be803515d613dc4cc931316be1fec3f985ed22a2458483a85ef13361d943b08c6d08e217924cdc5ef0e02266c31286b70f1a)) (q (ReplayFast.packedGroup 6 0x144437986f50cd21f049b785830bb2161a066c2ef06ee0b0406647258bf64784b8e86b187ea279a0e7c33900ea37644e5833900ea073c2758e26839f272c451868b067201d407886b1125214542fa84f7293222d441a88b322c21c0402584eb096601a45698bd10e4a05348bc80f90216044c47381ce8a57145402580690b3206a48b691850a5524a627b87010bea526445688b3121a24a48d784eb15a612cc2fa8e351c621724312894daa9605349b1492983522f041618e35232217ec3d38c0a8d6303c42fa868b09ee526445691af1396228c19c80750d6225346f78591023e16e43c691e11c611ac62fa84f7293222b41ce91af0e0211a435894651c691ac62598dff177e37b45dd868305261acc358878f0f261894314954b0a8e25340b392890b6e37ec2c685fb11c22b8449486ca91471a2c19c807501e228cc6eb88a31bbd28ce28b833900ea272c5268e2a939703c419c8075136235024d9c70112d3127c54e47ad914638aa392c04b12d11a2e19c80751c6503367e8816f08720cd455280cd154114aeb0d82df09cb58549b791010ace02f407b4121906622c49fc407581e214ac03a812109ca1a2c39284f1236e12cca8989b30c4a17d401880690f5a2cb40b08c9f2296543c14685c911723f1a3d6c4f1236e12cca8985470c96189402385f500d258241439233217e01cc1a38135051a4e042e487ad15b23f3c2bc95888f5b1eb47e949b38a8e18942fa84f713651c9627891b70c4a1c942c98ef10e4a011c2fa84f718de1c04a4c82932c1622b4455839d20ee1ac4840868105863bfc48f8efa8d171c940348ee3139613c48db86250bea3dec59690bf1efa0a3454285c90d15272e0238c6f0e02582c345c07d18fe3e24b3a8f8489cb048403a852b0d1613924ccc4f109d6575cb6d97c08d1713c407885f509ee12cc8db89992a261a2c4e58e9b165a3a743d6c795066a1eb24e5c5470c4a17d44d9c70129320a4c456814d2bd91a2e25995130a8e13dc34585931d351a2e2fa9499115a46bcb7c8e6689cb03c42fa89991d15048603a80f10a5601a409089cb09ca1a2c4d98a331f922a1427b829d146e1bec0188fbd050e32ac7ec8fdd09762b6e5b882db2c4d28de3ca85f52b0222b48d7839d243528ce5958fbc936703c44d981209397011c07885f5006213dc0348c6f0e022ff4a4c960b115641dc9db908102e20b0c272868b13963f647e4816128aa2c546558fdd0742008401480bd22024514b0a49cb81e226ce02396cd1de913966288f7e8243048427288a31366228c74f49b389d63ef2451c631139513966288e8f09d63e32090c4e5052633ac09088a31d3e17d427b9499116a20d4459916111562ff438080311366053437c84cd0a2a5c6404849b38b162614a3e48a39fb24e4474f412189ca33ac090811f1de9048667582930bea13dca4c88b5106a22cc8b088ad104246bc4558bfd0e0211a40a689b32d42164493587532df247f409085b90d0a1a1c2a58551087e1e3443888a31a02478467b49b39e2e39b428986f98062012c8ef9197058605c418390e1039d139628b8e8b149a3dfa08fc46909ee17d4a4c88ad0b1622ac453882117fa04f4b5081752c02047a03ac52b01e22b6c2728a330df2011c07884b32a26151c03a9381026a48ca03ac0f10e4a2bf425995130a8e13c42fa803100d201d40a68fed146e20048d7880d0b7a1e345928287165a01cc4d98fd0964b33849ae85fb062128de36684f1236e192c31e84b3276e42040b882c31f8a0a1c8478b2d1f36013c6628fd1068e5a5c3358335225a28da03ac72515fa12cc27885f5006201a40a68ff11fda16645928171276e201441981cf01f201d403e8ce12ce92c9603489750a221a5c8c2935c95fb164c7854977829a4a22392c5f5217a1c9459246f989ee12cca898547164e01a425984f1236e2bf4a8985470c4a17d4018814d16861be440091af101a20f42db814b0b123f4466288b88df3192c03493b7210205c416186f912ee4e7c697497782e213c40348fed0a2225dc29c9384968731bc7f84afd8bea544c2a38b2518de13dc57e8b27829a33a2592cb8126fe5be257ec07d1e5e312cb3a8f2a8df31be4a874a3389ca2b6c02380f10a5601f40348c970966544c2a38a331f2a0a1c8479233009e04d49c08fb72cea5f42519c4b32a26151c64b807d09ee31bc7dc814d19d259d47db468b964e1a2a272c0f115b62bf4023852b09ee13945928b271ffe561478c8a3316570aa40b08ee09467011c2fa8fd1066a5fb407c957719fe28cc2fd9032964f011c2fa849b1396518cb9882672c2622b44558177110e41dc44884792102539cb8995c8964b1a2c7ed48f183aa03e4bf6468b89ee560445590772ae2420444880472c1601e42fa84690936272c133914329ce18ac192875d047a23a4baa88bf0b1e23c434593fe89cb03c47ed8c6f0936272ca3188ad09ca4f52591cc51206d2bf66288fa495b714ac56d80f10bea3a9c4ccc4b32a2613c48db80310096476c036866f13312b6e295851715b526f602589bc95b73f6c5268ea695b34d44c034ad789ee126cba6414b851e052a54cc44d2a59266e006908491870aa485f452b81e221242fa852b1186362c6d28d9d15322ab44cd9545115a0e745208d9a93372ab407880691b36054c4cd4acd8f2a00e42789513090e) (ReplayFast.packedGroup 6 0x13dc6318849093637d46468e4c90930ddc455907709ee55c4bd58891050217d4a7384bb00e62944501857914b24064527437790920ddc2758dd886ef0ddc6ec48498e0e2122483c4990cf121266f38acf1c9d1c1e140964c8bd703c42fa80750206048427b85eb165e518c9fc8d470932193c1698d4f293245ac6a145eb80ea040c0908d41115e1fb44cf80f086ef1a6428b80631c55089e32784b30cfd0726161916c824313dc0788227024257d407881c9008e31449e38d9c844f03c438381c906ee089a124d455162a0e8c1244377a8220ddc2f546f98dd61f3a2f5cc511f790dde1409411008e5b342fa803709ee01a43808bfd2932582c4559077112242049db82c302e20ddc24d8ef519563f647e4859902c204bc09683a1004200a48a284e486ef011cb058281282218fc03494e70ab6314477a8cab1fb23f242888599055e05842f5812f025a1e1c124c0c12d9e4bc2113d5f5044e17d427b8b2f28c652646d44227808e22bc3f68ce518a236720e4c4f701e201a40e486f9024323e426984cd24ee04d413c82a50bea00dc1bb831f295210cc11391d520fe03e424c812103a9089e011804d0492089a37cd5f5023e07ec36682ef0bea3a7c6ab884928c50726afa80f10e0e1be424c849b151217d427b828123b63aac38081c929311be60788707120e1be43808fbd0a2e4fd474d46f989ee4fe462881c99f7a22b48d785f50d3213dc2348bfd039204f42c887530b721a9474f88b5106a22cc8b085150df1072674f80570a2e145457081c915a5241e078870714ce1c0427b93f90bea1b340fd890694cf03c46288a66920f22bc3f688ab112222b44438d99120e3ef2569cfc900c63a724a6c4bb2c4d1c1eafa870701e11f7e2cc87de8e0f54f46288fda86ef0a04152831883ef165c34b84e6823f0a94383410380ea03c408f810303ee0ddc6ec85f51c6a31bcaa288ad115646bc83b90810586253471382790076193c25984890a8e47cc7148aa58546470a4a6c6fb174a3502478cad9146a47ca0fbc0f12bea07dc2fa894d2a8a22ac45a9077106a42041618c51154a0a045b582a524ee0c5409a843311e12a9637d8a67974a36724a6cc511fb907de6288e9e83930584b7d4103823e01d40e48ad300ea047c0e48e3300ea047c0e480f10c92253408182811c6a299c15381f694cf31bc7134103808e17d40fd846914ce31bc17f927f1a86040c71b4a67808e39446a8849b2c26040a4a6cc511bbd07dead781f503ee19acbd441c9abea299c07884f7218e2c8c0e48c511d82011c6378fff054a561478c8b2b12a907266288dbe823f01d427b80f10392047c2fa8aa515be26c45779545115a46bc718864f1a8212cc4a64aef8bea398c6a8864f0b1612cc275954b1c82151c0a68aee954b01d40e4811f154a2b4e3f78e32925339944948d50954b03c403a81c9023e0dde6288e2a86730ac4a8c411f81e20ce4afa86990a2e26c408f83772e66367208fc517154a2bf434c84f70a2e018c8008ad3023e0abc78d816130792a9681a93f51ba10ce6afa8a670a2e431c19c97331b7d2a860319036909322b44558849115d072607885f5039201d455084f708d22b7c71a94652a8a22cc486981901e2145c0d686fb0c9e00ec2898aa5096646dc02582812a9601c4268856f1bde06a45e085eb05865c32552c51315492b7e34c851715be0ddc7154adf8bea07ec28b8e5128c6018c56788ad115622bc1778d511093221c44887ed120d072603a8aa11092299c01d80f10bea07ec28b864f15be39946a780090966012c1408e3f2a9601c45f2854701f222b445a814d235e203441a81d50b6e16f406d858f03912b7e2fa851309ee145c96082d3255a354424c854700124fe445691af2df22a966178d3a909301d455088491c552a860788aa1154a13c45338adf164b145c0048afd89d6369a56fc4f70d32145c031851308d22b7ca328ae127223672570c0691ade30dcb924adf8a2601a46e08d032e492a965508aa501e12b663ca8b3d15792a96afa88f90a2e1a645528ad915be4c749c88bbc95bf13dc2348dc11b5251945fe8d6f17aa36d256cc8f90a2e1a64552981f17492b4e8008bfd20352a9647c80629543212453385132bea01a48638cfd2e4a36fa533c041093e13dc0788a6727f12a762fd93e494cf22bc3f68ce48207513c45787ed115622444568887093606c4a98847b0a9a040a532c7a70de128ce15d8b3093474404b2c4929a582394248bce0b1d3d23a62758e8a836306c4ab247ad8ed21a0c27b86fb093657a4459890d2bf25074b1b8a648d173e9c9608d968b87126c2e196628bb308f447489170cbd0dde0048062867329345338062839f2a5c61641bda5763ef203ac0f1039e0ce403a868b037a24a2112c2c10682585a0dece15134628cc3d68069037a12bc0238e31044a156c0a685d8837b06f45e88d41050e11cc1bb82db1be528ce02396cd1bdd268e15d8ad31c4e1c0450e492981e20ce403a81cf0d1624a44d18a33008e11a471a82ff1c6128ce0de8d41050e17d471a86fb2a8a22b4455839d20ee29048408e29058605342fd91c308b25e5456f49cb8c4a12a24d1c5f5008e0aec5698a170802582c2fd8e3088031c042004929867201d470a4377806a4dcc257897508fe0dda473c9a30449228e94583768bb34e04b6e938a86ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da43bc434b895e0d2ca8947798ef23dfc27b8c130a3e1c047ed4c138a2e22bc3f683a715bd2f0e6ae8c071d812ef61cd80372576020c0818bc70ef35da474f439b8106040c01b839b0ef21da477a480382b21e5490984c9100521be34291be8ef30e6c01b877925823bd21cdc39b10dd2d2e85f887330050e6e95d8cfb008e1b9c5a5814319f6164402386e709ee11a41cd4b4b80fa02ec7f888ef9fda3314b3a489fa0ee2244840947f058a184c32f88ef113d21be01b886f19f6011c3738b45961e2c8c7ee486f828633ec2c880470dce13dc2348fdb07371c0428f943d115a22ac16282c7235e20843a9889124d647f4343868528fe539c32f88ed11e621bc460839b2a2a51ba3bcd2bb178d1da64399608806f020c01b81028c3f00c427995b502d202420f1c04700f611a4b03888520ee22443ec93b7210251fc0f881ef030a078a01bc61f006d1a362c885ef2bfa22b48d796c10ea5187e34c81bb09ee11a43bc8041257e153c442888f1112517483b88910fe222bc37d87010c3e531ca2795fd0a4a03e42f6868d0d36118cb9c876925d250a479648538e022b623bcc699037613dc23492bf0a9e2214444945d20ee224445786fb0e02513cafe85250bda187c346869b08c65ce43b484eb25d235e23b4ce772e3a39ca34dd3b7210251fca738419047a038c0c6942d10551a3628b80631cd23c345828f088c3f153c03d859124a6050c34e869b1db508ee03d84f708d2581c56b888520ee224443193b7210251fc3428185047a078e82c88530cbd00de0f18037017608ec15290c72aba49dc7e881350c3e4afc2a790df163e2c2c795845d1ce9187e47c84d1099a49dc09a90c7006e55747e88517257e153c86f8885161635dc79593f50bfa54a473a4617910a2244b128041111e1fc402f8239298e13dca2f80e115f244cca17423b83c6145c863806304763c2c95f8e750ed25d8c7978b051e5508ee2c892bf0a9e02d40a190df110a222c7e89075102242a40b182af23fa0364a9d85ba83c7078c020823b257e223c3f8805f04a2131ca0282ad1df918362c8807b0c3d12464008893115a5ee4b45423b83c608ec02b84750a2e4afc44787f1178e018c7768e7527963c2a11dc04109ee11a403d92bf0a9e02d40a196af24a62214445888f28ba4a5c83a8891064a20443f8861723fa124c248939b0ef210543ae86cf0476038408088690d190bae02382ea83c7078c05d84f7257e153c442888928ba41dc457944f2bfa17b4263860d08ba2d14a3b810f1cea4ecc9144b45910a354c8998b051af118366ba94771e55131e231924283c713dc0f184c70c1a4c345a28e69257e153c442945d22662c147864b45a1be490c22d8fba8c1b36c44e28bc2898f078c263977f1e11131e26390df0bde3eec4e2901083c7078cbb48517168a018a0f1c4f71696078c3068e67021e17f405d8bbd2d5e437c6184bbd938a437c9218c1308c2113c8c990ec8c1b18346b241e383c61da495f8b051dfd078e5de810f0ed217f4b5790df257e05c40f18163160a3f4a5a5cb4b2efe3b4c73990df138a3f3a5a5cc051df630143b48b4b021e309c27984c72d5e437c2f68c3182e23f440b181e2984f4c740b190df1f9d2d2e6e78dd117f22d2a602d763257d22f6a0e96071b665d8c45e8dae978f020c08187ff178e36740208c051f7a53b445787ed27de3dfa602cf7f1f7a0e9c3f487ed112222bcb1295fd0cb23f7428a8b6f0f6e3f625e3c083020627144168b45178e13846024bc781062f1c0814c119af657f25e3c9c5105a2f1c602cfbb21be3bc25e3c9c5105a4afc442888f111222443f888af2c4a425cafe8659178e3e7486f8eee978f14545b787b71f092f0e7dd90df1ad92d1641689c516892d2e7e790df1ae92d166b590df1b351ffe3ff8b4b16892efe0ae92fc968b1a6405d8d5d1d56305c74783a704b21fb4ab288af0dfe57f45a28ec2969713dc3068b4b1d36138637f84e096973a6c34c80bb257e223c44487f1115e425ca2795fd1d323a542f68b4a8c1b1a6405d8b7d1ab24afc2a7888928ba22bc37f95fd0c1a359a5c1cb051f251ffe0dd8bbd1efe36747de87ff17063f725decbbd1b324afc3b497631b4e2c146d14bbd808e01e427b8469257e153c4428af928ba0c9464e913321650eee1dd944e974b0a4c1478fd087772be41dd4423985602ec2f681eb03c6108c5d24bbba1da12ec01e894904ce196488d4ba58976252257ac079115a22ac38d888720ee2244270953108f64204a3f854d15e92e0e34786cd16ea57f45914b7580f21c6c7bf4b6380f21c6c7c3460d8c1a358a5a5c68f15162bba5a3cd7b1ac92d163068ebe96873ac46b283a71d2d2cf628889a90cca4eb2597c5ed00f254c423d91990b421a6c4334b23a8e23f6257ec45b2e392bbe28885fd0f6e5c7446c974522cd2b8690c8d6295bf355c0318d9c95b313dcba54a3d947a57f2569c7952e9e484a0fbc51103ed2b3e80e8da494cf40746e04a59aec62bb48094a4f837607b2501c2511281267e2f691988853010424f84f70a3e50f4b29945d085222aca52973086f717b4a034377893e1bfca7688ab20ee42ec2708ec08243144c998410380ea040c2f5812100d20a0432784b330620dea090c5eb01e201d4081812106ee518c7154849893638aa1bbc377115641dc9db81712f56) (q (ReplayFast.packedGroup 6 0x12644858083020621cc9e890be86f7191c6d840978846101c12780970106040c80e803702ba4c6441687ff1d82359495f888f11121fc44579629289e03e41bd47ff806e057441687ff2c0e507444788890fe222bca2795fd0bda501c07c94ff15c2359a3ffc037105a3a7a211c407049e025c01b808309ee040c416815d1d1e108c98c854f11123a5ca2e88af0df657f474c92191d29108e95f8e8e880f093c04b80370106040c416815d0ffe101c0188d0d10de3b0495f8889115e043c211944e90df00dc041810302ba25ac268968f09a61334018882d10de3aac607941d1d522eec2f792191d5d21be01b8083020620b46758e9e880f1ffc01b8083020620b41278097080e2f1c76093931685101e28b869910de3aac95f941d1112101c45792192bfa0f02437c69919d62f0a3ffc0370106040c416824f012e13dc7478e8d0a9e517438087ff1d2d093e01b80831042040a04bc0830206025c127803702ba48cc98c81bb022e13dc7ed92bf0a9e2214bb1945d22661a3241bc837257d1eb6afe860d8c2e4afa127c24f006e025c0dd81170c1a1eb445e941d10dd22f601b815d246622f4af488ad073a29046ce8b2b1f9122f601b815d2466299a3d6c097049e18340dd81ed2f15183601b815d246606ec08b860d117a1eb443748bd806e057491981bb03da06ec03c84f70e361474afe85ed281640d2306c0790c1a1eb445e460d83da3e9a127c03702ba025c919824f0c1a1b340dd8037022e21bc01b815d246623be80e8d9c90df581c41bc8852ec61a32306c6cd037601e427b84690e3624b428e95fd0bda46644438b2f24323f62127c03702ba025c919824f0d9a06ec03c8117117a0574919901d1b1d093e17786cd1efe31f463c90b2812f025c0dd8037022e093c306883710de01e40f69001117b4afc9f4868d110921be36681bb00f221bc38d95fd24323ff466d8cd9216521be03c8f8d257e4fa45c14837806e20860ae92328c1b093c04b81bb1042183212ec25d10dd2086a1f870114ba196445787ed104103160628b0a90434e9ca53460d808e1b9ca1f885316e9093e01b824f0c1a290c6cc460d812e18344108837283a3ef241bc0371b6640044b592bf099a134452c460d812e1834410c079006e3e346c692bf27d225ac7c984cd09a22bb2306c60d1f79200e90c8ffc8c1b00dc45e92bf12d6221426684d325f1093e01b80470dce18341278a431b4d18361278097006e05748a58a43007213c427b87010a3e22ac83b93b702e2292c34c82b9171e4d742ce88b8849f093c04b43bb852e13dc380851f115a0e7402386e71005093e27b87010a3e22ac448947f0cb241dc9db8171115a221c023943d058600dc12792bf1efd093e525869902ba33ac6ce8cab006225ac04784d1238e0ae4aad812f004200a41d09101049e5daa04bc0970776183441092bb1f8920860dd8037022e4aec02380790dce3ee41d3871b0fd257f4346d07711221a6a306c3bb09ee18343468fff0a9e4afca2e97630c2d18361dd8097013218341bb8fb9069640da306c68d0777025c01b83bb1486366402392bb0dce374a1ddc03710420eec4b58d0d099a13443064821812e011c01b88210dce374c81b896b257e1334268976315da412a410c099006e1ffe68687fe812f208404b92bb0d9a02ec0dd8b632bfa01f44774821812e1b344108836927f15ecafe4837812e1b340dd84f7106e3ffc57a92bf0a3e57f430b48378d1a025a410c68d1fb63e1c1a5c04700f211a41a5468d80ae2f1a04bc037012e290c95d8da48c1b3ffc95f976315da404204bc03702ba025c268955b09e6134c2668da5006202eca5492ef0f7260021ddcbc71b61025e01b896b1b4a2fe404b8019006e25ac3468da50d1e05741dd94350d8e4c9c31284d9127e11ea04bc03712d6057430680968d1b2f1c6df460d9b4a1de41ddc0990ffe0ae20f1c1e315ad0e6e5308eb0840b301c102434b860a0eea175c0b51b36368c0a082ea840b010405a807b09ee11a441b40378106040c01b839b00725574b1a820506963b8c6098ef2869740741a5860c8ce743a46ad434b89ee11a42218591246604d485f828d2c6a00e4aae8083153e01f41a58f7d1f1231fc3ca9675095e34c43468f84869700e4aae96350ce611a42218083153e01f441095fd06960cd465197f51fa50d2eb1a80392aba0d2a410c041016a11a4221807b09ee22b445588af10421d4c0098891064a1fb493591fd0d0a07bca2f962500be017407184150ebe4aba339cd8b1826366a306c0392aba58d47e88c131f0d00de0418103006e3bd41cd8205006e11a430682ef0a4a3f6c6558e9f08864ba47ee460d88d233ec7ed8fd908865edc7ee4205873600dc10292b71de908161cd92b7073613cc47c839b006e020c081938d002a4c6409a89c5055a51dc2798d9d09ee11a47bf8fc92d5a0cd430697e3145e3f64a078e9f168a0814339940487370e6c01b80830206309cafa8fbc984f309cafa8ef4984f431ca118c26843b42fc25891e5043a242a613d5f5184d30de0b18cc898635064a914c2783f602d403d84f708d236747ed8041106f50fc3808443115a559452e875300260954309883711ea197a5dec5f501e10e6e01b808302060e6c5de87691f79304e19a834a977b0e6c01b81bc8ef3058cae8439b8736020c0818037177a) (ReplayFast.packedGroup 6 0x1c0401b8e150526093a102c497040a1742127c5ef0d3200dc3048a32840b196453240e389a216548dc91b6818b00dc06280bb01c608141278da91b620dec277868f0d861e34257825f090e2aec00b86d0849f081407180c50176093c24c830f0a323694347804709ee19cc98987f30ff241dc854909105861ffc401891f1b79200e34784ef0c8e291c241878d0a8e055c2de47ff8b163674387c4ef0c8e291c66084828ce72e1c6c784ef0c8e15ee4d395e0861f03140718205049e15ec27b95812a9e148407885ed093202ec01b86730d1e261c3688dbd1b1e550c18746d18d1e13bc3238a470906121c3a6801b024626a45d48799251519ce6ca8dcf05222bf416097d6849f15ec02386cd006e13dcafe93f90ce64c4c14887f30fee0fe434687ed1b9e093c08b81450d1e291c3d084af02da2782339cd950fca364a2bdc8ad0fea4c4c6c5420581c6031401b8d4f006e08146a34241a5165782071c04700f21b3427b8469093e09042bd8135010a4b7c93d8935265a1fcc3fb875d047241dc44883250fda4244a2f805d08320be40718ac08af70904366857a8bd70be4964457b893e011c27b981101e215ec2f595fd0a3a17b48cc87f528b60214346815b0fd23eec02e845b2a3917aec08849f008e01e427b8469115a22ac457871b0fea41dc19287ed190a421a2bdd81101e2127c02384f70af617ac30a851d0bda46643fa945b010e1a3417e97ac8c2b22b445787f50fda021c17e805e8bd757f42f788ab228241dc17a90908af7127c27b9565125a5aa445582f12945090624f80c50d9a00dc03a81bb048238fc70b8bd317ae15ecafe87e51c79090606280370d9a01d40dd84470482386a223c49f008e01e427b84692796096438d87eb0fd2534cafe907711221a34848952728be06043a982c50c26227c32f870f2ea623ca120c0371c460816347813f827e2722062c04709ee081409a80c50482111c6c6940d0fe61fd49969077115a05c4848878b058636bc2d4c54109c6247a223c205018a090409a869909ee0a64380808b0fea22b4a4c85f501e200dc1bbca1d05820fc41fe9146848300dc03a8d430e02090401b815f1a7633ec57e8d4c8483350c69f82930d320b0450e40c5826a011c27b849f018a021496f927b06824cb43f987f504a2196444885c7115a539c28e87b70b8a4e947fe40c5893e01e4366803700ea06ec0628e170e3657f471e92192e3a47841fa816c818b01d40dd86cd180e090408b80c4840b08146ce84f7093e0ddc68b80870b5245043fa899f01e10dde01b8e1b180e38da102c699006e08141bb80f10206111c6c68151053e0aec4eb444789ee101e14c83bb8e0258421bbc699006e011c27b825d06ee363412f829f265a275c0b882c10c1253221bbc70105d7055c4f5425d806e3502102c4f7093e08140dd941f0205081612e8204848300dc380943f180e29744558ded0cb241dca7093b71c4205c49174205893e00dc120820515ce12bc4f0425d822e0906078849f09ee0bac120834106ee0a7c12e940c86ef3214640925128c10906078849f00f21b3401b80c5180e1c6cafe8afd1c79031624f80371c2e1c04a1f824114e622ac06480c50d190d0614c895c85d7127c27b834106ee301c1758fba86ef00dc70c83bb1c2d0d0634c8f8b010e09768a087f5133d093e6de93ef1f45090627b80470e02147c455907701422244a7380e328fe22bc3f688ad287a0b141638469180e06f63ae807926460c9400981010c2a44e204bc15d24ed00de0418103012e508c12081bd012e020c2f5927702ba2a2401b4241810617ac12081bd012e093c24f849b218e36fa127c24f048206f404b8517006e20b40ae931b1d820e6c6b28377168e3b54afe92191da5093e0de8a89012e00dc0ae931b037609040de8fc5022e011c37388371fb5090604185eb048206f45444241837a00dc41682411d3613dc380851f115a221c95f8e9e848320b408b81bb09ee01e40238241049e2dac9f492bf0a9e2214a2e86fb0d19093e27b80470482045c0dd86cd049e0974afe868d2432221495f8ffc84bb22b444392bf1f79093e023807909ee11a438082c7058a147c45688ab115e221c83b88910fda4afc050947f29ce36746548ca501c61a34a53825d1631090628b9091287a200483b8701110e22ac95f95fd1006607a0dec097233e126412740978106025c081849b093e12640de824111dd0bae0ac86d084834adc4859513159e21cc3a892b7104240741a382411b1619cc89787a508c61dec87842419b16366c3ca8335147635ac3d282eb08c61ecc87841bd837a101c04180970206126c24c8a890062447474f41bd880e020c04b8103093609045448341037a3ffa1a0c0bb093612647ed803109e6024c14693b104a225041a08cfb021e3f645878cab1fba17f428889491a7a0d0e3e086f48683343477a4241880e020c04b81030936127c24c87ff00620d045c88ccd21da4ec44a4810f0482013493691c9245606844a343418106025c08187ff080e126c24c834102c6043c87693b1220609040268289194e32ac1b99623088e3bd40f58cfb0bfa3f621a0c0970936020c08184070ffe0d0434c93b12ab23dfc15c97831f910d061a083428fff101c5448096861f011c27b880111260284848817105860c3a211c58b0bde55ccaa74407812e))) (q (ReplayFast.packedGroup 6 0x4c4c3fc90a9006a4b046979373019a248c9b7961522021ac42a396f9291a3cac2c488b9132211fc4a746b180fe00d4257954b132a160a339d2c11da65c748f085fb0d62033230ac22506be4c4c1c480f10ff242a43f980772d46579c34084af006a151c24284cd29521354aa580bb2dda1854025892326de58540fc858301ea440230ad2c11d4d0e2696080bb095e043c9628c2b07120bcc7694389895e0e221afc035258202ec2578e97192e4b14025937301e251843f987f9124641d485496ed26de585488093691f6e5a8c9cc85471dda552c0fc899085d703141028225095e00dc175835f15f64c4c14887f92152184c07885f510061bac6e74613817612bc30984ef0c8e1b4400b84868c2735945d697671b9d0d7e1af80f13022184a1afc0bb095e0d7c24f80410c2a191c4e4867f051a09444a246159d2e325cbb38fb685d7031410282250bde162c17580f13022054430982912a2e151caf08da48c2702ec257835e85d702ec25780770bde162c1758afb26260a443f987f92bce42a4340870f1aca2eb4304892307271aec83485470f1a49b43eb8393021250640ec936730390bae2f780bb095e0bac1af849f00821854afe435f8ce63652175c4f72aa10896175835f0bae184c07880350d3200dc2fa81510e220a7c1128fc30a5714ac2fd816705762aa2112c6991d5e1c94112471181e205442fa803500ee13dc2348e8d1f2614ac77294612aa216443f988630d3a4a12309cc9b095e4b1460782f31d5d0d7e257835f01e2184c34c8037302236346d7829f0dd75c748f085fb0eda5f5a309c5f300ee13dcc0881511b1a503455d86eb2cf10d7e2eb84af06be50343f987f711221fb46cc84f7093e01042a9d45f00ba156cbf4435f8d3200dc6c68e8d1f262a4c2a9835e8baf01dc3854567ac2203c2175c4f716be0bac5de4377833e5c748c393550b521184227856716f50bae38082990d3200dc1bb82ea868313dc24f8340840b01d4062803709ee08146ef8e1b17be38dc5f182d51a8e127c1d387e90fda224445795272bfa19648c38e4c85ab4c2c14493b0840b093c2578075006e081405d863505aa175c388868f2bc213bc3238a470aae155424380170036048c4d48de517ee184a388c03709ee353c6f38e61093e0e9c0cf87e911225d84a9345d79c462f346eb8e210d1e57842778647148e01fc28a8557277626a400d812285ab12bc2eb82d48c6b4b049628de68baf02ec25780370bae1a3caf084ef0c8e155c2aa84870036048c2c585ef0e1e23243f683a716f22db43994613a54a26022ebc0371a9e127c26783a685ab00dc711868f2582162c2f78d3f0e1e127c584420580ea00dc0698c0704ba4b146ec40d3806e3852062c20501a6031438886131f1a3ff42888ccd1936011c01b84f7097618d47ff868f28c21fcc83b889121224edc16181710dea1bcc3e086590cd24dbc24b855b0b0a17f42eb80f1265e440c0398f03162a04cc337937d20c61b120dbc4bb0a2211242fd971d0f6e0bcc0db82d48c6b011c27b940d0fe641dc84893b7058605c42d44613a582184c31a90108fb71bd437987bd0cca228a31acc9b006a4b04670937309ee17ec3db81cd0c69184e3ed940d0fe641dc9db817109ee011c84882c30fea22b444884b32582184c0789581053e00dc15d94d50bf63f0a309c4b30c12043c5b386128fb73e4c64d8035190e4dcc25984f70bf61edc17981cd1e0203c2388c20501a603147de87110fb34b047e2471180f21c2e2f7858b09ee055ca309551250a1bae8fa87f2861f1a3c48f4205818a034c102830f0dd64c4c3f99077276e05c427b804721220b0c2d48fd88dd703140698205061e1bac05d8fa31f4a322c38580f1265e3b9c040859905ab1a3c28885fb123e1cf416a470b991612ec05d82f28dd713dc14c87012c2203c40238f7f26261fcc83b8891276e05c408784bb2456156c24b8659245e3f62187c30f25821bac161908110021fd47b546eb808e13dc37580f102a202ec01a92c1265a05c47f6939f26e6247a375c0bb008e13dc08784b325821824915926d16ce15541798fb70ad24c4c07987f31122184a34bd24d123d0dee2a291b8861f13dc14c87012c2203c4023830f0586420442a880704a24584184843306f50c3e25984f705321c04b0880f1021e2d7c2f68b67008e0c3c98987f320ee22449db81710c2748ac936855b0a72125c32c86f10cea48bc3d8820323710c3e08784b3008e48ac936855b0a72021c3f98891092e196437886750f6246e43db8c94840b034c06280470d9a0c3c06584990c26081431ac7f328c108162c585ef021e011c27b90771122229c84882c30409184e0788151135d0e264b1926c861f17bc27b8b5e840b48ac2ad820481a7034c12742f3821e5e4a127c0371c4d034e062824f006e38ac067d2c11c65032e2f7858b008e01e427b84690a3a28f445688ab115e46bc41e9077112242449db947f058a0b1c0c4889f0eba184c38587110ee2197c2da85b911da23d447588d110d2249c31a80cf01a6032c3ec87db04ae084417987670711093e03a824f018907360239077112242440e693b6849f093c3808047006e13dc18784d30d2e38ac5e78bd1006a4d72187ce1505260c3c161909110aa201c1289161061210cc1bd971d1c990dee9d286eb21e10c3e48f8e30849f) (q (ReplayFast.packedGroup 6 0x159c2da85dd8936043c3048b95250252c22dac49b288202ec01b85dd0bbe22b444385b48bbf126c01b944f0bda043c25d8b6705aa57f40db8de48bbb37a49868e630bde12ec3048a508acf01d4062849b006e145c73284470ace16d65d584788acf126c01b9763160a3982272c03707121bfcaf78d41018a0e2403a86ff09ee126c5d5945c891f00dc6ec444780c6379a1ccc22501e10e2645280c4819f126c56c40c5819e03141274311a90259f2062c389019e031422383110b6a36ca188cf9725824054a0687f5115a1fe485488330fe60a7c6718c9b006e0e6407881510bea1e2c80985fb0ace0c442a3848f2df23c32188c5fb0966552c2bf864b0c7a158c8bb83110e65123e2fd952f096600d42a385550b7a1e343eb87cd086611543d981d1232646e494581710cea199c27243999f2e4b0480a940d0fe641dc9628eb3276e05c408787f921521fdc4078891096601dc27b81570e16404c2fe922b24da156c2a394e707325544a4685bd0b221e5478686e51fed0e6628c8398888f0e240678447091e36342dac4af0bb9123e0678447071203144b68c9b091e03c42da84ef2bc2191c2a3981102a217d48ad8b930ff24a3485498168b6b60446d8448f895e25b464d84f70bbe13bcaf086470aaa19b42da867f0cea090c32c876328321874915828d0ab6021c351848e8cdb57842a3864709de12bc64d803709ee127c5c9825f251a02143fd87f9121a42a433f86750d86090c32c878d051616f42dd84610a3213248eb90f08bbf12bc6d885dd8082127c27b94610fe61fdc44887ed2a4e46f402f4447819e111c7bd45b180ee4db44b2456782de0b0455444478712033c960896d1f890eee43188912fa90e267de80cf8712033c22385b107764c4c3fa88ad17ca0a4427b919509321fcc83b90bb0dfe2bec4b685670bde02ec2ef85ed021e177493694b126d214e42ac810f16ce1e7432291470f9a109401545dd821e06ec2f685dc8bbf3b0498690328bbb49b4a588a7913a214e42b483870ab2037439a8b7e8713033c22383bb071116d61b397292fa116c61dd80c51fb916be3cc87ce8777033c22380c507764c4c14884f7232a126437f87f320ee42ec2d7896d2c2203c49608035223a3a9a2d7c96d052213dc37f8afb0ace0a448ca849926261fd44568be50dfe02ec2f693130ff645841488da509de191caf084870cfe19d42ab8555002e0944b94876304864c0c1859419086648ac95490f10bbe177497a43bb819e111c06285af07764b047f843bb8b6203c414884f7077516c69608ff109ee2d7c2f6870126261fe43fb880f0fe60e662598035223a42a475484b3021e4b0483a9077006e4edc0b885b102ae0aec936845b0dca151c77f8591016a0e648fe45b1821e12cc0ab8fd324da1e5492b91708b5f2bec6d34447888e3dfa295c78d16c9111e06780c51f120e4c37f84f7088e14a6b2d80f0888f111c05d86ff095e4b142948b871b2a578427786470a8e155424394610d7600543fd8d9322c25cbc30e82c324c219fa294c6ff0cd9111e37f866d0a524b042238e968a533554223d56121750e4e14c874684af0a6427b90bb10024f843fa839d2932022c2d8971684431e5459f917080031a0c37f803717ba13dc6ef90bb00020b2c4a088070c4a094448688d70dc5033e0678205806e38aa067c0cf01a601d40628205006e088437f95ef02fd088601b84f71252399424f83a70c8e12bc3f48891241e549a102cc0700ea00dc0bfd2c51a81033e06980c502fe034c03a81bb018a00dc0678037040a37a42948d38840b12bc05d8037008e0814373849f1a9e2de4af084ef0c8e155430e828d140619fa102c037088e24a20bfc0371bb213dc149870108d201e402381790d0642744009077073a22ac359822117c905e601b8e34819b05c40d483cd1e0503160668fbd018a0814066839309ee14ac0bc851502fe03c412b868f295201a40db8fd884af1aac2fa8fa520664c4c8f094c30ff21e34bd78f1882ff4c3467a8cf905a905e627b80370b5e03c40a8858b0be601a428a84bb00ee1b34b7686b10d1e248ca54936f1efe4c4c14892850ff61fcca8b878d22c2210444888a72bce151c3b885b50b061f3c5b786f50ab610cc32c82c3116e174424b830302f205fc3ad87a90092094412b894b2c9620e4312963a8d6313dc01b85af01e23f6c355cd17077516be28a96ef0b5e0214339c7f30ff2229c85486158bde0d7a295c4bb182e3054747931305221fec3f987f90fea45844538833215222b4b76852b0e023b0434781b71d7e17bc2c5835f01e20544b518abb0a8e1e342da87cf0866075430a80f927a61bc403984cd25b1185621982c308425f6418145b589765bb43d387b90ba24dbc85a435f8b1612ec087860906bd14ae60a8c1709765844aa780f105e63afa1c9cfbd1efe0e2657d8d9c844b145434794a904490d7e915926d0ab6151c2e885b50f4e2d5a175c6090b1617bc1c942258892246a066c205018a089406687d9017612bc175835f0d1e57842778647148e155c24380170036048c4d48eaf19ba14543be928a86bf00dc6d8849f00822a4c35542eb895e17bc2c582eb0d1e2724387828d26be233a175c4f71b62127c36440cd818a0814175822506be0e2401b861501e205442fa8291006a4b0405d86730a56012c25796ed02a2) (ReplayFast.packedGroup 6 0x1a4b2d86fb05fe35546cb837185ba1a8a17fc4af09d600d46048e9926e6177a0eac1d51f0a011cb09849904a7054408241d591d2362a082c04711cd028e06780a3020906fe6c992c11f6d028e06280f12ef213dc06282ef093e5184023807708d21fcc3fa8891064a549c3ae80a2820b0314177852501e2033c0828e8b08ba3e12082c0f12ef2127c27b86c8819f031417782ff019e13dc2578105093e06fc0788253053e0a6c1b8851f2bfa14741e3870508c61694487891504b624ac440876b06922d62082c2ff095e0314177812b019e0414146829f0536159c07881510bea456c3f987f920ee20cc84082c303aa0e9c6d241d585de04ac9608287006a3f449a883170866111422881d501f252822b3c2ef0256407456783a7971e1c52082c2ff018a0bbc09580cf010e1fcc3fc907721524edc0b8810502a217d41d392c12bc2151cb1985b50b7a16243c68a4709b6461494643a7810e1fcc83b97ab21020b0c06282ef025618642b383a71b49186627b80870fe641dcab897ab21020b0c02384af05de04ac14393510cda18747f684f72c220a1c2fa815100ee11a404387f3064a22443fe964b274a189432c8655092e1a743c787930ebe1862336c28709ee021c3f990772f564edc0b8889105de04ac02385d71fde25b47f645d7a74a488425793512c9617ec31e85e50afe1ecc9454105819e021c3f99077276e05c484087f921520bfc25780c505de04ac078901d0bae191caf085470c9a16d42fe976f0f464a34523878d1b4e021c3fb880f0ff621dc42082cd171a366c0ad867f066a0e24128810507ad1936257864709de121c00b868f0da217762f7858b0e1d175e06280f1203a3694078901d010e1fcc83b908105860bbc09583a70bae159e3518da2874f25b46d342ff819e031417784f705fe127c0df80f104a60a6c1d383710a3e1474afe83c70ace2c3c59145a5a5be424c0a2868d0fd1159e5a7901a878f127c03b84f708d231643fa80850b4a219c36986cf210244a4a934371893e011c03b84f708d222ac38d8891064a0dc42ed43a7818a0bbc24f8253006e4d3217fc0c505de1494067804709ee0e9c1e3828d05fe47746ce8cab260203c40a8915b265e4cb43f98ef502fa41dc52a8fd885ff011c2348fdd23ba367498080f105fe3f642a9c5fb2f690f1e04387f320ee420416183c711de03c4bd582ef0a4a10621e3c0870fe641dc84087f5115a011c27b88ef01e20544b0897ab27f212646ce8287010e1fdc40787f311221fec42084f71fba3f6436b84972c9617ec2ad86252f6a15fc7e48547078d0e9e7ed82ef0a4a011c27b8699053e50344b687fb0fe61fd48a89077112222b484082c311de03c49fc97ab09320e9c20cccab16e23f621d3c4f71b820e9c2fd8418819f031406784f70ace127c2a9864d302203c4177812b01a60bbc095981101e211742ee866d2086021c7e8828d08ae0c6c16c85c08cdb010424f84f70fe61fdc44887ed2a4e4ea402f4553895e19b42a9940d1d4d154ec0880f10082127c27b87f30fee22443f685528cdb127c27b864da8c201043f987f711221fb4a93805f0cb219322eec041093e1cb22b3c0cf095e0314177812b0a2e159c0dd85dd09d6002433695e10a8e054404287f9215217d42de88030f1a2ec49468a468cdb031433685668d472dc42fd8a8a8cdb05448ad87f5115a1fcc0dd8b2505ba13ac177812b0cda2e3c5b8466d89d6199e6d2878b1b4509ce2898273050a135a2eec0c5019e159c177812b0bba4b0432395e109de2df42a3928d0d8605448ad85f50f1a38922eec0c5019e17742b3461d8a2200d49b984af0fb5177e14385de8bbb17746ab815122b61fd445687f3095e0bbc0958287006a4d447538ea90f164dcc75285df9c22589a2eec96d1d4d159e177812b01e240742b395e10a8e5b8c22e85b48b83118c95545b58d76368a2b3d6e305de04ac22e901d0ace16d45c792e88b6b374c03b870b1ba1159e4b68da4819f03140679811122d033e06280f1019e159c5a791dc8acf03c447784f7093e021c3f988912a4e19642b3979d1d3d159e07888ef093e13dc04387f31122517cb54914105de149403b8fdd077617047ec845d1d3d033e01b934d203a033c24f82ef0a4a021c3fa88ad0ace3b0422e95fd2065159e1778525150e3f7474f8cab25d1033e17785251aba36fc5cc896d019d1066143964b12ae186c32c87512aae125a1d3d0331b7a40d414397a12e150e2619a815501b5094e023807709ee11a404396a92e8625143f9913304b6094c83b8891064a42049db947f0832037c3ae885086970bbc2928287006a4d4458140d385ba1c3497440cfa5d23702062c037018a034c1c480751c2e0e9c6ed80370696033c2ee8d430d32126c6bd87ac874f03140698389006e385c03a8037093613dc1d38d43069618245a78d7b1f7657f471e851309c90eee23483ba89cb4afc86f88851be22244ba49472874f4c34bbf8e3c8697126c01b85171c7e018c56b90a71bb61004bb18b051c79034e1a5838901a50d2e062838909ca159c2da849b00ea00dc1d3834b1aa21f946028d4c8697126c1a543a7874e126c95f849b288202ec01b888f11121fc445790972bfa34e41128d4c874f126c01b8d5127260e9a2dac49b288200dc28b8d4f0696111a2b3c4e5018a126ca20838900ea)))) (q (q (ReplayFast.packedGroup 6 0x126c10784010d0608d41748ddf1c6e0a0403c90bb021e000418888011402390c72687532c4237d211ac1ff093e126412e80750c9e0a04c188a6d0076122424384d1099a00dc087855524ea2c440269207245615a4acb967f2325083e01b807501762fec71f8de71c9e353c37f90bb0c9e0a048db9077099a1344455954f1cc2565c6f941ff806e078c0ff820f149e376a107d5e9115641dc01b90bb1bb107fe01b8de7008e38fc3738de683c701d401b81e30932127c4848d4083c700dc28b80631c5601d40f180750c9e00ec0bc95e9115622443418037080213dc2348d4128be156c10784431be2064c257848703fe13340d88e3c841f05e4af488ab112213dc01b80751a82517c2ad864f0076083c289819f0361083e01b807502f2350402095e9115e1fb410792f321f1083e01b8179080211a403a8d4114ba1964327803b095e2bc424384d109a65cecaf488ad073a1a0c20084432e2207fc5fb8dfb1f9e4a2c0c9815f074604ba0ffc5ef136e0c420f1c4b3121106c625785fd2926121a0bcc0371c65004e0bc807503621a640fd846903c6083c24f804103fe0bbc159807904760814b14860500be0e0c8998885115654c423d94e30e8a124411a8012856707fc03a827b0362083c24f81e30c9200dc27b8ddf0cee1964bba952683ff06c41078041093e00dc0f181ff006e377c2708dda841f078c03a820f05da0972107c037109200dc247804703ff1b9c71341e38fde01d20eac01929d506c601b8e3501e207540ff80752ada127c34c81fb006e13dc0f181b10dfe38f428985fd169e13947dd41ff83aa078c24f8c1083c701d43f7820483ab03c412e8c6500e906fe3f28e30833b13bc8db411b89ee200444988ad2eb903262778974818b064ca3640a385664eda03ac03700ea028c70a4075837e028c03a80c5033a075408d80c903c61a642df849f1af61834b454141816a050406c40c9823616fc10780410b86127c11d805f03fe189424f80410476017c128962900f21a6427b84691af619dcb4586590c2e549ca98889300270324009420f823616fc24f82ef0a4a00dc27b845d17662edc5a793371bba1e3402092bf0a9e0cd40ac888d110a222c447978d112242a43f8810101f6549ca2f85bb00be196432d85350abe163c12888bb118219dc47089310c4a1dac3a4411b83760bbc01b820f03c6046cbdb8e6483c70bbc292803703c5083e01b849f041d005e32384ef095e121c00d80172bc2155c34781231352291a12dc10903362b520eac1d5033a028c03a825b0189099e288963084b700dcbdb8e3483ab07540ce81bf018a028c03a82050082127c11d84af0bfa017407c8b6708c643c43d983c68477127c3f487ed22662d6a0eac19d018a028c03a803703aa0bbc29281e388ba5edc6f441d5833a06fc24f80c5014601d401b81d505de149422e8bb91bbe12bcaf087a30aae37741a3969a83ab00dc177852508ba377c6f386fb12d1067605181bf033a099c12d81d48237096c24f90a7110a41dc44893b70d3608ec08d81e284b701e4020849f09ee11a4bb1847b074e41dc448832505fe42049db952728be513c0c581890eba08f42e588ad115e219c3f686db00be23dc12d92a0874f127c57b4267833a01e40df8041093e028c03a81bb018a00dc27b82671c9a2fdc1d38e630e3614742f684af08c64cdc878878d0f620f1c3f587e9235e2244346945f028616442ad85bb0a8e15fa1e3c4af05de149402e856700bd0e9e01b8bf517e2010424f84f70bb6147caf491331cc21fa432383a684cf06fc06280a300ea06ec13383c7095e127c1f495fc8acf03e4128926d26b64a3a1f4c0790082127c0dd82ef09ee11a445588af20ee224419282ff0fda42049db95272a06017c231860907d22d521e3c49f006e2f845ee893e874f281402f4267893e099c8998af685ff41dc4488651276d099e03c849f09ee11a452e892d115641dc4489081276e517c36d85c50b964ffa0cec1bf093e028c03a80c5006e067413382ff2efe0e9a17fc567093e507401b84f71cc257f42f788ad11564b1c443889101f25502133c041093e00dc6f295fd0bde22b44578267110e1fb432c847b00be18948f6419d837e028c03a80c5006e0bfc24783c705de14945fb92e903390f1e24f8037078e159e3668037033b118c304933721e217045a7842b21ce5ac40ce802103ce474cb6c816c85ff028c01b8e33037e127c06280a300ea00dc17f848f0ace0e9e1778525074d159e01b83c788c60bbc29286092e724ba472884af0bde29421d3cbf725d2398a17fc1bf0082127c05180750376031417784f708d21becaf48a5d2aca22cc45588af04a2243444887ed28be01740708463130a0c74524832505864334208919084a70bbc292845c83ab00dc71841bf818a028c03a8037203a3502051c8a50145033eb5885c08147028cc0880c5019e028c7bf81bb00d200dc0ea84af05fe0e9c5c38d95265e191caf084ef0f46094c6b4928d090e05bc0df8599148e006499343a7895e0a1c12983a7037d0bfe06780c501463dfc0ea81bb00d2145c17f8d551b2a57048ad868b0ff242a432642ff89d64b0474b41d583aa0bfc02384f7265e0f1c6b4859902a2596c99686fb02e215046cb43c7850e0e9e0a88047037601a427b915b265a1fcc0b888910bad0bfe0ea84f70376) (q (ReplayFast.packedGroup 6 0x1c4c2c683bb0cbd040e08180371b3903360f38a9b03d5032e00081570206000427b85170196127c04289350fe61fd444888ad2a4e196406686990656607c3c583c11d56507c8c380f0819b0004065849f09ee02143fa88ad0a3a17b402087f70fda017c12887f31122549c32c8935020601dca0f95fd01e2053c0668ec12066461c81b414f893e13dc448945f0ab61bfc1dd8eab1ffa16248af40cd94de01d2065c103019a00dc00085171aba36a46da829501161fec3fc87f522c220cc4568adf006e13dc0008da9052a2e645cb80750392126433c825104fe09bc0a785190dfe370434780cb124603c411282eb1b79053e14a8b99172e053caa78307061603c46de82c3086643c428987bb09ad07265cb95fd29da4fe46de83991b81033600081570206033434c800109ee145c0e4849f283e0d0449a80f1303e1b2457e83c0839300dc000807709ee36a438082990e16596c3a38dbd01e22bf46e040cd8566040c00081c901e2033424f8085126a1fd445695fd169e145c1cd90331d821bfc57e8aa0819b00dc0668074839300dc0008075302203360de8dbe806f01d4066803704f250ca01bc0cd05da01d406682790976592403a80cd0002072445282570376052411380471c0e13dc996817b22b61fcc83b9081006e05bc131828d05860bbc25590a308323f72131c27900ae5f2417781fb152a098c422884d109e24cc16886cb15610b4654a823705de428c168422780ea033413c9433044d095e06682ed04ae01d406682a3000209e48ad86ef0fe5095e03a80cd054609e400082270966193caa5920729f6151c8bc833101f20592113c0cd000222942758e9e819b01d414082270199091e087858480270a6404587f921521fec8a8801304410626acc82470cd5033615981c9000213dc0668099008e18440c48085265a1fcc0b8907721020b0c00080770e163ff42d48b6a8313072400080cd04ae18447ee80cd0392000414c808b0fe641dc27b87f5115a52642fa80f1276e05c484082c30312126403a810f24ea0134915926d0b52251a0c4c0010c2213dc28b832b2a2244fc042981f0bda0622066c1c9000201dc03a833b0932126c0668909182e3aac60a870b05321d1c75f82f31d85033619d849b0392000403b807509ee145c0788069080e1ab4666804b0e16596c93a8ffd303e042c08980cd26ce418219dc1c9000201d427b851706560cec64d80f106963aac666810d303e54421a5c54f2c710cee27b8ff300010cae3808299174d0bb680e80f085d34cac85d42b382ae0002133c2c30b5107260e4807504bb0a04113424f850200cc25d810f24ea5284027845306760e5a0e4c10303923f6a11dc49903ff0a0433c41c98e0e01d20dec649067106263f987f504ce046c7fe4103914a0002065d555087205c40e48302800300040dd810280030624065800101e200dcbdb8e308317156ca394189806e062411d8dd8831300040ff849f023601e4020807501e207ec01b84692bfa520445588af0d0241dc44885c70fda4be484093b725a251fc3d887b909b208f40b88189031637bcbed80b1037908ee06582ef0a4a01d400080f1015645ec23186092e72326413b9158846b12bc1a5423388c648fc18b420faf6e03c2102c2a704f250120dfd3a10f3a26a20bcc5ef2ee1032e065803702f207fc24f80010d9a03c403a81fb09ee11a40df8c9b17b22f4c5eb8e37040a10a43048d7b046657f471e851115de2c143db971d09c62cbc0eb85e6840b00dc5ec8c9b093e000436680f11c7e2bd434795fd15de38f20dfc037019605e40ff849f041e00dc719849f00021b3401b820515ea57f40df420f90a638aa065c17903fe01d423a803b0fde193c2578af1090e15542ab824f09a6133400080750c7e127cb9580010d9a00dc05d80cb17f61ccc73087bd25dd07fe000807501e200dc5e78d4117a200cc140810f097601c4026817f8976043c5ca82f3128e48aa0bcc0371bb205fc34c80370a2e018c715817f02f226cc12741e384a219fa0bfc179093e000403a863f01e200dc05d817f1772379c3f78ddf0c1235ecafe843b1bc905fe0bc849f000203c403a80370a2e05fc10780bb093e078cafe81fe841f111c72741ff8002010424f807501e200dc27b864903fe4afc442888f11221fc4a93974700bd07fe1128e4c83c7010424f8075006e13dc45688ab115e221c44887ed257e549c02f8e4f0cb20944537417f817618fc01d87ef0c9e12bc578848717f6151c94584d103da39845858135028605646fe8fd107465ad20bcc0371bb2000403a80f1006e145c0f1869902fe05e20f6c5fd0f7a4a4a0f1c0010a2a03c403a80370a2e02ec0f181790d1e52a40868d4083c71fbc31a8d4e82f3018c5ef8be3021a351a009c9cb2ed9000601b8e3501e2004c00082ef0a4a07fc0bc80f1006e407410781e32bd222b4443803703da4afc6ef420f81e2407403a827b006e08d403a864f095e1bec107803703da34e20ffc1790df613dc03a827b047607fc27582ef03f600dc234845d1a82297432e8e310d061bec18889591c56594c31694f9131508ee2758037046b127c6a041ff8d061becaf488ad00ea193c275827b006e11a4257845d12e607fc107d71514b907fea408d4c8003004c00080f083c7145c195400183c601d401b84f70a2e11a40ff8499093e) (ReplayFast.packedGroup 6 0x95c2a794610ff242a43fb880f0fe641d400081030196319c8e08c408207153c08140cb800251843fc90a9039a58f431292d50932153ca3087f921521fdc40787f320ea055c06591c11df1032e34785152952153c2388ed70b225e042dd85ed0f1a032c3614397a59616ea12bd63d0c4a4b5424c854f28c21fe485481570106000412b80c51842309417f8ecd0b1616ec3c686c5169e0ada17fc97d0bfa065c0654257a8c21fe4854800104ae30846338a2d2da2347212bd4610ff242a40008169039b3d1cb688fe682d31a3c09fc511021b52a40db4037806e04340e681690d9a000409f8cd519a642cc6d6413faa7a000412b813f1b41095e0008f82839b1a3c0008e3b17d6352c0e68df919f6396c28881c9002e392a0e4c49d039107360008d4b17d62fbc08b81cd1c9613bc32384af0af50736281868f0d9a00042a7813f272a127470f92bf0392192444284cd0d861a3417f878d1fe9043601b8001258201d47eb8257021a00c43bc8001072e54f416f854f00023f34281868f0a220724a5484991f060cd41cc80b501b232dc40589490bfa1f040e6439980023be212bc10d04ad0e5e09a95d113f5095e0008f470297011c28180012b0a3be2092c54f286a4a543c686251db5043601884f325820004686897d035e3f340ac810d1ff63d7c12b902c821b00040238d0d09e625f401881af1f9a05642a7812500023f9a065c51109a227dc48c85e30dda1ef42b186b880eb0004717402f8f2e00bc30f4037806e01d4086814b019605a600083968197000406589c51f9a05a41cc813f093a1c0a1ccc0011b4105a66c881691dd5032e23a80010732368409f849d01950e660008f37272a36420a5c10d00ea00dc34780011bc62fbc71d8beb1c3e352c03f8515027e392c2778a4725ea1df4af080170e4e4a2a086c075006e0004086861f1d4600be018877909e600bc4c0410d800201d46f18bef17d637e416a92c10002392c2a780b517d62fbc7069241036e396a03ac037000201d4086814b105a3ab47498d61257604fc75e414b8002052c7418d61272a4aec75e414b89e625f434780010a2a2604a54859b0b3a052c1cbd2bb1fad052e000814b1ea6361409f8f36829713cc000814d272a36b45d08d911b92448cb6898410d8e23343c6828d056a21dcb748fcc821b00046f183f7021904fe24e8572821b00046a5868f1c1a4e5409f8e4a80eb00dc34780012582043403a8ead1bc63a4c75e8e8309e600c40d7854f12fa3f34766833508720a3cb688879119a23243c68841101e6104312814a80eb000403a410d818a34346f140758f2e38ba01bc0012a7a378c01b8d4b00ea37e484d810d0b22153c24e8b33257e3f34445891321524a7203ac0012a7a01d4086c7ef1c9501d6000953d093a5d441fb8e0c806f0004a9e8beb17de19249608281021a392c01b83971bf2241c0a6869916663f341588074872f0004960953d17de2fac08680371c9600cc14090d9120e012c5f58bef2746396c0d4961b2c290e4e79b83291f610e0ea2d8ef88697516c8ad8ed6868337247038d84867752ec78a432b808e00049998b811e490bce6dd8f5f2a6a40b2176c58b1edd0bae34780011c960724266948e85bf000477c8cfb1fcd0b4627f858b0be21752159c2911f05098e39487190ab109868ad83d884af17c483d422787fa16aa0f6c95b130e0c044b741c9a5f25dda0d8d29b0de5066627f980c82d3127486f4127a62a49aa017c51500fe012ca2c919700624c7416f812702d24c340cc8621005e150c061414f851e3e0a08dd3c908f5040e74191c11ce1032e7fd97511ea502b627997c080eb546472e40379c1a4fd47af4001806e127c27b80010082032c03a864f28c21fcc3fb88910fda4bdca934037806e01d406580ad09320386327916a806f053c06580ad093201d432785e90a8e00ec24384d309a2133408d803701c2000403b81030fe641dc3859081058606c438086f50f6e36ba0d8c11b20ee4edc0b88001006e13dcb2d80f1123a16d208dc0750196193cbd8811b029f00dc07080011b4e0e4c6cc411b836213dc03a8001006e0384aaf88ad019602b424c82d302061fcc6ab8b8b171e36640ab863f0e022bc494586672cb6165c0f680f081c300dc03a80cb015a12641698da4815b06c401b80e11b3202b402380370dce369a070c0ad00ea032c01d803701c2046ca568701172604acafe8daf26e651c208dc8ad0fea040a070c075000200dc065814f01c202b404383f90fea046c3f78dce829f053c01b8001115a1fd40e480e1010d0726065803700ea07243278da505624a520e4c0cb006e13bc6d241b18362032a056c0cb015a06c6aea8074815b01d4065803b006e13dc08187f5115a52b428e81c92bd21c046d98d590c9e436428a812b172617d4afe80f11b5e067c0d880ad2e39072627b81030fea22b428e80cb006e17d4afe80f1039236c4a7686131ba5072603a87ef0195053e27b851d019600dc03a85f52bfa03c40a78db11b9e53b422d971d1ba5053e15886532a3103860708d988207518400040e1852a366a065c0cb02060acc02ec49f0002021449a805d0bd64b7a065c0010206032c177815700bb0004020849f00ee01d40fd84f7010a24d43f987f70fea22443f688ad28be549c02f805d2bfa08e41c180e104c2211447590db0abe))) (q (q (ReplayFast.packedGroup 6 0x1264977402580ea032c0128001006e0aac4e48397073200dc16e82ab05de14943868ac4804b000401b868f01960aac091817503321fcc83b82ef0a4a009428893b7210205c4161831b0632178437989d9088a02f48334025808e140c01b82ab139200040ca80251ebe0ca48164025808e140c0124195806e0a1c000819510021fd40ccd15b1e8d065601b82ab2e0105d60658037055627240008fd7006e4c040008256824700dc34780cb0556272417785250002048c0ca81750a2252a41cb839905ba5e749e986690f8209cca8d84d682eb00dc15589c9000206841cc82dd0a2a4f4c3d3969503323d7c78a902d0be20e0c27f81752c7d06663d382ab00020d2c3f987f7114e22240cc849d038e11ea0ccd6951ae636140cc8dc8834300dc0008396832b048c01b868f01960aac4e482ef0a4a0004281804706961fcc3fc9077112242a49db9081058606440b8870d0a224be437993d30932196433487c1092e156c0ca83190cde1b14a12878d0bc617b4b5e8f15039235ca0cac28726de0c5c22894a1293e0dca0c8d3b7020600041958f6e824700dc34780cb055627241778525000204ec1a0812304761fcca2d81cc8247000401b868f0556272498082ef0a4a04ec1c187f320ee4edc19d80470002068496a92d103bd032e065807480371a3c5238647095e006c17f8191032a34ca065c0cb006e0bbc292839305a2006e3478a470c8e13bcaf084af02de121c00c801b264e048c2ce94ab25150b46000839305e6032c01b82d106aa0e5c1cc435585ba06a41aa42d180023f34b6180011f9a0e4c0ad82f3006e022c3f988a7072e0e6428a979d0cb20b749e987a7073600f402090611b0a37240b882d0873700047e6815b01161fcc7f3889109fe124cb7a8fd687333af45748d60872f13ac751439385e6032c0008fcd006e0bbc292868f02763a4c0ad94df0ff242a41cc83419d7a4b5424e96a485e700047e680cb05e6056cb63808b0fe641dc9db908102e20b0c1aa8340804b4b5424e81df065200921aac5110b324f4c89695da868300047f380470a0600041948f4685e700047e682f32d8e056c045868f006e291c17785250fe641dc9db908102e20b0c38682ff8c8e13bcaf084af090e006400d81230e9a4a2c3c0969685e700dc0008fd7203a095eb7a92d4819700040658ef882771454a5492e88197000471780370c46032c12b80011f9a5b1c04587f30fee41dc40782f31d4613ac7c18f4702763682179c00117023d1a12bc001006e4f7471796c701161fcc751823b912241dc01b868f0a2252a417785250a06011c97c908109320b0c37993d30cb219a43e084970ab617f4be640cb8c4600dc177852500021a3c065807f05ba145427594a927a64ba43d3823b1cb6383427f85f114f908ee00096c701161fe4854825700023d1c7eb93951b41073678a81a1a5aa127480e8d728197000475180011c5e0004b6380ca8317051c6fc410382fa4ef2065cfe726223be205bc1a112310126025828100664364b0a403780023f0402480b7000232dc01b80011fae005c16f4037809200dc05b94610fe6055c3fc90a90196040c000868f1fae3f9c52395e10b162ada081d07721020b0c44880470a061a3c28886f30cb217f40c584968197032c01b8049016e51843f9907721020b0c3fb87ed008e140c000830f06820bcc3f7839304b2016c07e8f468197000405b80ca81bf00047e040b7806e000496a849d1b42012401b94610fe641dc84082c3016e0c3c16f40b78002012401b94610fe632dc3fc90a90fee203c281804702ae4cb40b892d509321ff42a7963d23d601dc34c86cd08d2037c0e6862b0c66455c05b810319723f9c2c5839715650736081846919723f9c2c5823b1565040e9cf82fe81bf012401b94610fe61fe485487f7101e140c0238157265a05c4b1e86250a9e020c03b800108d2037c8ab80b1039a166458a81030265037e01b8049000251843f99077210232dc16187f92152140c0238157265a05c40e6868f0a224e7c37993d30cd21f049b7941b1f0501260008fc1006e51843fc90a902ae1a3c000804906aa037c75e8e71148e1644046c78d0119037e01b94610ff242a40ab80010a2a01fc34780df1fad0d56024803728c21fe485481570d1e00041aa8ebd073313bc523897d0f1a3b342c5808c86ab00dc040851528c21fe485481570d1e037c0008fd684af055c06fca4725ea1e342c4808d9eda16ea024c049006e51843fc90a90fee203c3f9907502ae000496a854f093a35840468d730b2202d48fe91c10b7603646c283bd169e3f32046c0372c7a189496a96eb011a127424c854f23d651843fc90a90ffa1fcc0ab808300ee000406f81fb04ae48646e4858b0b761e348a3867f08c219d4199c2430515095e6c296d11b92207cb40810382de0f94c0740df8a2a2e8c312854f1b22037c0c981031b92162caf3823b8a6e183c2dd41038b3217f448c86ed046219e206fcd852da23724b43881f2d02601400a802302de0e84118901e8093000496080491fad032e9608fd68093015c01b94610ff242a43fb880f0fe61a3c00091eb25aa58f411d8f830522095c06580490a2a4c34081919d2d2a496462040498a9e41d40ab807708d2308c7388591016a44c4bc091fd22ae036406b80df082a0124199835482071454a5482d48197) (ReplayFast.packedGroup 6 0x229c85485d50ba25a8c29995bd117d006e0178025003604fc017802502d24d1c012802f02d21a6405d868f039a083c75d80171d8d083e98987f921521fcc83b8699017613f48c5915302e20b0c386820f061e40a2107c68f148e005caf0878d05fe3c7c2a381572eb5073698987f5115a57f424c817f8ff242a42ee8fd482d34c4c3f990770d3202ec5ce8d5f039a05a46e28511061e1124161817f0a8105a62f78168839b4c4c3fa88ad0ff242a43478db905f257f424c85dc827f1a6405d8de117ce352427e8259027e37dc1078e4909420734a698e5502e214442248540841f04fc6fb869901761a3c00b82651ca904fe09f820f1c910996a7080c9100212648d785dc841f1a3c52384ef09fa2f9c34c80bb12fa395406484990bba23149cb82fe8193133c9e5401b805e0094716801b01920b7c13292d50942077c6b88d5f28b613f43f9907720ea41ac10742df805e0094716801b0192009434c80bb0d1e0be416f945b028a16443fc90a9011a0c1400b8eba860b516c3f9907709fa454c161830e811b40a40468a4685f31a6405d8dc5002e36e216fcf13002e3c7a064c02501924d1c16f40c9804a032424c858b0bde1a3c17c945b028a1fcc3fc90b121521c3c75d42f99e2649e4523828d0f1a41a216fcd712966357a064c5ef09f257f48a088ad051a1fd4a2d89c91e25006e064801a84cb077496a40c9a5aa0094b70401b804a1a3c132801b1ff20324802401b804a006c7ea42d584a2016a00dc69901761a3c277897d1a22006a132c0251faa162c2f784f90d1e09948a0808709321fe4854870e84cb0a344e441cd830e17bca01413f8942043472a859924323d1446593fc821b1284233803f00f20c14afe401ba4f20aac00d402f81e600940178f8081bb2bfc8ad40c588260672017c0dd005e0312083cae50151031606e80c50d3202ec28a868f0219031608380f1061604fc06281cd004a17d498987f921520994bc08f1e839b037408380f1039a04fa083c0c501ba009416f82d50a2a467405594510d3202ec34794a9020e2d4c039849925a90b5601280dd0d3202ec5f382d485bf13ac16f82f90a2a46740b8930d25823c4c8d2902885f34b0472440c581ba530c06242c589d63efa062c0dd018a04fc18581cd004a3f84132c2652625073601284eb1c7240142fa81698b164f9a09fc02525823f52062c0dd018a03c206ec0f3004a3a840128f810d3202ec0b4813f17f2073401292c101ba04fca3b8fd51fc23f2c16280f102a617cc0be84fd23a220c44178833107a41dc45894bd2ca21484a7182f9000a33a423b820c839b009409f94771f7d04fe0128f81004a3a8406e81cd004a0b7c18580f10d3202ec960868f027e3f5404387f921525b447f041cd839a0aac14384590f42255c37c91c2839b03741858025039a03c40a882872c96189407884fd010e1fdc44482ef0d32015c01286cd283e5844382890f12562264252847d14b65a12185c0251c590bce1478e4485db13f488a8f0485d71894b2e42df847638b2168c031035d0b1e7c082c59f960a3c7df41cd9f0209cc71640dd81ba51dc876804d021e2e5430494b1039a251a136c5690d7906de90b84c3109506362a78eda82ff05c4a5e40dd81ba03ce0128fde81bb00947c08025258240745a780dc81970cd40aa80ca81bb38b41688b77010e037460f8699017606dc11986731d8d03765bb808709fa0b7c27e80870ff242a43fb880f0fe6229c3fd884122c2043c25d91eb0d3202ec5ca86090a8e2d9ca57826d036e1894b25825101ba19cc7e78d3702450376b2582510976043c9158699017618245b3817f01e603745ca853909fa06ec08b85590f3a451c219830b0606146416282c7139e27e4535835f031a535c41542df99a21fe485487f3114e1a6405d81b70c2a4012168cebb1f3e3fe427e93130fe61fe445390a919de1a6405d81b70c2a40a2153c2512c9509ce14d8fca84af17bc2c591f92a9d08ee1488fbe846713e427e8ec6840b431470641ff85b6112c18d41cd8c061444347891f0f6e2dbc1258d3d05c5071e45691af02f106860c3926a83330cd4821883f07b61fda0cac7a116b90646855874e82eb133426c93270d85049624d93a28247153c19a80cba1f6036203ac5390ab100de42188ce804b01d40008037004a0bbc29289a51d4501d60128bf9004a00dc36f800101963f5c01b8025055a13cc94a863b286a1d2c1778525024601d409a8027264e16742cd94ab0e6501d601284f3006e0ab4a1a807d252a1d2c17785250d1e18ec4d4800100ea4e54176812480eb00dc01282ad28ee00046c280751b91048e000802509e600dc156943500fa4a543a582ef0a4a1a3c31d89a90c4a51dc0c88801110e5bd423d40cb804a13cc01b82ad286a01f494a874b05de1494347863b13524c640ae82de804b00dc00080250196048c2018de28247000401b802525ba032c72582a70d1e1924951812305d6072424c81ff1a95048e0658001004a00dc153827b2a3e57fc324920711064b747258fcd02ea38340a980751cb6048c6a5849d0fc905d63478025006e0a9c32492a304f6000496e80cb1c9608146a5849d04664bba091d14924e9032e0008037004a4b74324827b1fae47fc96a40758be205f4281858b008e4ccc40288d50baa1e9c400807908d21a3c58e8105099a)) (q (ReplayFast.packedGroup 6 0x4da2072c36301c9039e0ec80e6842b1bf453b41dd80662b1a0c5c37f18d503d603c83fe81cb0db45314067803a1a3c0ca80172a3e192436184cd02fe009434c8329267652a43e484d500ce09bc109821b046206c407a80e50ce21612033c0172a7a065401286990652192400e951f0d1e1b0c26684d5051a19fc24c806703ba005c324801d12261a3ca8f86c3099a19dc334953d29524cec26880250d320ca40f688591806472c0c5816f0c4653920f6d16702121594a21406782fe19fc24c87b129524cec146863f0e66019c0eec54703a9075e0eb885883ab3f54a578e2c80cf1d5c11182171806019c1759442832b007400b8883223256da0c8c36f03a9007600e81318fde005a00ec0170e0e007208cc2332072141c76240bda04e392480b902905fa0644045401dae3a0cec00b953d062e009431f869906520bc405e879d0f32007417c811904de075409887b90f8a08c40ee82190426086c4b380e5032a260c0f4818283bb04fc112895f042a087c1fd898303d205ba098c317002e09bc0ea833b2a7a009431f8699065204c410c8967032a43c40c14131802e0ceca9e90f1026107561b582e30e19065639980c112e24f5cb4b4183920605acb06413182de089208cc0250676005ca9e8317003a0be405e87990f3a1e34178863f0c921a64194868f2cda19fc33b87330cd204c436081830f721f1491f86e9032a046404092eb09cd0466481816b155e279c08c9002832b06eca0c820f09ce25fc4b781ed131a26ac5e541838faa43c42bb857103064bac2a24183920606cc0b589df13da27c44f189e513a6060c4ea4131941a27f45078a1d1432287c2058301179603ce0ca9002803b02f419d8017004a18fc32486990652007413787990d1e2374896816921aa0da41b581dd09ba4a8c060805512e1007605e87990f3a0cec00b863f0c921a6401283292cda19fc33b87330cd203cc1f180c1224a1a3c46e816906d2007495140f38d1e075489681690faa13642bb9426817b009400b953d062e0cec178863f0c921a64194868f2a3e1b0c26684d129521f3c3eb87b90f6244b407982190cfe19dc2bb85710cd218240e680bd0a8a1cca05ec33d02de0dcc05e8130839b05ac0e64341920606cc0b58adc803b015400e42f19c8a0bc47e6433b837a005a18bd413002d051e18b815b028e37da195c3511f9d0ca605d8d06862f39140a28f10861f067c913430b81e23d9a182ce4525aa405a17fc44f08c2043ca5040f78aca03da17ec15b1c910be67e58fbf052a38b217ac7bf25150bc680b93471b6d0bae07a856882ff4cec0bf42c794120b1c50382f1145104662fa811885bf059c1ee9696858f0bf417a89fe84cb3bec86f8fd88477288450583bd14190896112823b07960efc51f423b941a0ed4507422593ba275c1d989de839b18044ee8aaf13be27bc1db8fba83170754a78813302d21e1c20f818a827f073409f420f8a7e14ec2c04207a25a1f8c86941dd8b5e4b0c3e741cd839a0ee4a7441cd94560f1451f418ba69e1bd20bfc8d905c61bd2079cc350cc60edc1e48a2a8037006c7e640c9886210b437a402f8e9a43f200dc15b0315005e079801b002e2fe4017408d81fa00fc67f402f811a005c34c80bb005e13cc347807d0a22139c2ca81f702fd00be01781dd002e009434780c90c8e4c7c523950509321e342a38fe1038f071cafe40c9804a3a847f08207039a0322103c10d1ff1077600b8025005e1b7c7508fd5021a3f82017c0170d3202ec01784f31302165403e81f70a2a1a3c0bfd4a9224661043ce8b3c805f00bc95d8016805f00940178d9f004a05fc0e6c4a11fa905fe3478025002e145427989810d3202ec4d282c702fe3efc12c81cd2952162403e81dd01e2478c10398410c4a2ce47ea42078efa167c29f853b0222510a0eecfd50bea054c12c8b390c4a61043c685b9215222c4aee8fe0839b405c7e78f11094217bcbc2417f804a1a6405d8017134a0b1c27989810b1200bc347859d0b3620b436a817f1b8a36ac5ce8db71b7210e489198410f1a073443c8251040e47fcb4e417f802e20b436a84f31302166c2ce80250d3202ec4d282c70b121454017868f2952448cc20878d02fe065412c81cd887214540a985f50b7223344679161106a0c0c8e882c302e2474a0cacff9200a054c0ee95dd23ee1d3a0bfd5f7202d05a689687e30751005e00b80f2827f282c50683b1141d037643a808a811b00940178d9e802f005c00dc0251f01005e185802f027e4d1c017801b0616037428a807f0d3202ec012868f02d206542fa80f102fe4c4c3fc90a9039a4bd42c48017011907361129028811b055c0464195804a145403f868f039a3f520bfc51500fe1a3c6688ff9200a4bd40ca82b7180105a6185802f0036037428a807f004a1a3c2f781690932083c0bf9312841f3fe40e6c157039905a62f784f90476450209fc0251b3d04ee24c92b52e5d037634c80bb004a1a3c36682ef02d204fc10791eb094204ec07885f522b6054406e87f90fea1ff48ae9307215222b42a685490c565a4417582ab239a343c3c88fce841f1a3c28a807f0d3202ec012813b01e217d40a881cd239a40a20e6d2f5148e16243974169804a04fc8e68dc4827f1a3c28a82dd0dea1e9c17786990176009436684f90bde162c09d80f122b605443f987f92cf2) (ReplayFast.packedGroup 6 0x88c1098105040603bc03881319ca6370c7d481311699080e10985f101560aec5088a1f1426296c497889b094e089410189fc844b0c0412c805923e2387a101d5a50516282c1ca80d1138d06461118190820f01c4077cde31ac23a0c0778e92820b373472f8fb501df03f45a6401f803e03bc259951300fa00d48768555021e008c10140ef803e084c07786fd0966544c2a381051d463f7c02397fb1e8d0416a0889390096469c08581050a2a266408341059a560412077c01f042612cc2c580ef036106e61498f8283633a8c7ef819980e23d1a077c4b32a26242ca0884f100fa012caeb97c123b6469c09a828d04ea042c2bc8d310f2a3f340b080ef03f20192082c4f1006a4d7425995130096476c8d3827526de15e454b8232803f097400f407385321bf403995931ee5039e0aa8198803f007c7174071829a041200fc223044a1bf401a84b30426007c087811300e2462403980e726a201bc01e82a723260aec4fe82c70602108450740e78216043c25982750362151c2bc856f048e039c1b587610372173a123d61d18cd039e2b78579021600d4880937301ce133488d80c90cca0bd42e740e78ade15e401a935d0f7e08cc07385ce836300d48a684850cde133426981b080e3043c37e893900e101ce3fc90a90fe601dc7b991ef207901c601a84b300e212142a3807319765652039d61d1ee501c626684d3137a52a4695401f844a00d42598213003e01cc871807100462e542aa820385d648aa09fd5e72152492a039c2230dfa12cc1288b950a8e15548c487fb0fe61fe48b090a900e646dc26684d3040652a433a8bff0cca4a2c3d88921027e43c2101c077207a579c2c58157249501ce2aa854704a21bf4312863d0cde01cc31e84b323121fec8b086092456091c5b38203079d091e3d890f10de204fe219902480e73ed46958d290436055c0cc8fcc803f09fc11182250dfa00d4259821300da01cc01e804d003e46dcaa584cd09a6151c1a291890ff242a412394a9054e600488d8665295212cc01a806d009a015cc00928b01924cec49082bb027d007e259803504fe01b400f977d00e6088c11286fd042619bc14185470aaa0bac2c285ed04dd0a9e6108e0718cd04fe21389c713e6283c09f90fe850712cc01a806d009a00f400f977d090a160c26684d30ab61d9417587313002446c7b9956f1da109fe02591a684df162c0ab9516848f5a8c7b942418fe6021a112c4b3133a089211cc76b1286296c1c380da84671ed43ea4225844612cc02b8475044a129c15d8b28844b22744988223143a29e4365876b0ece250c39b8a7106ea28e41f58a7a84470a4c14c8e1e80271c040ad80128437116c8bb914684273f9c107c0011fc107b631282a683af0a6437e8683059614243ba8283213a415c85d92032b221b8c11c95470086107495041d588fa125c2a39556839b03649b585ba837f1fec3fc9151215249c20cac54715e1064615d8a1c8307202407a417f8d221a4c12041759f5e39645b0900882d7191caf084af251a1d8c33a41698a124de20a3c4a12ca504c607e8dc281e7422c2b040df8002367a05fc0011fa901d62c38075048d02f64ed89dd0772275a012c0df1f7d00762669224802f1a643478017004a1924a9e863f0652007403f840300ce02f419c82f9017e03cc46e879d13521b04b40881681ef17ecb9a40f3a3c2019a05fc7b700fe1a3c301819f123627dc0df40bd8a2a0b841a1409d8ac6085a033c01d0d320094194868f0a2a52a400b84030c7e1924033933b067202f43ce87990f961ccc04e846523960e441c582290d82083c4c040bd802e0074201953d0c920ce4347851500ce4ceca8f809d239630b460194f10cf202f409887cc817b15dc0b78caf29c902763478699004a0ca400e851500ce52a423091e280cf005c32488e30d32009419480670f3a1a3c00e85152952005c31f87990e66192419c816912461fbc20190d92a7a02743e280bf0d8226042cd8543017a19e424c820f283245240c18304817f1f1417c878d017e0c2c50b8a0f065610e407940bfa1b2051c13f823122b2014405f941901ed051e28a9207026348fc85c409d8d32009419480670f3a1a3c00e85152952005c31f87990e66192419c89230f1a1fbc201953d013a1b044c0859b0a861f5405e867909321824185816b0c020c1455780f2817b01fc118805112e1027600b8025003a100ca9e864906720be428a868f00ce1e640b486cd143e283c5118a0d14320e04b0f84110eee4372033c01d0d1e248c00b86490d861344a8f89130a2a1a6401283292952100ca9e87cf225a451c28a807f00ce084c10d8231130659c2033c515247e073485c80212fb90076098868f00ce144400e81950f6e05fa033c0170c92238c0ca80172a7a192400e80670672009417c878d017a1a3c1ef87c702fe1a6419481910f3a18fc3cc873302ea38b404387f921521f2c17881d504de02740ef858b0682051c2dd854703d9075634780170c9200740ca806706720f7c3e3817f0d32009419481910f3a18fc3cc873302ea1f2c3c6953d0cee19e43348499013905d626c80c10266075c0ba409d85e20be42198e2d03aa021c2a387fb03da21dc481816f06820f4c4f6809d13e1081e1d6820681c7165c071421f833e11c210cc4fb2329085e289830e805f1d8401741d98216))))) (q (q (q (ReplayFast.packedGroup 6 0x6e205ec603032e043c372402b817a019c2fe810f196e081c71d8cd70466116c25d8b9503b252c487891472a5e158c3cf802f220200ac127863d0c35081e033930d017a17f408785bf0376015c10383af08b60b9c7f5886d048e1bf47f4424796762cdc54185f706fe237c40e88810699081e05e80671c5e3f34986908d2b16081c7f54233a0064c347568047201e140480686830bfa043c7e690eb0f2a562c3fd87f322a2224425d94b10d6a156c3128322836311a40d842078fe641dc3fd915118523b3c85d903a817b019c57e80bc81ef138c07b91d8817b019c90c816d00ce17f428887b72432081c15e8fcd13f6468c23087cd166a02f20cdc19b0bfa2a2c8b3920c845f16442c58f1e844b000472c406784224b0410880670c12043c25d926d00ea1c643a6822383b60cb210dd00d0002401a0e8c5070be2162c76e81d1118a1a0ca4341d182fa162c76e8153118a233c83b88a7290e20d49999571014a175434381d1008a514c20d8436838f57f40e388ad0d3a5202108c00b004908360008fbe840b000471c41f1894246620f1d161121a41dc0eb41c98002018c7504199951e0c9a02ac36506c601544bc400b8332002c08341b983b600aa0ccc00b1fd101c6915853904d2076c92f802a80170664038800b017d01c60cc82130e02072423384f900e200040dc89850622078c15780f117fa3f2a0f1ca1d307a04d435284228373066410981b900e2072400080631d4200040f18fcb055e00042f787011b3e32c4656860920da16cc59841e38e02553c45691af10ad072623381990e02084c0dc89850002553c18888ad0d0e1a144438a791f021d6454093b90a9a152452d892717121f9a0dcc199042606e438080f12a9a078c456419980163f5c11781990392084c6d08f4703df07bcafd41c980c63a8c03881f10332084c6d08fdf039208147e641c98b16060c7f581632afa133426981c8840b1274101c85709864afa0c1c467030648c20f8c1991f0636849e08fde8333002c7eb8fdf0426018c0dc819883df20040f1d1af2da106660cc8ea283b71f5c21287cc833312ec0cc41b980e200c403e8609021e12ec5ca94b12efa14e4175419180023922038c071032106c60c190ba832338bc14c81b1010e1fe485487fd0fe601dc03184670426162c0c8858b2bce046445441b180163f5a0c8c1572c7a153c92d413f8fe61fe455990a902631a84af140d1a8221da2005c0d10016041e0008fe281a303440058213020e03c43808fa10a8e053412b41078426002c06885ef0e0213e4a4c88ad073a46bc08380011f9613e4a4c88ad073a1c040b1914b051a4ae4312852b0d6d041ebb68a3515a504160008e2c81a3002c038c213000238b427c85ef16bd002e0058fe8806f2a5c0ed401f8b1605442f895168023011c703400b801657d4109801f00161da46d081b9095e544c2a3890b0c4a00442788039006e18f403e80d10a2a01c46488c931e6e4a2c9b996d709ce167477540d1895e06c2038c2590a8e3d1c0a680fd251223344648841101e484201bd03d1f6a3dcc0208259029a03f40689288802314143418011051a0a4c14b914b1f523cdc7e6816108d25b4c77540118b1614148448901215200444bb8f3680231bf412c8011006d002e038821300162bc42a381051c5e46243fc90a902ae578a082c78d0f2a451c22d8fcc80e70d740888bf2806f4224432852f11fd002e11184af00e2007c109858b1b42002c6838e531f52462412c81570ff61fdc3fc8841101e42a401b8547019616ec2958fcc806f182493680f902122d34312867f2e523ae2005c213003e01c46d0858b095e002c2a3855500e6182401b86750cfe090c145835d04d900de312863d006d01ce27f91890fe61fdc44887ed0aaa01042578105245603e402d82510cfe189403941058ab615a424b835d06da1964145867c8017084c00f80711b4212bc005862524da19d433f81110665002e02084ff08d2162c11184af020a387c5f48bed04b21824936857f01f2156c49b805b0a621fac3f4839d107a22448448211041a125c19b800b03de07c432f886711da1a1c470410589fe46243f987f711221fb402084af0c1249b42bf80f90ab6016c9d4849681df4a2c936403784462fac70f8bef043609647e689fb0f2a0cd42dd8037042101ce5a68f8280e3007c23a8213095e01c40fd864f15e2151c039810503c603ba082c58b1c1a0c2c03b918902ae1fcc09f87f881df162c2f8948d029a352c729928901fa0104068d59b119101ce2a38a57130a29c453c86cb0e7224bc472889b0c72128c34295e70fe623148c489771c1901c6257801f042601c42ab855501a2064403986750cfe1d8c3348665068a0a2c1ab83910e661ec43e7879b0f023f34160816f195e02f2068c0710aaa151c109801f0b16088c25784750902064403980d118d2319c70691b902ae52343d882050bda2d5a068c2130c4a064403982230be204c4083807f015607e415d82eb1422285c50f8a150af212344e38a1b070e19bc3b589fd125e0164b9f40718426007c2578071032201cc11186750cfe19a41458395071a0aec50989c701a2282a038c01f095e11d403840738dfa01cc72f40718c4a084c2c5819100e236147068f37061601dc8c48157169a1fcc3fc80f92bce42a42c3869d233501c631281910dfa) (q (ReplayFast.packedGroup 6 0x17bc7f041098df613ecaa8405d80ba03c45de915b0ff242a40a881072bc2151c2de878d02d6291a053c0a723a60084b6c405d8d9a1174257805d019f13bc3238487002a033a02ec00100ba40fa05cc0b9026e1bec27d810901e25604456839d235e00045de815b1bc223c475b8aad1cde442cb7c415b8df613ec08480f12b0222b41ce91af00022ef4b5c8e2d11e23f2c0008aad1ded04260008ea1000204247c095f51c590426257803f0002056c08484f1007220844859513012218942a38fcb1dee04d405a8b48821312bc00086991c8a290447f87ed0211056e00088731c5904de05c86fb09f6596c05c80f12baa00040f68f80817302e40008107257638b205cc0b90002073c75040b981e2149400084af00ba05e42f680b9075e056c04287f70fda04dc2778647090e3f84659825b153234ca0bcc00101720ebc0ad80850fee1fe43f690a9026e57842a393450b7904de2578ec9007e042205cc0011f960004be18fe280bb055c0bc402381de02fc02e80b90466091c01180010a4a0b74386846f16e23952011c525004603c400082dd0e1a11bc09b8df6815f04d40a992331c89008e2c584f901e200045de82dd0e1a11bc0118e451dba231446788a7106a02bc0b89082815f145416e89210e1a12bc0578021002a01449b9935d0dea1bcc49184d10f4e199469985d12516156c12e40238a2a0b74490870d08b2008c0d381a32365008e16e870d08de12bc28a80af049e0054011855525164dcc20b40b9817e017411980f1177a091c16e85250172000416e85250e1a2dc47f040b9a2b605443fc88330fea22b485487f3114e01dc000851509f2162c05c96a32bba4bb455d854709321e4c3c7869d0e1a218c236846b210605c40578021002a121424484d109a61bd43d385d10ab61d7c299825d117630e4470425d82661e1c1bd424f85ba1c3428a80af00420054242848926e61344325863d235a04cc09682df0cde294a123c0010a2e005c7f1423381de087629280d280bb02fc02e80ee82134cdc23190f10ef643443d2926d0c9603e416a928e81df00047f2405d80ba149430484632e7212bc87887b90f6203bc31e83cf021250648298669274903be23190f10f621ee425786092e7234cc33a81090cca03ba0bcd3451575017602e8179043a03c411981cf0a2e005c0008e5682f30174038817901e208ce00081cf1cb105e6038805d0a4a05e210ac5fb23c25c7435197d708be2f6a0bcc03f000203c45de81cf2d7203f40a68be71bee4cf472a85990a825c7435181a5291101762928215256e48cc09a81791d4e01747f14179a46604d485f82a500725574410817900ba3bdc119805d1fc908ce02e80b515e63f84110ccb3300d05e67338ea91d1602d474e8c0d0f2a0cd425798072a263a942a3885d02f1085610a822101e217d410e84fd217a4de424c88012a2646bc546421d8002145c10e4221842a0884b5c80f084433aa429280f1026e26c47638c1f300d085629282150a2e03c44d880fd043a00fc67f8fe5002e3454c03903e843b3b2c00b8ec8842b08540008ef6842b03c459685f5029a26c407e8fcb0f2a3a8401f95030932544c2a391f3118e081c46288c9086a0cd483b87ed298a206c02d4207829a137c8f942058b16521a0fec15d0a22065c2cc918528aa07f4896927283fb057422b82a9012a0c7c0ff84d12e3d07b614f86830df64d148b941cf8bea03f48f8843328c21fdc3f687f320ee00fc518805b0586498a035c4bb2c965f4435f835b06ce11943eb40378096073c01b806a83c71bf461482cb120a216c47e41d78f2a06fe31893b9037e223426496d4837f51ac9dc419b82a617c40cd41b9a25607b4091419da722187a0cdc17d20e25ef20a2c2051c7504762f7851a821f056c14a808b0ff61fe48a890a902b65db4971822081ef16440a2948b28b5039e05f8fd681a30cd40aa80d480f702d403d80d9023a07f404d87e080e3000475040678532021c3fd81e30fe500ae1658fe48027004c038821d1695004e033802b00261a6405d8071096213bc01a84870c82234c301810f16ce4a2c3d987990f9902f606c83bd0335004e009820d0055004e015810700560414015807100ce0004380930d00ae043c0738c1b0026518475b80d10fe602f422d8ecb20ea39bcb50926b132e43fc4da40e789fa0a64000870100ae004c0ab94612aa21fec3f987f70ff245448b0890d20ea203c85480f70642066c073921918760342073d0770002039c05e8c3d03ae3c8a0cdc591016a49ac8fe85bb01ae036421f837910e220643bf40f78a8e16b48c7914c81cf0a64000902319ce085494340d1a8c2055c2fe810f09622d9c14c85110f6e034422d87d30f1a1e7c0df80f713ee23640cd407585020b02038c0670bfa043c25d8b6700ea1c7c03840d1a43205b431191c480e317f408784bb172a0764038402b8056019c06892c101cd034601580d10056019c073c10f0c0600c425d8b9503b22d9c03a871f0e9a06e2015cfc100ce039c01592c1033906e625d914703b6440417f419d821e180c5f78beb097607640dc807481cf055c0738b4f0055039e01580671f9a005c9868207006a25840ce84b10c4a234c2a38233052a022c3f99077048e42ec0738e92848f039c7d4423381ce3ed2103c10f0c0612ec0ec8b6700ea1c7c0dcc79d0c8a) (ReplayFast.packedGroup 6 0x1c0414c80ba8277012c01a84b300da544c2bc8a68826f3efc7e582cb2b1d032601192c10192043e07885170046042680e8012820f3f2c5ea8ef6819303bc06486fb020d032606484fb0bea1484456839d0002008c85f828d09e246dc312970b1fc5037e228979a819313ec2fa9551020902eeac987f5115a17d429084bf0982008c01a959302a2519a011c0df021e04240008e2d019200047ea80c9004602ec1778699095e57d448586250ed204dc5de80c90046000405d810d052617247f24137826e04ea0bccaf10c7e4a2a09dc001021238b209bc0c90046000405d82ef0d3204dc37b8fd4826f0324000806904423f52084c13b026e0324011810901760a6404387f5115a1fcc83b87fb22a200040bc803f005653120bcc0c9004602ec14c80011d96307460c9089250e55141c2873f0f1e11b42358bc9131d0426084813b8192008c05d8299010e1fd445680010e02553c7f0410f8192008c05d82ef0d3202ba084c1c7095e042401d864f0bd2121c26885470192008c05d8299010e1fec8b08701021e59dc0cf85fd042e0b0c2b792b30611043e0648023017600043808517061617d41e14109838e144c064802301760a6404387f70fda000438085170212043c18581371f5e2e6c12c82c3217200f407e805a826f020c064802305de02ec14c87010d3204ea087c10f033e099c8c487fb22c20a6438085d30611043e04c91890fee1fb43fd916100021c047d782591736561c161840d2e5e008400a803d00b60dfc0dd84af0b7e46243f9907500021c040879023087a588443e8f23105203ec0c7926a821302ec064802323121fd445687fb121a0a640e3870109f61a0c9e6810917ca126431285ed026e0b0c5de819f2e5e005424389f70f4e483c37041378e022e6c09b405980b2270a09dc7b72e3a17ec3e6824d143904de14c810923121fec8a892870e7e24348b080010e021a7c1838255148a198205dc0011b3e00047f180bb01924aec05f40bb838e1fbc0e384ef0a2e005c0648023000202ec09d87d1026e410468d8faf1cb217bc98982910ff2450432390a90932120c94685dc826f145c00b813b0fa2032401180011c5a3e0437f8001026e2d8209dc1790192008c09d82cb0dfe00040e48b9b1f010726918907711561bfc27d80011c3a560412c80f12b062d3c179413b80023a84064802300021bfc71681c70c8e13ec29484ef00023e0437f84fb17360a44161813b2d51071e05f80c98192037a08fc07708ce05448ad858b1576525c3f940c98192047c57c8a24823f032428b82ef023e0722005c2ef0a2e002a0dac021007a4cfc58a411f8002367c127811f02f3000428b8147802e3f9208fc0c902f2047c00084051d41047e00084a10a2e005c4e2882d023e408c86f8f22823f1284bc340918bea0242064c0c90419046e3b187170e46195c33b410d80023e02064c023094208cc2928023039e0434064811b105a00041178107263204d47f084a10bde5aca08dc4a108ba08ca064c1cf021a008c2928147023e034c1b891cf00a200f48bd851505ba1c3406481a7137d032600084a108ce06d4c1a843101920c74378868104a219c402f811b12e61fac31894811f55051e01180ef09421e12086c071028e073c01184a1038e08cc0008517002e14940f881ed1f5a043481f41f18a2e005c25081fd098e3c820e3c023028e093c01181cf007e128412e84fd00f2000425084670a4a091c0f88fab0a9e071ca2e41f1894211d431890a72cbe2c7c0f882a902ba09947e74247800212840fe8247098e3ba212ec2a50aba2c7c23d862504f65ab4a7d8319166a0b0c85686a92879091e01f84fd0942429c4429077231653140b882c30d2d07c627e84a11112221c457976503e1051e0e78023028e091c754425b82ba5022123c247049f1284119424789420004123931902ba131c7374247894213ec000974b0df63b22119cc4d01e1051e01181cf028e12845128889115e576407841ed8942093a0a3c1470942041c1568246828f12840a381ed0466093e1528247963e4afa119c0011f5d07b627e84a10c62429c1f78885111203e483b88af231653cc0b885ed2451051e27e80790942119c34186fb2bd25b94a2e81472c6e22b445985a7073a2434b8b95f90b65073e011817989424b54082416b8542562a0add23b01b50476b5892a882134d8404340cf895e46e424140238046083205cc3f5229502be28b82108047008c06f405da0ee05f410286dd2979008e05f805d00450246aa291f723e5017628b8525017202bc04884690012127c02e90bf051a208437d8683095e117448589bb0c4a1e242968efa80bb024424f80b90a2e00242348525015e017437d8683095e11744dd87891c61024628b8525017202bc37d805d09f638b485f84f1051a0aa404880f1177a172451b8fb2812302e4292805d015e38b437d882109e200e40488135217e0a34257845d045e4d1469840af80ba02bc28b8009095e117406784f100724adc0489513026a151c7f6849f09f617bc2c5811d0b6e23144db83ba819f145c004845d095e1b340678e32815f01740ad80f1177a05ac05781091cae3914af087ef02de155c70e80fd066a0d1c53f8579158505aebe188c31cad056e25786cd08ba04240678e5682134adc7f1405d80ba145c04181ad01e211740008109026f))) (q (ReplayFast.packedGroup 6 0x23e0008fb480e30004649405d8002392a024c00117dd00ae0008e8280470004766400b9c5e00060248517002e03bc005800109f61bfcb2d810e8003000401182c500e1002e28b802300920414a3b801309e600c425d802b0dfe01c4047931d033a56d409a80910002002c02e8fd4812300047d581131f9d00ae0118049020a51dc86384f3263a04d401895b51f7600ac28b8013033a12ec025806d01f2024428b8023002603c40058fbd024a3efa048c00b1ffa40147c9849b0e7500ae0118049020a51dc0158e9a80e300ac038408fa18e0122015c02300561c1c024405d8a9e095a015c02b0002145c0a38048805700ac37f820d0056043c000809100ba119c17d8fe080bb0244047800b021e456c3f9805d1fb1024604780230092043c00080bf021a05448ad87fb0fee210440785531f9609cc0dc402b815e0244087800109fa145c02480170056020c2fa8174805702bc048810f000213f428b8049002e008c72c8faf201200c45b995811e4622cc0d79161204600acac740af815e032408740af823e043c00084fd0092008c08280af05a204dc29088ab20ee480c0b98ef6826f17d408740af821e0434048800109fa17d40578520823f043c048810d000213f402480231c720bb40189581035e02ba089c023075e0cd444a8a38815f22cc8b081368123043c27e965b011f008c02494770209012600080491fc5003619a80db01aa11dc006883e80d3126444a40498092008c28b8a4d012201c2024c091011e047c08980af0356008c28b82ef00260a04005800119de012c034870122b61fd4456954d205204ec81596f3009104ee8ad87fb22a20a64011970b0276189446b41ab815e002c047811f000202440898cef0046012c28b82ef002601a43808f9f26261fd4456954d205206ac81596f3004612ec00581d9134647820d5c2990e0213ecb0840af8046002c28b80af023d04ee34184fb00020a64380802300ae456c10c8b5f22e61fec2f9890d094a1a7c370889705921eaa08fc0910002002c01183591d750246047809109fa2d7c28b802305de004c5de40af85de004c7a14091841a024404780af017e047c00090ef01e2008c7f0817d0be64c1401e927501f233b208fc08f012202bc05f90ef01e213f4233800105423f2c7f08cb30356047c09d41ab80022da47f286fb0b6102be048808f017e4b5424c802304f200cc2558001196602bc56d8fe4815f43bc07884fd2375024604780010106002c28b80911f1e3fe449293c5053e126480482110bf602bc15d94d48123023c04880bf21de03c427e80010192047c7f040c989fa596a048c0230956023c00080c921e602fc96a84990122085407740af8c62482c9f1409180024f147c0408f811e0244057411380163a7a047c08f004613ac038408f8122008c082803105de12ac14381ab041e032407885f3000212ecbf6810b022601bc07c803d009e4cf409a931d011e133426982a92f4a408c6638d1903a106ae0118031050e1bec10780c901e2582c01e90e481bf037c18f413b82fa17cc01182ef09560a1cb05954d007a22d493a883501f2042c08981d305ae10ccbc74107853a153c0ac81d681770a940ee40918a2e024405f8063020a083400080bb1d42008c1408517002603c42fa80010e0201a427e8b7317fa560445588b520ee20d40838ef719663f2c7f28161055e18fc0da824924ea05c40a69358820f145c011801301e21c0427e9581115641dc459890d17fa2dcc000905724061e9c0b881070bf627da05dc51700c601c428b8023002603c4000870109fa560445688871f0218c490b40918046024409d80bb0046024401882ef095613ac0058287203a12ec078806f2f123e6cb13803d177a06ac31881c7093607240e781ed1cde05342c881b683db00f4b668ef6839f2cac7e541c98f2a0a740a9854f037d071e011901d177a03c427590a715c6222c44490a9115e5764bc081c716563a720d5c02309d6313424d8e912d9a3ba45958599035604cc21383a5151e0c720e3c023050e0bbc735818f8552598209dc2a52f3e255205dc023012200c417784ab09d6002c143800119de3aec80e84bb129a03c40378f9b007a5b347898599035604cc213841f0639024601180c9017604ec0198279004612ec07885f50002153c0488e45031e22b44438191ac92485a048c023097603c40008be705de12ac0488adb044904ee05d80c9000203c470e85f50c6204ec722818f115a221c90b418faa8a5c14112413b804603c42fa84bb05de12ac14e85c9042a0892064d01d004502fe00580be81770644005c5170192005c0008fe30a2e008c0c7801301e202ec28b8023031e004c0788105038e1c0400585f50275002e28b8023031e004c07881c700021c04082800b00d2032460f924f0a8e053412b98071d8d071e0e481048017071c28b8023031e004c03480c9002e00d400090071a2a07b400541c7839e071c05dc0bb0002063c66885170046004c03480c9002e00d405781eda6e65c740ec8511267660020e7c1c7004604140e4924f0a8e073c00084fd164e3f820e7c0230002145c0c7801300d2088406441c98002063c28b80c9002e02bc011818f19a2145c0098069300e03220e3c5170046063c00980f0831f008c19780c909620a1c84797ed26a2013c026811326de0b5c226831c8177) (q (ReplayFast.packedGroup 6 0x4e3c0d780db0292084c00b8043002209ca021c0112c3a17c42c5817d0a0e0b5c16294611c0e15442a592850fe6001c021878f114e2c6c45b868501e5036e09b8177035e015c02680db011a0d6206dc04d155a0bac046801704da1e5407e813b02a6013401c84f10302151c0c280ef053a0cd410380db1026202c43b907707ae07149db4185abea01320c0d377009905de15e808d04a904de00b804d02ee0b04086827f049a04dc54282eb155a33ec0e94177801601349278547035e084cbfd814b808e06e209fd155002504c687b81c88233026428181188203005c13740df991e06ba026c04d002e12d419d404d809a01ee64780e6809b01342fc8100809b013403d810103aa037c25a92d506a612742f693e70b1640fa06fc1010a1a01ec0268e610b16037c72b410180f609ba04fc1a50dd901ee03d85f9013d01ee04f804d026214442fe81b90376127495f8885112251d42ad8503156a223c3f8888b102200fc03c8467064a41d483b854f0b7e54a49db908129fe529c09f94910b1206140c08237020202d40a1868500f620ec0f99296826306e42df86cd026206ba09fd3b721024c8c42f94a68263127428180fd2f96505c3f587e902ee221c83b889108f611e48409475095a189c2ec409f991e027a06fc49d06ca5dda04fc0df013e43bc10840df8426037c04f804d004a04c409f820f030e5aba09fc20305d607fc0054131893a141c233811f026204fc0e84131812e07fc0a58124813f013402b809f049e077cba8409f809a027c24e81ef0615037e1778210813f29d40d7404d809a36740268da5009a027c2fc81c8813f064402681310322013406f8dab1b8a43bc04f8d8281bf020c23381bf1b5e097c06f41bfa5aa126487780471afa456c70387f71112153cb1e93b90c4a45ac6c94191832206fc0eac4ed0a1a430a0dfc04d1a81064602681c88297041c175413f8286061c948925d24d50136026813f01cd0136026813f896e548206fc54f2c7a51842c5813e813f153cb0e404d809a09bc04f8013035e052406f854f25aa58f469684990c4a581409240dfa2b61fcc83b809f276e05c484082c30b52084204fd2d509320a1cab1404d809a12e471991551c0612dc04f95370a9e38c4bfd80471c59027e71684d3096e011c2a797fb1c62027c90b93b90c4a581470a409f910a41dc04f408992ae189432c81d4809b01341378013035e06e406f8089004a153c0a680af0526482c0df40df809e037c0dc8281029616640c8899284f3561410741919002221c25d8190823701e42c881732531037e0dc8089808e084c2a797fa809f004c0d7404d8112037c01882ef0a4a0a1c25d93c30236589c027804d05b6432418e40df85be02441b4863105d6485c44590a9203a0af4b68970504a902261778525001623e415284cd09a609e404489552952037a081c31902050da608380908263368c8c487f921521fcc23381570a9e58f40988b1a81bb0a4406e805a863f0bbc00981c883ff057417785250552115c0ff831f012a133426884d32ab652a48294235846a004a1b3c4e924390d96281846900f2218c34092f886c7203c99a435f86fa083a1adc2990015027e2ff87b7123e027c55540df8546037a1acc24d1546075a1abc12d02662544529435581e20b0209ec13d02a20aba18cc1730631056e0ad86b486a30b2c5759020869b1264be54345a5fe0d1c3aa950486871d4c40093fa8683164410741598d06591201bc3f1006d048e0ac812281970a6c065433f802e084204ec595013903961ad80e4867b166c2a2433ba0fa005a19ccc8f00150cde14c826e8667119c28480790d060cca17cc7d521ce1f5a082d231039103c608280f105f2019c13f433390d64ee2196d08106150cae183833f05d5040e081824e86530a6c82187fb0fee210440783891602266c068400d82aa4b54821931700190c9e87780e68647143400b432185ce27d218cc17d03ad006e0e48aa3041d0006000801a829f00040a7431780025a52159c00105650c46000886c861f000484d4309800224e2183c00113f50c1600096c68603000497342ff800256c217ec00118850bee0008c3e85f300045cf42f580023492179c00120910bc60008c4485db000469342eb80023f32171c00117d50b860008e5e85bf000472e42d78002342216ac0011a0d0b460008f728593000465b42c780023482162c0011a090b060008d4a857b000470642af800237e2156c0011a550a9e0008d1e852f00046344283800217da13fc0011b9509ce000903a84df00047f4426d80024112134c0011ee1099e00084a284cb0004253425d8002403a12bc00119ad09560008e5a849f00047b7424d80023722124c001204d091e000902c846700047af422f800240c2112c001208d0886000900a843300047a94217800232ea10ac0011e29083e0008ef8841b000473841fd80023c9a0f8c0011e5107b60008eea83bb000462041d780023c920e9c0011ae507460008f1c839f000478341c9800236820e3c001196906e60008fde835f00047a341ab80023a8a0cec0011fd505d60008cb8828f000481e413b800240e209bc0011b8504960008fa8823f000472941138002400a087c0011a1504360008d84820b00046d640f180022e8a077c0011f6103260008f90817f00046c840af80023e0a048c0011c3d) (ReplayFast.packedGroup 6 0x1fb43f9907702ce1a0c2848157035e08140e48213007e499c8a980fd02e20b0c02d8251037211a4060864f054608a41f68314818309442cc94610fee203c3f9815700f202bc8d880b106ad026e03d807500be019c0d7850902ae456c3f9907701824cb404d909081831fdc40787fb22a21ff414384af0d06055c01e8003000e45e407a80f901ae151c2d3914d2972189417f86b4813705c4341915b0fe60814143832f00be020c0b384af00f20b0c04d82170426038c0dc846928fa0d5c8ad87f7101e1fec8a882870d06055c03c80290162280411587dd01f20bfc05780d701aa169c10086b480f701d403d80c100cf00940e3817500cd0306143832f095e1a0c284815700be51840d782170fe61fdc102920120ee203c109820f01c606d40dc9179276e03e40b8812d28aa02c406083a301ae46e4254407b82ae27aca3087fd02ae254c07a87fb22a201e434187f326da01d42c886830a1201ec4f4864f05fe1ad42d189ad042501ee35486a713ae27bc1f381c90426083c0be945480eb1a0c0ab805f01060bac0b782a102d61e54aa487fb0fe61ff48a890770d6a189403d807508e6072203ac08301e2275c03a964a80f70bac3ca850922a627bc36c895313e203d43e2877b13ce43442d089e280bf01ec64780cb05d6031cbe1805f04dd031e647805f00f605dc094803f01a2031cab0909c81a304a40bb8c8f007e055c012909d05224af2065c0cb02ee04a401f909d20f25632065c15500be01ec0bb8509191e04a401f81bb01f6410c19a829b0ff61fcc3fb884110ee41dc3f6880f22a60b340bc80cb05ea0b1c99b878d01a1032eaf086470a8e28140654179895e086caf086470a8e19fc12880ca81f702cc063c21b0fde032202fc07b02ee323c094803f16a2017c01280b3abaa02ba02fc07b02ee1a0c0dd8129007e2d44a3087fb22a202cc15085090fe641dc8a980c70dae055416682cf0fee1fb4448887708ea0cd43ca83d501f61ad41eb875f069e18942208497251e21fc128889904ce017a063c0b32a9205da059cc8f02ee04a401f8b5100f602cc01295d505fd02ce0bb812902ae00fc5a881bb018e0d2443f887d113205dc094850900f651843f9907722a60b348c587f7101e1fb401f8b5108ea323c0dd8079004a071c0ba818b02f25754991805b016602bc13384692361031e64782eb02ee1424094807b28c21fcc83b918b02e21fdc40787ed0ff64544341803f16a212bc03c802508c6182499b878d0d6a18949478251050a016c07c95d5218249b411380af1642151c4d080c722ad03ee14f94610fee203c3f687fb10ee055c3ca833501a30f5c0bc80b301f603420bcd0cf05ee485203dc07b191e06e203dc12915d201ea0bbcc8f025505ce23380f482db5584918415f82ae3d4209bc60b025700040ce41298c16072408cd01d027d04061759043262e0caa06dc59102ae202c408880f20ea1fe446491fd2f8e021a05bc20905e5028e15e82df035a0b82040c40f05a1015612782252b8204ea026c3270015010e2898c2e80770b446148268805f039c86f820e8023192438e4001809a0044000860706cd000600b826f008600bc02680110102036c041816d0002026401d82eb0542020c00b82bf13ad00ee25780a30bfa144401d864f090e1354268918300aa4ed405b82310cfd036e0088afd0101028e009832f16250206021802f0022013411a8213041e41cc0e4402f805e0204005807d009a00e400885fd0026010c04c8055300e0bc4087976f016a050c2c881710145020619f802f809a2a7c008802f0bfa2a2c040402f809a00440218a9f095e036c01c955d2c6a544c48582eb068a155431e8795005e55a4057402f805e03ce23190f081b70abc12a8cfb023d010e00b826f01e6144400881970bfa16642f387bd28e6158cbb78185144e010c06d804d002e05e48dc84af01065f6c17f82bb0032055c4eb935d0912057c094855728920bac1a3823a81e70cfc06dc04d0022036c28885fd032e1664a39809f030a46142f385630f7a0386177812b095e46e469940db809a12bc08081190086013400880db0d9a01e411a93370f1a0bfc04387f30ff21ff483b88912152072401f9021231606e410981c702ea579c2c581570a6e1a1434390690b7617142a8849711c208f4a1540db81c20132040d8070015010e008804d1042002a008c177035e06e400b826f0022036c021808105320d7a040d32f039d00460dc81af008605440238503026e0042021c011009a5a0c008804d02e6004402680430102043c16a98068103047c021c043009a002c01c81908087020404c80db0086005c008804d001600e42788aad217e01544ba81f70d2a0ae4079928b22c6190a021c011009a010c16a811f021e601a021c043009a00d40058191808e140c0d281912b0a07720d2d58505e10646026807d2caa0042021c00b0022013427882170592010a0c2c5992f4d05de0089683009905ce14b8c67300e0af206dc04d00225a0c0d7801101b605dc0269683030a07440b983cc830b036c0088177009a5a0c0c0d32f041d05de06d8011009a05dcb4181b882fb05c49334177808e140c0a881378b32232c99640db809a0044b4180db0016164c02640db8022002c06d80f38eca1f7a06dc04d05de04acc034043896200d40408975090a07dc9c44011809a)))) (q (q (ReplayFast.packedGroup 6 0x1619a910b0399000e0d78007025600140018092800b023c00280890035023e002808903a60854046d39503a10226002800700020bbc292812b0a1200c42c980930d0600ec08d82f109760a1cb13806b8bf62a6201dc46708d20922003c00502060c5c0958509000e3b5c9358825104e201401d918b021900ee0028001025651dc2c9826902e608ca003c00502060c5c000812b000e075c9358825104e20140b4824d28ee164c1368173048d001e00280010be2164c107853d01cd00160d78005000e0004a3b8005035e00ec175812b00f2084c13796c5037100160358005035e01d604481c8800b00ec17581af0256024c00284af039202840dc4005825612c4002406b825612ec0024061820e03bc01fc58b08ce1a0c035403b835e0004595808f000f072404682128007000c00385090176000a013c02d0425000e2c886830a120d0c07a8003104e5eea000c025007e06bc00086990256009c175819b0126084a000c02705d600fc012800111f641dc03a907702560b2c0f1832c800304ac0008c290076066c049826c807f0264137801300c200fc0e4406181920094095909d10020b2c009802705d601840a780a5017e07b2064c025025642744008013004e0bac0ae931b029e02bc052c83d101a072412c92bb0246039a04cc02705d60094009812b185223ec83b810480d74e0c42b4027814a04ac01282cb0132009c0358ed701264c3c127406b804e02940958025059601ac0fe802d261e09b2035c027004a04ac165806b04264c3c10740278132029401280c904de13cc15a8027217e031c009812b0196200408240cb8256142403c888701ce119c90b88670c4a1a0436340c9818209a204cc0a5013209bc060c1612a7102660528093037604ac01282cb0002026408181b30641029601280c101920292047c08f025503260958acb063d03060578025014a004c61b802d018e030407340c78b16084a060c12b0306072205fc02d261e03ba052c12b004a0b2c0008099014a06bc0a6820f02c248f2052c0250b2204ac0d880a48177003c93240a582561a0c284830b0236001cac24005800a06bc0dc8093011e0bac0f185250d06027c10b80250142072405d80af020e0a740738acd04e217b454c40a182a61e5434180fd272a039c48595132bea18942a380af066a0a740ad408f829606e40a6809f02c202845958b2d011e0722050c1c702ea024c341850900020264173802506221bf40d8909d0b1a163c4008807073a203448685fb02b22ae455f865b0b4608e435789270e721f9a049c26f00d704ac284809f000a06bc03588a12a7207240b0803f04f101ae00281af00c202bc095809f037201ac0e492bb011f4e54073406b83720bac0d784f300020264a3b8031004a0c44049828f087242ec40391610bf60c0c128806a8113039c9ca81b880c3431c04f404589321664177852525461b143c685bd0bda0112002c0050c16002c016c0a10c1600942fe860b011e083c23180890142018430585fd0a9e029417590df09322c340a180b50b2204dc284846700f202fc0f480f901ae202c408880f102a218c44588c901ea1a0490b85bb0c4a1e34c20802c817f022430585fd0a9e02941758143016a164409b850908ce06ec2df807902e251a493587af1046209483a8827101e132c46280f501b21a242dd8743066a0a0c46d887b0c6d02960a180b502c6115c0f381eb02e203e489b40a18c160bbc09f8001011207240ce92311002221c87b92be81130224b418089013e028400084f1007221cc41090bf05d60c1c1468795033a1a0c257890b090a18942a386b5120242a41a085ba8143027c95d826e813f0014005408f88c6096a044c60b01cd009e0ae8027177d01eea2d820e80cf0a54012405f866e0092023c15725990116022867e800b323c0024045813e2a6482940058256001402f81af02920ba40dc400580020674002805f035d0036b688212800b001403d8047004a02bc5e292d4800b009403d850922b61fcc83b95710ff621dc02391eb0292019c175829b066a022408b800d01fe00140bd81c107a20f5c3b9839f10e206e40ba9081059a20e2002c07b22b6011c03382eb001a03fc19a829b0a121fcc83b95710ff621048f5808f276e028405282d7000a011416788612686082a044c1810371019e155915b0fe641dc04781c9122206e2023c06701ce0524047915b0fee0224023826f27e24b5409281c90932000c01e880f267203e496640899c0e084c13792d5011e456c3fb88890a121fcc83b909111224fc41618099093202fc32c86d701120bac18881c9015e0a1c55240898d06142404780831276022431283550ede032205fc499011e456c3fb88890a121fcc0a4932d112205c49f88525010602241aa82570226032424b85fb00660a042ad85e50f76589a044c089050e09ec05f4089839206e433f85fb0111023eb3d807b81ce019e03d80672582072203dc00100be00fc03d80c1018e052407e80cb011e097412c80dc819701ec0b68024818f000416882190a120d42060c06700be0b4c24c9507035d026e07e84ef26a61264169809b011d01ee02f806728c21fdc3f6807b09de06bc05780fd2f96126404dc3292f860baa03dc2d3069a06ba033c06704dd01d600082f3059642041394067825601d403d809b00ce017c04194610fee) (q (ReplayFast.packedGroup 6 0x6ec46787fd069500a62f88212803f04f40e480190a8e007c07380850ff242a410785912df216ec2f680190a8e344c3c686252c9607641448275305e076c1648372803f07240398513003e01dc09e8011006e01fc00c81bb08ea148c258855502ce02143fd87f30fee1fe48a8880f215200a417d82f103a207c417e81ed052203140fe947d21124a1c2c6858f0b4618a431787e7112e17ec1328ad08053072400c85470135007e03881c88023002c008801f029a0724039804b286201ba00fc1c900e6004400c800b0a8e13ac01482ed04ae0a6400f82a70bf606a4bb74029801600dc0e480730022293407380190962151c275806705d6017c014801f0c9e453c2688213006625ec02584eb0352048492382e523ce024c122901f045a0f840974029839201cc0088a4d01ce12c491c81c900e6069c03382eb0742293407380190066134423f8133025e00a4140901e802307244b080e7001600dc0a880190a8e344c31296390932019c17582b1006601cc03f804b002206240274037839201cc00b8a4d01ce006401b8309001612c401a807f009657d496795d723b6211c036806901da019201bc1c9002e01cc52680e7096200d400c94610fee203c3fc90a9008e00dc2a3809701374cd4a0a81c30799025e039804b2de6005c18482f103b25bb469a403780e600642a384eb2d4600dc1364047812e072400c8547008d025ea61807280df00642a3807309d6017c04587f7101e4cd4107406986de5fc2033c1c900d202bc033803300e6012c2758019075e06ec04b815302de026c0738a4d002e003426680a9162e42e48f397e100dd026e03984eb075e25848284079abea039a033c07309d60a340338079217e039a033c0670015026600f8212811b085c981406983920ebc0dd806900e613ac0fd807901ce600c85f407980e606ec23a8a4d09e6003203ac0732bae4c7407384f3149901a60e4807309d601a40a981fb075e05bc15b89d680d30ebc5bb828f0289003603980e70002011403a97c127220a341098a4d11420bac9fa96d127460034057404581ce153c022800b008f587410940458002011c022814d00d2021400540698d9a06a407385130b32461451687f71112485c31281b900165fbc0e480191782491cb259101085e15aa027c2810cf5011627581c9008e0024073804f029a1b34000854f01fa043c08f915b2c7a4b540b2961d0ff2189419880552152011444182ab02020492027c063035a09ba023c00101ce06740398017149a018c0e480fd272a45ec0b881a914be04ea006c8cd11921264420880f00d10006073800d00e600040a680470a9e00040a68a4d002e187c03c82e0808f153c05a92410b220724b8390d7101e12740ef88c9176a051a000c00103e2005c526808d03910036107804703920534366800d0a8e013c03cc591010a24f4a4687f703860d8a027c0e7008e07240398a4d0c3e002a023c0e7302606e201dd1e107e65c7201bc69904210006000820c8057000401540238002008a00cc07900e60264006c03700e613ac009801902de01e4073807309d600ec00c8135006e004c0258a4d008e059c00681af010a1fe485496d1015e084c158809e801b01cc2758071003204d401b803b2ba61fe4854801302ce013c039804b2d0e0032023c03b0c4a58f201dc0370015006601b800b00e200dc03984eb00320bac1808295013600ec0fd82b70a9e2a9a01dc09b00e6293438380ae803301e4073807309d6004c0d7807309d6004c01d8071009609843fb87f9101e42a410792d52da2126410981a902421664c04812f003202c41d0804723ce4dc201dc09b00ae00ea027c07309d6013a038c07100e5027e0d481210b3207d4b788011026500de04b80af00e613ac01b802480d3476c1288122806f00c403984eb0026026c52680ad09e64c7401b88a105d6025c0d78439066a027c9c882130a9e4e8c0348b40813f01cc04d8a4d09d6004c30f409b80f2039a04cc017149a039a04bd73300e5024e13e81f5269208a2047c14506b60b7a044c2bd0be2095203cd4b9006a493c8a684b1090a234c26684d3096201cc2758a930c4a01e4005807309d6021c3fd802504de4544844819c80df012c275842d23ce01ba03cc523006a52a4aca4073800206aa038c4eb0049018600b84eb039206ec0208009272a08bc04d82e0807f07c400481d0807702d42c881430a9e518407b815f0fe61fdc3fc9075101e42a405e91fa805b1a0c0ce402781fa035a00dc4ed1381003e2cb878309cd00066478000800f19d42aa824300e60a2a001c60908c60be2000c09f0002009c0014001800e000400189c500364c640ae82eb001e153c19a820f030e049c0a0401b8002001c95b80e6800f001c137400f800e02bc863826e800f000400182ef0a4a04ac03c8683000e003c00d803b05d60aa40b18457005a00fc077807126da153c4428479242e1264312867f0c120334b35403f805a031c00d812b0a9e0cca016c02d000500ee001802d0036003c095850900f2018200dc00300362084073401b800e000c095802d062e084c07a88270342083a007c0012c6a039c095850900061a0c2ae82eb0f2a0c1c0038079001e164443188c52141003e00180010aba0bac04b812b0a1201e401f802d03ad001e0008003007621ccb1a8307015e0bac3ca84c5001e) (ReplayFast.packedGroup 6 0x13fc24e95271126221c85380ae80ab084c027c04f00cd00fe00f8003007d013e00f804580120bbc2928708806f0d749ab400d8002002a001cc8f006e000c00680450371011e073817f148d011600f801700c2020201bc01f191e000c004800d05de149401b8513035216642fd93e51816530c3d9806b0dda158c05190530102017c0d68147008654ac0734043803e13ac5748022806f323c00181af006e003419c4037991e084c00f915b0ff242a40a880370086145416e8921191e000c004800d05de149476e920905d61e3472387a70f7201141ae81a317090116647915b2c3a151c3f988a70012011427f81b8808b007c2f8858b191e17442ad833d01c2011201bc01f0086145416e8921191e000c00482ef0a4a0034275802305be09a4136827300ee456cb0e858b08d2010427f87f30a8e22444318681124646b432c8669095a125c01b80e70ab60d7419e80e08087323c001805f003e323c001800d008606b40d74043991e0672001c01f05de1494007819301e6034c001842b014d00de00f84bd1709002600f810f00122b24156400d991e00dc00684af217e2cb40349351062626e2006c01f05de14940218059001a0b748bd870d034e50ea006c01f105a323c006810f00120ab2006c01f00b2010c02385fb191e00dc1778525219248dc00682d920a60dcc0c7804f0cfe5964583922c809f17ec2be947a801b007c021882d05de323c292831d20a6069c00691d2808f007c4168c8f006e0bbc292804700d2010c02c90c90faa1f5c3bd805500da0034027406d803e0b743dc91b280d3007c4168c8f05de149401c84f126ba019c28a830c80cf007c032c19d001206e202fc0b7003d016600f882d191e02ac00680e48087007c4168c8f00a2010c8e7800d899a003202ac01f2d0231240cc405393c201644ea404d8396277a023c7170e425ce4619982e8087007c02881a3015100f6021801e8047323c0e4400f991e003a010d46b2489003e039800f0a4a0bbc1b08023033e144c2048a90801f014c0cf86032ede144c01e819f0c065dbc2898053001e15d4a91400f801e094c04e804d0042067c301976f00aa13440238001169e0eaa02ac6030b0e04440078253013a01340cf976f0a264a4cacb87b328322e1411f824b0cf6039c8918062801f02740cf86032ede144c03f84af0b0e01540678597001e4a4a02ac111095e02740cf86032ede144c26889f72b2e1ecca0c8b85237208fc125867a80a7067c301976f0a26548c0cf86030bca1eecbb7941900a6503a026c19f0c065dbc28996772a46015439e842f009a179202ac603033e5dbca6d8513186100866478020809b15d42934021809a00840cf86032ede0b24289803d8ade548a010caf104a6008486380468043094c023930d281e00f4010804d0ab607ec301805f01ce01540e4405f833e166460581332c4244b202ac00b0d3201ec3f987f711221fb444481b9093a5a7c9728494809b094ca078603033e17943dd80232af659da011c02306ed011e03180e6805f055c187402b80be023a011cc8f0591007607e91f08027004c287801e8027006400e8013004617c401540138032004c00e85150052084200ec0730a2a007408481c90026006426684f50016084c137819d037220b42c5868308d20104107875302860784449929111f623142e294fd0932127407390bf10e60a341758795008d007600980190bda01dc041821300e609bc2c58515033a06e4a3e84690fe6462400e80f300064cdc231802f0099011e2dd8b010d6900be3bd8f5b06365754bcc401d80ee086c02f822104ba5d7c1204013803a009400e802f00260724000801909ea002c0dc8b4f05d60a5404387f31122011c057800725b6039a023c7ef0c92039c2e69747095900be00c983f0425001e25795e10c8e001c33f402980aa17c4040401d803a06e407380010016136c266948f0052072424e84db099a5aac93e8304803b01cc19185ed003a043c156973908c6002200ec9cd0c8e000400580af09b61334a47830725460a3404587fb10ee00743c682eb00320cd41eb84330426136c266948f060e4a8c146808b0ff242a400e878d00e60c8c00c85ed0be2578c04085470916005408e40198a26142c0394001800206bc00f803725760064073802f093246340984001806e4aec0dd8000806f007c27992bb105a00da00cd2bb008e006426d9602809f3d6c3e1842f23a5011e02382ea801b00340404047938a13cc01bc00d035d006601b82eb003e22840e489c5056a005c279807d0182546431280470a26139ca1b8018808f1f44073800d062e3b5c185824f02861ebc2a78041093a06dc2e29282803318942c480e7001a006201bd689003d00ce0a6854f2da223243f6880f004d00a627580728033006476b402784b203f49df8026803f323c039401982860632008c06705d607240398019009601fc00888a100ea29340b080e709621554afa962f234e476c13a81f90216030c0324011806e0724039804b09d6006400f80110352166409080290066011c17291e70496013c2fd93e524be15b433d404f8a722a72023c5990352144c02596570ad500ce275851300962ebc2b5965723cd00a62bc856f27c900460058011039201cc2758025039200642a382b30131007e005813d039200642a3801f062e00cc01485b68067))) (q (q (ReplayFast.packedGroup 5 0x323c01b80e70012323cafa805f035d0026647826f191e00dc073800909e2019c02a84af2e3a4784a8990d1007602e2004cc8f002203f400d8c8f002200b4004805b008206e2004cc8f001200dc07387eb073a06742788039004a12bcaf58486805b00440128259015d00ae07e80108037323c01b8078801300ac004803704de00941498079015d0026015828d001213b483790cb012a00b4031801b052653340b18f7f1e624e547c0401b80560a34837802d00c613b404a90cb00123e1c7ed8ba502c63d2c00d80331fd900ae647802a80d3004415e404d801e00644e1804d13bd015e02b8114804712c401140358976008a018c035004500b60188022801b00340114005800a00b2003c119000d0186030802480cf005c02c405fa576017a032c5870cfe0e5433a857f01d6419a031cc8f00490136028804c80c32bac15e403d806e039a001c0030079001e00180068057000c015405f80061da202cc0030421007e10f801e80ab262400f405198f6007a027c741003d013600191ca8097530c00f404581d2007a021d553003d00fec02801e806f007c0018062805b42e400f402580060092006c04b003d001600f8003162e479c002400983ca007a002c67b162e45d2001c00d0c16007c0068009003e003400180052ada02ba002c02d04dd000e0168037000609bc00297c32bc20bac2a3833501b6050201bc00d064e0012016c02d08d206e2016c02d001a00140598326805b001414f802d00ee021c3f9975f033900b6006800f0425003606f8c8f001a000e001820e801b001409c80850fe641d4016803f2732007c2758023000a04e4042800d191e03bc07e80b50276007c3fb880f0fda1fcc002807709d6008c2348041006d00fe016800d191e00fc021804501cd010e00280430275011600f84eb0046001409c80850fee203c0ca95f2807f001409c80850fe641d49cc4037a362016a016cc8f00cd00a64f3804d1385003600f85f900890026177821c800b323c00682ef0a4a002c004800511f20a942ae84cd003e0394b6484631372501413b929e800b000c107800d00160024014955d05d609bc0078003005a48cc09a83170f2a02bc05a8004805b003400580090052557413780e705d6041c05740298012003c00f8015239e00e400184eb004609bc3e88213041e02bc0dc80e7093a00b4b934009803e0154027800905de149401b963504d6039c3e8805f010200fc2c58029005a231455e979f05d500de137801f006e0192016c467005a5a6201bc01f00aa013c00482ef0a4a000c275802305ba45ec8e780ab006e01441b9983508620c74378866f0cb219c448580e70372) (ReplayFast.packedGroup 4 0x2c010803b011203f40a68ed92511008602c8001003601742a782550b16002c5a78307004a1e34010811e804b0164000801700362d3c183860904aa0b84282805d0a9e002c111872904c6540408f84990082491494195092739006e073800b15d204ec96a84992c7a18942a7805928c21fe48548157002e162caf193e70f1a17b411181db0e56006a005c059002e00040088129006a319c127806902ae0184043858b0fee1fe444490a90016039c2a792171096012c31285ed0446076c00dc26300c9002e277801a8013323c004800100160064014400b991e0024000802704aa0124171800b004a10e417587a1002206f40488033008d009e0058c8f0022456c3fb880f0fda002401b802508720bac018961d004e06f40774031991e00242a3854f00610026647800900320162004cc8f001200a402c4037829a002a014c00b191e00440128439037610cc01f85fb004600bc0b3802900ae00dc1c789d513b65d044f6400b991e00e4005404b8f1a1e8418385ba801700b4005403981be00e40078058807310cc094800f169e182418387d7010a1e343fc8007215200e4af1854f01cd001e3f78006808b00b415e403b80020af201cc24715d204ea01bc045072a015a018d5e101cd00b600080088047012c001401b8062191c01184868013)) (q (ReplayFast.packedGroup 3 0x3e40278373095e0e44029400b81fa0524000800f010600160118167000d000e0418001001e005c001802f02ce001c2fd89e713da03f400240078012277c000803f001e01344e1845500ad00160418001001e000c01785bf05060d2c46d87f71256203c11c40018012016400d95e10a8e191c277800b0002001c0dd80fd029a00141718049011205fc95888c6800b002402c800b000e005c00d84af0c8e13bc2438015003a004c002400780b2006c32384ef2bc215542ab85470042055c04287f92152001c633824f011a162c02586c2800f0164003801a8043016400d80070075006e00480590002006c02e854f04aa) (ReplayFast.packedGroup 2 0x323c000800f00060044003802d029a0012003c02b0007000c000800f0089000e000800f0106000c006801100c2055c04587f320ea007c02140038012020c000800f003200fc001803d0016319c14b815728c2008c3f9816720ea277c003801f00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44180 : (runProg 6 (evenMask 217) (s44180,get4 s44180 0) p44180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h38 h46 h52 h72 h74 h85 h99 h108 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s44180 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z7650,(R u1 Z8 1)⟩,⟨Z892,(R (R Z4788 u8 8) u72 72),Z892,Z892⟩,⟨Z1548,Z6106,Z1548,Z1548⟩,⟨Z2470,Z6932,Z2470,Z2470⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1031 116),Z4937,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1758,Z6353,Z1758,Z1758⟩,⟨Z2700,(R Z7073 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z579 10),Z3814,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1219,Z5283,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6563,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2875,Z7332,Z2875,Z2875⟩⟩,⟨⟨Z735,(R (R Z4028 u8 8) u72 72),Z735,Z735⟩,⟨(R u27 Z1401 27),Z5970,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6782,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u121 Z3138 121),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7702 u99 99),(R u65 Z25 65)⟩,⟨Z924,(R (R Z4811 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1584 91),Z6138,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6954,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3663,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1115,Z5089,Z1115,Z1115⟩,⟨Z1831,(R (R Z6406 u21 21) u85 85),Z1831,Z1831⟩,⟨Z2758,(R (R (R Z7098 u21 21) u85 85) u99 99),Z2758,Z2758⟩⟩,⟨⟨Z643,Z3845,Z643,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5432,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6617,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),(R Z7367 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z760,Z4327,Z760,Z760⟩,⟨Z1476,Z5998,Z1476,Z1476⟩,⟨(R u46 Z2330 46),(R (R Z6810 u21 21) u85 85),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u128 Z3199 128),Z7523,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R Z7789 u99 99),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R Z4842 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1631 u64 64),Z6262,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2573,Z6980,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z450 65),Z3722,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5113,Z1147,Z1147⟩,⟨(R u37 Z1880 37),(R (R Z6438 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2799,Z7134,Z2799,Z2799⟩⟩,⟨⟨(R u10 Z677 10),Z3877,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1355,Z5599,Z1355,Z1355⟩,⟨(R u121 Z2106 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z783,(R Z4716 u120 120),Z783,Z783⟩,⟨Z1509,Z6040,Z1509,Z1509⟩,⟨Z2383,Z6846,Z2383,Z2383⟩,⟨Z3257,(R (R Z7570 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3572,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1011 u52 52),(R (R Z4874 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1651 128),Z6312,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R Z2618 u52 52),Z7028,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3774,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1194,(R Z5175 u124 124),Z1194,Z1194⟩,⟨(R u101 Z1899 101),Z6484,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,Z7305,Z2827,Z2827⟩⟩,⟨⟨Z705,(R (R Z3992 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1383 91),(R (R Z5811 u120 120) u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),Z6740,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7448,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4758 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1531,Z6063,Z1531,Z1531⟩,⟨Z2429,(R Z6892 u99 99),Z2429,Z2429⟩,⟨Z3327,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7658 u99 99),(R u1 Z12 1)⟩,⟨Z901,(R (R Z4799 u8 8) u72 72),Z901,Z901⟩,⟨Z1553,Z6116,Z1553,Z1553⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6936,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3635,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1035 116),Z5028,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1762,Z6358,Z1762,Z1762⟩,⟨(R u37 Z2712 37),Z7080,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u108 Z598 108),Z3820,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1225 u8 8),Z5318,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1974 37),(R Z6571 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7338,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z742,(R (R (R Z4036 u8 8) u72 72) u120 120),Z742,Z742⟩,⟨Z1420,(R (R Z5977 u21 21) u85 85),Z1420,Z1420⟩,⟨Z2276,Z6790,Z2276,Z2276⟩,⟨(R u121 Z3149 121),(R (R Z7499 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7736 u99 99),(R u65 Z31 65)⟩,⟨Z931,(R (R (R Z4822 u8 8) u72 72) u120 120),Z931,Z931⟩,⟨(R u91 Z1591 91),Z6158,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,(R (R Z6960 u21 21) u85 85),Z2548,Z2548⟩⟩,⟨⟨(R Z348 u72 72),Z3670,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1135,Z5095,Z1135,Z1135⟩,⟨(R u108 Z1855 108),(R (R Z6411 u21 21) u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2766,(R (R Z7105 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨Z650,Z3859,Z650,Z650⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5469 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2060 u72 72) u120 120),Z6622,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2940 121),Z7375,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z765,Z4364,Z765,Z765⟩,⟨(R Z1495 u85 85),Z6012,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2336 46),Z6819,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R Z3233 u64 64),(R Z7531 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7815,(R u1 Z104 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1636 128),Z6282,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2580 116),(R Z6992 u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3745,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1157,(R Z5134 u120 120),Z1157,Z1157⟩,⟨(R u37 Z1885 37),(R (R Z6442 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2803 u120 120),(R Z7142 u99 99),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u10 Z682 10),Z3882,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1363 27),(R Z5677 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2122 46),(R Z6722 u99 99),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨Z2972,(R (R Z7418 u21 21) u85 85),Z2972,Z2972⟩⟩,⟨⟨Z793,(R (R Z4737 u8 8) u72 72),Z793,Z793⟩,⟨Z1513,Z6044,Z1513,Z1513⟩,⟨Z2394,Z6858,Z2394,Z2394⟩,⟨(R u128 Z3300 128),(R (R Z7578 u21 21) u85 85),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z181,Z3579,Z181,Z181⟩,⟨(R Z1015 u52 52),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6320,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),Z7056,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1198 u85 85),Z5181,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1932 101),(R Z6498 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2849,(R Z7311 u99 99),Z2849,Z2849⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z4000 u8 8) u72 72),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u91 Z1388 91),(R Z5815 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u99 99),Z6765,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7456 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4762 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1536,Z6069,Z1536,Z1536⟩,⟨Z2433,Z6899,Z2433,Z2433⟩,⟨Z3351,(R (R Z7609 u21 21) u85 85),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,Z7679,(R u1 Z17 1)⟩,⟨(R Z909 u2 2),(R (R Z4803 u8 8) u72 72),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u27 Z1560 27),Z6126,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2497 57),Z6943,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z295 u72 72),Z3642,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1107,(R Z5069 u120 120),Z1107,Z1107⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨(R u101 Z2732 101),(R Z7086 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3829,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1232,(R Z5348 u120 120),Z1232,Z1232⟩,⟨(R u101 Z1998 101),(R Z6584 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2925 57),(R Z7344 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z751,(R (R (R Z4040 u8 8) u72 72) u124 124),Z751,Z751⟩,⟨(R u91 Z1425 91),Z5982,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6798,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u46 Z3168 46),Z7504,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3470,Z7746,(R u65 Z62 65)⟩,⟨Z935,(R (R Z4829 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1598 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,(R (R Z6966 u21 21) u85 85),Z2560,Z2560⟩⟩,⟨⟨Z406,Z3692,Z406,Z406⟩,⟨Z1139,(R Z5099 u124 124),Z1139,Z1139⟩,⟨(R u108 Z1859 108),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2776 u38 38),Z7115,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z669,Z3863,Z669,Z669⟩,⟨Z1307,(R Z5490 u120 120),Z1307,Z1307⟩,⟨Z2064,Z6701,Z2064,Z2064⟩,⟨(R u121 Z2944 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z771,(R Z4460 u124 124),Z771,Z771⟩,⟨Z1501,Z6024,Z1501,Z1501⟩,⟨(R u46 Z2345 46),Z6826,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u128 Z3239 128),Z7541,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,(R (R Z4861 u8 8) u72 72),Z989,Z989⟩,⟨Z1643,Z6294,Z1643,Z1643⟩,⟨Z2584,Z6999,Z2584,Z2584⟩⟩,⟨⟨(R u10 Z475 10),Z3750,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1170 u21 21),Z5150,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1891 101),(R Z6460 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2808,Z7150,Z2808,Z2808⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z3976 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1371 27),(R Z5705 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R u10 Z2136 10) 46),Z6729,(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,⟨(R u121 Z2980 121),(R Z7425 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,(R (R Z6052 u21 21) u85 85),Z1521,Z1521⟩,⟨Z2403,Z6876,Z2403,Z2403⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R Z7585 u21 21) u85 85),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨Z191,Z3593,Z191,Z191⟩,⟨Z1021,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6340,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2683 116),Z7060,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1202,(R (R Z5187 u120 120) u124 124),Z1202,Z1202⟩,⟨(R u101 Z1938 101),Z6538,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2854 u120 120),(R (R Z7320 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z724,(R (R Z4008 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1392 91),(R (R Z5869 u120 120) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2254 108),(R Z6770 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3110 57),Z7465,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4767 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1540,Z6081,Z1540,Z1540⟩,⟨(R u46 Z2439 46),Z6920,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3359,(R (R Z7630 u21 21) u85 85),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,Z7694,(R u65 Z21 65)⟩,⟨Z920,(R (R Z4807 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1570 27),(R Z6133 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2511,Z6948,Z2511,Z2511⟩⟩,⟨⟨Z300,Z3654,Z300,Z300⟩,⟨Z1111,(R Z5084 u120 120),Z1111,Z1111⟩,⟨Z1818,Z6394,Z1818,Z1818⟩,⟨Z2753,Z7093,Z2753,Z2753⟩⟩,⟨⟨Z621,Z3835,Z621,Z621⟩,⟨(R (R Z1250 u72 72) u120 120),Z5385,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2028,(R Z6595 u99 99),Z2028,Z2028⟩,⟨(R u121 Z2931 121),Z7359,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z755,Z4152,Z755,Z755⟩,⟨Z1447,Z5992,Z1447,Z1447⟩,⟨(R u101 Z2317 101),(R (R Z6806 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u128 Z3186 128),Z7512,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3483,(R Z7771 u99 99),(R u65 Z68 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,(R Z6257 u99 99),Z1620,Z1620⟩,⟨(R Z2565 u52 52),(R Z6973 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3716,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1143 u85 85),Z5108,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1863 116),(R (R Z6419 u21 21) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2784,Z7123,Z2784,Z2784⟩⟩,⟨⟨Z673,Z3873,Z673,Z673⟩,⟨Z1329,(R Z5556 u124 124),Z1329,Z1329⟩,⟨(R u121 Z2093 121),Z6713,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7406,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z775,Z4568,Z775,Z775⟩,⟨Z1505,Z6032,Z1505,Z1505⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6839 u99 99),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u128 Z3246 128),Z7564,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z161,Z3550,Z161,Z161⟩,⟨Z1001,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1001,Z1001⟩,⟨(R u128 Z1647 128),(R (R Z6298 u21 21) u85 85),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2594,(R Z7007 u99 99),Z2594,Z2594⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3757,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1182,Z5163,Z1182,Z1182⟩,⟨(R u101 Z1895 101),Z6473,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2815,Z7296,Z2815,Z2815⟩⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R (R Z3985 u8 8) u72 72),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1379 91),(R Z5714 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2168 u74 74) u110 110),Z6736,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7432,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z809,(R (R Z4754 u8 8) u72 72),Z809,Z809⟩,⟨Z1527,Z6056,Z1527,Z1527⟩,⟨Z2414,(R (R Z6888 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3317,(R (R Z7592 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3604,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R (R (R (R Z4898 u8 8) u72 72) u120 120) u124 124),Z1027,Z1027⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z6349 u21 21) u85 85),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7068,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z565,Z3809,Z565,Z565⟩,⟨Z1208,(R Z5191 u124 124),Z1208,Z1208⟩,⟨(R u37 Z1960 37),Z6552,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2858,(R (R Z7324 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z731,(R (R Z4020 u8 8) u72 72),Z731,Z731⟩,⟨(R u27 Z1397 27),Z5956,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6777,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3123 57),Z7486,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4777 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1544,Z6090,Z1544,Z1544⟩,⟨(R u108 Z2466 108),Z6924,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3376,(R Z7643 u99 99),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R Z7652 u99 99),(R u1 Z9 1)⟩,⟨Z894,(R (R Z4789 u8 8) u72 72),Z894,Z894⟩,⟨Z1549,Z6110,Z1549,Z1549⟩,⟨(R u128 Z2471 128),(R (R Z6933 u21 21) u85 85),(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1032,(R Z4975 u120 120),Z1032,Z1032⟩,⟨Z1759,Z6354,Z1759,Z1759⟩,⟨(R u37 Z2703 37),Z7074,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z582,Z3816,Z582,Z582⟩,⟨(R Z1222 u8 8),Z5305,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z6564,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7333,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z737,(R (R Z4032 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1402 27),Z5972,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R Z6784 u99 99),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u121 Z3142 121),(R (R Z7493 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R Z7703 u99 99),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4812 u8 8) u72 72),Z926,Z926⟩,⟨(R u91 Z1585 91),Z6139,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6956,Z2537,Z2537⟩⟩,⟨⟨(R Z323 u8 8),Z3665,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1132,Z5090,Z1132,Z1132⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6408 u21 21) u85 85),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2760,(R (R Z7099 u21 21) u85 85),Z2760,Z2760⟩⟩,⟨⟨Z645,Z3848,Z645,Z645⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5441,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6618,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),(R Z7368 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z761,Z4348,Z761,Z761⟩,⟨Z1483,Z5999,Z1483,Z1483⟩,⟨(R u46 Z2332 46),(R (R Z6813 u21 21) u85 85),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3202,Z7526,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R Z7794 u99 99),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u64 64),Z6263,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2577,Z6982,Z2577,Z2577⟩⟩,⟨⟨(R Z455 u74 74),Z3724,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1148,Z5120,Z1148,Z1148⟩,⟨(R u37 Z1881 37),(R (R Z6439 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2800 u120 120),Z7135,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z3879,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R Z1356 u74 74),(R Z5613 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u121 Z2109 121),Z6719,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2953 57),(R (R Z7413 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,(R (R Z4733 u8 8) u72 72),Z784,Z784⟩,⟨Z1510,Z6041,Z1510,Z1510⟩,⟨Z2388,(R Z6848 u99 99),Z2388,Z2388⟩,⟨Z3263,(R (R Z7573 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3575,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1012 u52 52),(R (R Z4876 u8 8) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1652 128),(R Z6314 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R Z2619 u52 52),Z7029,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3775,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1195 u85 85),Z5177,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z6488,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R (R Z7307 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z711,(R (R Z3994 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1384 91),(R Z5812 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2197 108),Z6743,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7450,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4759 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1533,Z6064,Z1533,Z1533⟩,⟨Z2430,Z6893,Z2430,Z2430⟩,⟨Z3337,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3412,Z7662,(R u1 Z13 1)⟩,⟨(R Z904 u2 2),(R (R Z4800 u8 8) u72 72),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u27 Z1554 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 Z2481 128),(R Z6937 u99 99),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3637,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1036,Z5058,Z1036,Z1036⟩,⟨Z1763,Z6364,Z1763,Z1763⟩,⟨(R u37 Z2714 37),(R (R Z7082 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z600 108),Z3823,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1227 u8 8),Z5331,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1986 101),(R Z6572 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2915 57),Z7340,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z744,(R (R (R Z4037 u8 8) u72 72) u124 124),Z744,Z744⟩,⟨(R u91 Z1421 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6793 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3155,Z7501,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7739 u99 99),(R u65 Z32 65)⟩,⟨Z932,(R (R Z4826 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1592 91),Z6160,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,(R (R Z6961 u21 21) u85 85),Z2551,Z2551⟩⟩,⟨⟨(R Z349 u72 72),Z3689,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1136,Z5096,Z1136,Z1136⟩,⟨(R u116 Z1856 116),(R (R Z6412 u21 21) u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2768,Z7108,Z2768,Z2768⟩⟩,⟨⟨Z665,Z3860,Z665,Z665⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5476,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2061 u72 72) u120 120),Z6624,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u121 Z2941 121),Z7389,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z766,Z4374,Z766,Z766⟩,⟨Z1496,Z6018,Z1496,Z1496⟩,⟨(R u46 Z2339 46),(R Z6820 u99 99),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R Z3234 u64 64),(R Z7534 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,Z7846,(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,Z6284,Z1640,Z1640⟩,⟨(R u116 Z2581 116),Z6993,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3746,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1158,(R Z5135 u124 124),Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z6454,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2805 u120 120),(R Z7143 u99 99),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u10 Z683 10),Z3883,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1364 27),Z5678,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R u10 Z2124 10) 46),Z6723,(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,⟨(R u121 Z2977 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z796,(R (R Z4738 u8 8) u72 72),Z796,Z796⟩,⟨Z1514,Z6046,Z1514,Z1514⟩,⟨Z2395,Z6860,Z2395,Z2395⟩,⟨(R u128 Z3306 128),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3583,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1016,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6330,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u99 99),Z7057,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u91 Z548 91),Z3784,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1199,Z5182,Z1199,Z1199⟩,⟨(R u101 Z1934 101),(R Z6500 u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2850,Z7312,Z2850,Z2850⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4002 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1389 91),Z5816,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R (R Z6766 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7458 u99 99),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1537,Z6070,Z1537,Z1537⟩,⟨Z2434,Z6917,Z2434,Z2434⟩,⟨Z3352,(R (R Z7610 u21 21) u85 85),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3418,Z7680,(R (R u1 Z18 1) u2 2)⟩,⟨Z910,(R (R Z4804 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1564 27),Z6128,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),Z6944,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z296 u72 72),Z3644,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1108,Z5072,Z1108,Z1108⟩,⟨Z1788,Z6372,Z1788,Z1788⟩,⟨(R u101 Z2734 101),Z7087,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3830,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1238,Z5354,Z1238,Z1238⟩,⟨(R u101 Z1999 101),(R Z6590 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),(R Z7353 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z752,(R (R Z4044 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1426 91),Z5984,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z6801,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3175 46),Z7507,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,Z7760,(R u65 Z64 65)⟩,⟨Z936,(R (R Z4831 u8 8) u72 72),Z936,Z936⟩,⟨Z1606,Z6250,Z1606,Z1606⟩,⟨Z2561,(R (R Z6968 u21 21) u85 85),Z2561,Z2561⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3694,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1140,Z5100,Z1140,Z1140⟩,⟨(R u116 Z1860 116),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2777 u38 38),Z7116,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z670,Z3864,Z670,Z670⟩,⟨(R u10 Z1321 10),Z5508,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u57 Z2067 57),Z6702,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z7399,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z772,Z4512,Z772,Z772⟩,⟨Z1502,Z6029,Z1502,Z1502⟩,⟨(R u46 Z2348 46),Z6827,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u128 Z3240 128),Z7543,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z4862 u8 8) u72 72),Z992,Z992⟩,⟨Z1644,Z6295,Z1644,Z1644⟩,⟨Z2586,(R Z7001 u99 99),Z2586,Z2586⟩⟩,⟨⟨(R u10 Z478 10),Z3752,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1174 u21 21),Z5159,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1892 101),Z6461,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2810,Z7164,Z2810,Z2810⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z3979 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1372 27),Z5707,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u10 Z2137 10),Z6732,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2981 121),Z7426,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4751 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1524,Z6053,Z1524,Z1524⟩,⟨Z2404,Z6881,Z2404,Z2404⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7586 u21 21) u85 85),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3596,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u116 Z1022 116),(R (R Z4892 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6341,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2689 116),Z7063,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3791,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1203,(R Z5188 u120 120),Z1203,Z1203⟩,⟨(R u101 Z1941 101),Z6540,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2855 u120 120),(R (R Z7321 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z726,(R (R Z4009 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1393 91),(R Z5871 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2256 108),Z6771,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z7466,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4769 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1541,Z6082,Z1541,Z1541⟩,⟨Z2444,Z6921,Z2444,Z2444⟩,⟨Z3372,(R Z7634 u99 99),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7695,(R u65 Z22 65)⟩,⟨Z921,(R (R Z4808 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1571 27),(R Z6134 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z6949,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z317,Z3656,Z317,Z317⟩,⟨Z1112,Z5086,Z1112,Z1112⟩,⟨Z1819,(R (R Z6402 u21 21) u85 85),Z1819,Z1819⟩,⟨Z2754,(R (R Z7095 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z631,Z3837,Z631,Z631⟩,⟨(R (R Z1251 u72 72) u120 120),Z5388,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2032 u38 38),(R Z6596 u99 99),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2932 121),Z7360,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z757,Z4196,Z757,Z757⟩,⟨(R Z1469 u21 21),(R Z5994 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2320 101),(R (R Z6807 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u128 Z3188 128),Z7519,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3486,(R Z7773 u99 99),(R u65 Z71 65)⟩,⟨(R u27 Z951 27),(R (R Z4836 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1628 u64 64),(R Z6258 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2568 116),Z6974,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3718,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1144 u85 85),Z5109,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6420 u21 21) u85 85),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2788,(R Z7128 u99 99),Z2788,Z2788⟩⟩,⟨⟨Z674,Z3874,Z674,Z674⟩,⟨Z1344,(R Z5568 u120 120),Z1344,Z1344⟩,⟨(R u121 Z2096 121),Z6715,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7408,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,(R Z4573 u120 120),Z777,Z777⟩,⟨Z1506,Z6037,Z1506,Z1506⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6840,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u128 Z3247 128),(R (R Z7567 u21 21) u85 85),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3551,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1003,(R (R Z4866 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u128 Z1648 128),(R (R Z6299 u21 21) u85 85),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2606,Z7011,Z2606,Z2606⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3760,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1183,Z5165,Z1183,Z1183⟩,⟨(R u101 Z1896 101),Z6475,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2819,(R Z7298 u99 99),Z2819,Z2819⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z3986 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1380 91),(R (R Z5783 u120 120) u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,Z6737,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7435 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z815,(R (R Z4755 u8 8) u72 72),Z815,Z815⟩,⟨Z1528,Z6058,Z1528,Z1528⟩,⟨Z2418,Z6889,Z2418,Z2418⟩,⟨Z3319,(R (R Z7594 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1028 116),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z6350 u21 21) u85 85),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7069 u21 21) u85 85),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u10 Z567 10),Z3810,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1210,Z5192,Z1210,Z1210⟩,⟨(R u37 Z1961 37),Z6558,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2862,(R (R Z7327 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z732,(R (R Z4022 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1398 27),Z5958,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),Z6779,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),(R (R Z7489 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z883,(R (R Z4783 u8 8) u72 72),Z883,Z883⟩,⟨Z1545,Z6092,Z1545,Z1545⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6927,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3378,Z7644,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R Z7655 u99 99),(R u1 Z10 1)⟩,⟨Z896,(R (R Z4792 u8 8) u72 72),Z896,Z896⟩,⟨Z1551,Z6112,Z1551,Z1551⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6934,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3632,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u116 Z1033 116),Z5024,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1760,Z6355,Z1760,Z1760⟩,⟨(R u37 Z2706 37),Z7077,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z590 u44 44),Z3817,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1223,(R Z5308 u120 120),Z1223,Z1223⟩,⟨(R u37 Z1972 37),(R Z6569 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7334 u99 99),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z738,(R (R (R Z4033 u8 8) u72 72) u120 120),Z738,Z738⟩,⟨(R u27 Z1403 27),Z5974,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6785,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨(R u121 Z3143 121),(R (R Z7496 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,Z7724,(R u65 Z27 65)⟩,⟨Z927,(R (R Z4813 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1586 91),Z6140,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6957,Z2541,Z2541⟩⟩,⟨⟨(R Z324 u8 8),Z3666,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1133,Z5091,Z1133,Z1133⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6409 u21 21) u85 85),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2762,(R (R Z7102 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z647,Z3854,Z647,Z647⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5445,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2058 u120 120),Z6619,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2937 121),Z7372,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z763,(R Z4356 u120 120),Z763,Z763⟩,⟨Z1489,Z6000,Z1489,Z1489⟩,⟨(R u46 Z2333 46),(R (R Z6815 u21 21) u85 85),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R Z3209 u110 110),Z7528,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,Z7809,(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R Z4847 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z6264,Z1634,Z1634⟩,⟨(R u116 Z2578 116),(R Z6983 u99 99),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u10 Z460 10),Z3742,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1154,Z5129,Z1154,Z1154⟩,⟨(R u37 Z1882 37),(R (R Z6440 u21 21) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2801 u120 120),(R Z7137 u99 99),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u46 Z680 46),Z3880,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1357 u74 74),Z5670,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2112,Z6720,Z2112,Z2112⟩,⟨(R u57 Z2954 57),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,(R (R Z4735 u8 8) u72 72),Z787,Z787⟩,⟨Z1511,Z6042,Z1511,Z1511⟩,⟨Z2389,(R Z6851 u99 99),Z2389,Z2389⟩,⟨(R u128 Z3293 128),(R (R Z7575 u21 21) u85 85),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z175,Z3577,Z175,Z175⟩,⟨(R Z1013 u52 52),(R (R Z4882 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1653,(R Z6316 u99 99),Z1653,Z1653⟩,⟨(R u116 Z2621 116),Z7034,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3776,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1196 u85 85),(R Z5179 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1902 101),Z6494,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,Z7308,Z2830,Z2830⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z3996 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1385 91),(R Z5813 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2200 108),Z6745,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7451,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z826,(R (R Z4760 u8 8) u72 72),Z826,Z826⟩,⟨Z1534,(R Z6066 u99 99),Z1534,Z1534⟩,⟨Z2431,Z6896,Z2431,Z2431⟩,⟨Z3339,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z7664,(R u1 Z15 1)⟩,⟨(R Z906 u2 2),(R (R Z4801 u8 8) u72 72),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u27 Z1558 27),(R (R Z6120 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z6938,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z293,Z3639,Z293,Z293⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨Z1773,(R Z6366 u99 99),Z1773,Z1773⟩,⟨(R Z2722 u21 21),Z7083,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z608,Z3824,Z608,Z608⟩,⟨Z1228,Z5338,Z1228,Z1228⟩,⟨(R u101 Z1987 101),(R Z6582 u99 99),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2923 57),Z7341,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z747,(R (R (R Z4038 u8 8) u72 72) u124 124),Z747,Z747⟩,⟨(R u91 Z1422 91),(R (R Z5979 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6794,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3158,Z7502,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3467,Z7743,(R u65 Z33 65)⟩,⟨Z933,(R (R Z4827 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1596 91),Z6234,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,(R (R (R Z6962 u21 21) u85 85) u99 99),Z2558,Z2558⟩⟩,⟨⟨(R Z350 u72 72),Z3690,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1137,Z5097,Z1137,Z1137⟩,⟨Z1857,(R (R (R Z6413 u21 21) u85 85) u99 99),Z1857,Z1857⟩,⟨Z2771,Z7110,Z2771,Z2771⟩⟩,⟨⟨Z666,Z3861,Z666,Z666⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5478 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2062 u72 72) u120 120),Z6678,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u121 Z2942 121),Z7390,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z768,Z4448,Z768,Z768⟩,⟨(R Z1498 u85 85),Z6020,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 Z2341 46),Z6821,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R Z3236 u64 64),(R Z7536 u99 99),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),(R (R Z4857 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1641 128),Z6286,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2582 116),Z6996,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3747,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z6456,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,Z7147,Z2806,Z2806⟩⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z3884,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u27 Z1365 27),Z5700,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2134 46),Z6726,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2978 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4741 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,Z6048,Z1518,Z1518⟩,⟨Z2398,Z6861,Z2398,Z2398⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7580 u21 21) u85 85),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3589,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1018,(R (R Z4887 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6332,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2676 116),Z7058,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3786,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1200 u85 85),(R Z5184 u124 124),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1935 101),(R Z6534 u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2852,Z7317,Z2852,Z2852⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R Z4004 u8 8) u72 72),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u91 Z1390 91),(R Z5866 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),Z6767,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,(R Z7459 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z830,(R (R (R Z4765 u8 8) u72 72) u124 124),Z830,Z830⟩,⟨Z1538,Z6071,Z1538,Z1538⟩,⟨Z2435,Z6918,Z2435,Z2435⟩,⟨Z3353,(R (R Z7624 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,Z7685,(R u65 Z19 65)⟩,⟨Z911,(R (R Z4805 u8 8) u72 72),Z911,Z911⟩,⟨(R u27 Z1565 27),Z6130,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2503 57),(R (R Z6946 u21 21) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R Z297 u72 72),Z3645,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1109,Z5073,Z1109,Z1109⟩,⟨Z1789,Z6382,Z1789,Z1789⟩,⟨(R u101 Z2738 101),Z7090,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z612 u74 74),Z3832,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1248 u72 72),Z5361,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2000 101),(R Z6592 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7354,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z753,(R (R Z4048 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1428 91),Z5986,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z6803,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u46 Z3178 46),Z7509,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3475,Z7761,(R u65 Z65 65)⟩,⟨(R u27 Z938 27),(R (R Z4832 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1609,Z6254,Z1609,Z1609⟩,⟨(R Z2562 u52 52),(R (R Z6969 u21 21) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3696,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1141,Z5101,Z1141,Z1141⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6417 u21 21) u85 85),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2778 u38 38),Z7118,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,⟨(R u10 Z1324 10),Z5530,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u57 Z2076 57),Z6703,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨Z773,(R Z4539 u120 120),Z773,Z773⟩,⟨Z1503,Z6030,Z1503,Z1503⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6829,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u128 Z3241 128),Z7544,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3545,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z995,(R (R Z4863 u8 8) u72 72),Z995,Z995⟩,⟨(R u128 Z1645 128),Z6296,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2587,(R Z7004 u99 99),Z2587,Z2587⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3754,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1180,(R Z5161 u120 120),Z1180,Z1180⟩,⟨(R u101 Z1893 101),Z6463,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2811,Z7170,Z2811,Z2811⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z3980 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1377 27),Z5710,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2145 108),Z6734,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),Z7429,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4752 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1525,Z6054,Z1525,Z1525⟩,⟨Z2406,Z6886,Z2406,Z2406⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3602,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u116 Z1025 116),(R (R Z4893 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,Z6343,Z1712,Z1712⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7065,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z558 91),Z3792,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1205,(R Z5189 u120 120),Z1205,Z1205⟩,⟨Z1958,Z6550,Z1958,Z1958⟩,⟨(R Z2856 u120 120),(R (R Z7322 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z728,(R (R Z4012 u8 8) u72 72),Z728,Z728⟩,⟨Z1394,(R Z5872 u124 124),Z1394,Z1394⟩,⟨(R u108 Z2258 108),Z6774,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3117 57),Z7480,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4770 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z6083,Z1542,Z1542⟩,⟨(R u46 Z2450 46),Z6922,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3373,Z7640,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R Z7697 u99 99),(R u65 Z23 65)⟩,⟨Z922,(R (R (R Z4809 u8 8) u72 72) u120 120),Z922,Z922⟩,⟨(R u27 Z1572 27),(R Z6135 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R Z6950 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z320,Z3658,Z320,Z320⟩,⟨Z1113,Z5087,Z1113,Z1113⟩,⟨Z1822,(R (R Z6403 u21 21) u85 85),Z1822,Z1822⟩,⟨Z2755,(R (R Z7096 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨Z640,Z3839,Z640,Z640⟩,⟨(R (R Z1252 u72 72) u120 120),Z5389,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6610,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R Z7362 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z758,Z4320,Z758,Z758⟩,⟨Z1470,(R Z5996 u99 99),Z1470,Z1470⟩,⟨(R u101 Z2322 101),(R (R Z6808 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u128 Z3195 128),Z7520,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R Z7774 u99 99),Z88⟩,⟨(R u27 Z954 27),(R (R Z4837 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1629 u64 64),(R Z6259 u99 99),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2570 116),Z6977,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3719,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1145 u85 85),(R Z5111 u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1878 37),(R (R Z6430 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2796,Z7129,Z2796,Z2796⟩⟩,⟨⟨(R u46 Z675 46),Z3875,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1348,(R Z5584 u124 124),Z1348,Z1348⟩,⟨(R u121 Z2100 121),Z6716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),Z7409,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z778,(R Z4680 u120 120),Z778,Z778⟩,⟨Z1507,Z6038,Z1507,Z1507⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6843,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3251,(R (R Z7568 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3564,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1006,(R (R Z4867 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1649,(R (R Z6300 u21 21) u85 85),Z1649,Z1649⟩,⟨Z2613,Z7013,Z2613,Z2613⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1184,Z5171,Z1184,Z1184⟩,⟨(R u101 Z1897 101),Z6476,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2821,Z7299,Z2821,Z2821⟩⟩,⟨⟨Z699,(R (R Z3988 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1381 91),(R Z5803 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2181,Z6738,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7442,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z819,(R (R Z4756 u8 8) u72 72),Z819,Z819⟩,⟨Z1529,Z6061,Z1529,Z1529⟩,⟨Z2420,Z6890,Z2420,Z2420⟩,⟨Z3321,(R (R Z7595 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1029,Z4906,Z1029,Z1029⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6351 u21 21) u85 85),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7070,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z576 10),Z3811,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1214,Z5233,Z1214,Z1214⟩,⟨(R u37 Z1962 37),Z6560,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2863,(R (R Z7329 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨Z733,(R (R Z4024 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1399 27),Z5960,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2267 108),(R (R Z6780 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3136 121),(R (R Z7490 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z885,(R (R Z4784 u8 8) u72 72),Z885,Z885⟩,⟨Z1546,Z6094,Z1546,Z1546⟩,⟨(R u108 Z2468 108),Z6929,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R Z7657 u99 99),(R u1 Z11 1)⟩,⟨Z898,(R (R (R Z4795 u8 8) u72 72) u120 120),Z898,Z898⟩,⟨Z1552,Z6114,Z1552,Z1552⟩,⟨(R u108 Z2479 108),Z6935,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3633,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u116 Z1034 116),(R Z5025 u120 120),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1761,Z6356,Z1761,Z1761⟩,⟨(R u37 Z2708 37),Z7079,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,⟨(R Z1224 u8 8),Z5312,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1973 37),(R Z6570 u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7335,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z739,(R (R (R Z4034 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨(R u27 Z1404 27),Z5976,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6788,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨(R u121 Z3144 121),(R (R Z7498 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,(R Z7733 u99 99),(R u65 Z28 65)⟩,⟨Z930,(R (R Z4815 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1590 91),Z6150,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,(R (R Z6959 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1134,Z5093,Z1134,Z1134⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6410 u21 21) u85 85),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2764,(R (R Z7104 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z648,Z3858,Z648,Z648⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5452,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2059 u72 72),Z6620,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2939 121),Z7374,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z764,(R Z4360 u124 124),Z764,Z764⟩,⟨(R Z1494 u85 85),Z6010,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 Z2335 46),(R (R Z6816 u21 21) u85 85),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3211,Z7529,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3509,Z7810,(R u1 Z101 1)⟩,⟨(R u91 Z977 91),(R (R Z4853 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,Z6274,Z1635,Z1635⟩,⟨(R u116 Z2579 116),Z6987,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u10 Z462 10),Z3743,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1156,Z5132,Z1156,Z1156⟩,⟨(R u37 Z1883 37),(R (R Z6441 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2802 u120 120),(R Z7140 u99 99),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u46 Z681 46),Z3881,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1358 u74 74),(R Z5676 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2117,Z6721,Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R (R Z7415 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z790,(R (R Z4736 u8 8) u72 72),Z790,Z790⟩,⟨Z1512,Z6043,Z1512,Z1512⟩,⟨Z2392,(R Z6853 u99 99),Z2392,Z2392⟩,⟨(R u128 Z3294 128),(R (R Z7576 u21 21) u85 85),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨Z176,Z3578,Z176,Z176⟩,⟨(R Z1014 u52 52),(R (R Z4884 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6318,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2624 116),(R (R Z7055 u21 21) u85 85),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3778,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1197 u85 85),(R Z5180 u124 124),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1904 101),(R Z6497 u99 99),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2847,Z7310,Z2847,Z2847⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z3998 u8 8) u72 72),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u91 Z1387 91),(R Z5814 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z6746,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7453 u99 99),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4761 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1535,(R Z6068 u99 99),Z1535,Z1535⟩,⟨Z2432,Z6898,Z2432,Z2432⟩,⟨Z3341,(R (R Z7607 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,Z7665,(R u1 Z16 1)⟩,⟨(R Z908 u2 2),(R (R Z4802 u8 8) u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u27 Z1559 27),Z6124,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2493 57),Z6941,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z294 u72 72),Z3641,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1106,Z5066,Z1106,Z1106⟩,⟨Z1786,(R Z6368 u99 99),Z1786,Z1786⟩,⟨(R u101 Z2729 101),Z7085,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z609 108),Z3828,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1229,Z5343,Z1229,Z1229⟩,⟨(R u101 Z1988 101),(R Z6583 u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2924 57),Z7343,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z749,(R (R (R Z4039 u8 8) u72 72) u124 124),Z749,Z749⟩,⟨(R u91 Z1423 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6796,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3166 46),(R Z7503 u99 99),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z7745,(R u65 Z34 65)⟩,⟨Z934,(R (R Z4828 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1597 91),Z6238,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2559,(R (R Z6963 u21 21) u85 85),Z2559,Z2559⟩⟩,⟨⟨Z352,Z3691,Z352,Z352⟩,⟨Z1138,(R Z5098 u120 120),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2774 u38 38),Z7113,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z668,Z3862,Z668,Z668⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5480,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2063 u72 72) u120 120),Z6680,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u121 Z2943 121),Z7395,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z770,(R Z4456 u120 120),Z770,Z770⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨(R u46 Z2342 46),Z6824,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3237,(R Z7537 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z4859 u8 8) u72 72),Z985,Z985⟩,⟨(R u128 Z1642 128),Z6293,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2583 116),Z6998,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3749,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1168,Z5137,Z1168,Z1168⟩,⟨(R u101 Z1890 101),(R Z6458 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2807,Z7149,Z2807,Z2807⟩⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,⟨(R u27 Z1366 27),(R Z5703 u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u46 (R u10 Z2135 10) 46),Z6728,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,⟨(R u121 Z2979 121),Z7424,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4744 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1519,(R (R Z6050 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z7583 u21 21) u85 85),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3591,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u116 Z1019 116),(R (R Z4888 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6338,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7059 u99 99),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3787,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z5185,Z1201,Z1201⟩,⟨(R u101 Z1937 101),(R Z6536 u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2853 u120 120),Z7318,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z4006 u8 8) u72 72),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u91 Z1391 91),Z5868,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2253 108),Z6769,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3106 57),Z7463,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4766 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1539,Z6072,Z1539,Z1539⟩,⟨(R u46 Z2437 46),(R (R Z6919 u21 21) u85 85),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3355,(R (R Z7625 u21 21) u85 85),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7688 u99 99),(R u65 Z20 65)⟩,⟨Z914,(R (R Z4806 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1566 27),Z6132,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2506 57),Z6947,(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨Z298,Z3652,Z298,Z298⟩,⟨Z1110,Z5076,Z1110,Z1110⟩,⟨Z1791,Z6392,Z1791,Z1791⟩,⟨(R u101 Z2740 101),Z7092,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨(R Z1249 u120 120),Z5383,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2011,(R Z6594 u99 99),Z2011,Z2011⟩,⟨(R u121 Z2930 121),Z7357,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z754,(R Z4107 u120 120),Z754,Z754⟩,⟨(R Z1446 u124 124),Z5990,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u101 Z2316 101),Z6804,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3180 u64 64),Z7510,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3479,Z7766,(R u65 Z67 65)⟩,⟨(R u27 Z941 27),(R (R Z4833 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1618,Z6256,Z1618,Z1618⟩,⟨(R Z2563 u52 52),Z6972,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3706,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1142 u85 85),Z5103,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1862 108),(R (R Z6418 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2779 u38 38),(R Z7119 u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u10 Z672 10),Z3868,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1327 10),(R Z5538 u120 120),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2086,Z6704,Z2086,Z2086⟩,⟨(R u57 Z2947 57),Z7403,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z774,Z4561,Z774,Z774⟩,⟨Z1504,Z6031,Z1504,Z1504⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6830 u99 99),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u128 Z3245 128),Z7558,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z1000,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1000,Z1000⟩,⟨Z1646,(R (R Z6297 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2592,(R Z7006 u99 99),Z2592,Z2592⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3756,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1181,(R Z5162 u124 124),Z1181,Z1181⟩,⟨(R u101 Z1894 101),Z6464,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2813,(R (R Z7294 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R (R Z3984 u8 8) u72 72),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1378 91),(R Z5713 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),(R (R Z6735 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2998 u124 124),Z7431,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z806,(R (R Z4753 u8 8) u72 72),Z806,Z806⟩,⟨Z1526,Z6055,Z1526,Z1526⟩,⟨Z2411,Z6887,Z2411,Z2411⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z7589 u21 21) u85 85),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,(R (R Z4896 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1726,Z6344,Z1726,Z1726⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7066,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨Z560,Z3805,Z560,Z560⟩,⟨Z1206,(R Z5190 u124 124),Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z6551,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2857 u120 120),(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z729,(R (R Z4016 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1395 27),Z5954,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z6776,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3118 57),Z7481,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4776 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z6084,Z1543,Z1543⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6923 u99 99),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3375,Z7641,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7700 u99 99),(R u65 Z24 65)⟩,⟨Z923,(R (R (R Z4810 u8 8) u72 72) u124 124),Z923,Z923⟩,⟨(R u91 Z1580 91),(R Z6136 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6951,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3661,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1114,Z5088,Z1114,Z1114⟩,⟨Z1825,(R (R Z6404 u21 21) u85 85),Z1825,Z1825⟩,⟨Z2757,(R (R Z7097 u21 21) u85 85),Z2757,Z2757⟩⟩,⟨⟨Z642,Z3840,Z642,Z642⟩,⟨(R (R Z1253 u72 72) u120 120),Z5417,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6612,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R Z7365 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z759,Z4324,Z759,Z759⟩,⟨(R Z1473 u21 21),Z5997,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2325 u110 110),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u128 Z3197 128),(R Z7522 u99 99),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R Z7788 u99 99),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R (R Z4838 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1630 u64 64),Z6261,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2571 116),Z6979,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3721,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1146 u85 85),(R Z5112 u124 124),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6437 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z7132,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z676 10),Z3876,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1354 u74 74),Z5591,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2102 121),Z6717,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z781,Z4688,Z781,Z781⟩,⟨Z1508,Z6039,Z1508,Z1508⟩,⟨Z2382,Z6845,Z2382,Z2382⟩,⟨Z3252,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3570,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1010,(R (R Z4869 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u128 Z1650 128),Z6304,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2616 u52 52),Z7014,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3764,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,(R Z5174 u120 120),Z1193,Z1193⟩,⟨(R u101 Z1898 101),Z6482,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z7304,Z2824,Z2824⟩⟩,⟨⟨Z700,(R (R Z3990 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1382 91),(R Z5808 u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),(R Z6739 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7445,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z822,(R (R Z4757 u8 8) u72 72),Z822,Z822⟩,⟨Z1530,Z6062,Z1530,Z1530⟩,⟨Z2425,Z6891,Z2425,Z2425⟩,⟨Z3322,(R (R (R Z7597 u21 21) u85 85) u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3616,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1030 116),Z4908,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1755,(R (R Z6352 u21 21) u85 85),Z1755,Z1755⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7072,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z577 10),Z3813,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1216,(R Z5281 u120 120),Z1216,Z1216⟩,⟨(R u37 Z1969 37),Z6562,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2869,(R (R Z7330 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨Z734,(R (R Z4026 u8 8) u72 72),Z734,Z734⟩,⟨(R u27 Z1400 27),Z5966,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6781,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R u121 Z3137 121),(R (R Z7491 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z887,(R (R Z4785 u8 8) u72 72),Z887,Z887⟩,⟨Z1547,Z6096,Z1547,Z1547⟩,⟨(R u128 Z2469 128),Z6930,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3382,Z7649,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44180 ok44180)
