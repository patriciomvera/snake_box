import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 1384581) (lf 1080962875944468532) (lf 1384581) (lf 1384581)) (node (lf 98531217821735768159698950) (lf 8855301932278463594524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332299202606) (lf 129754184122416) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 1026937272601968724) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 7231763262812585050120) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114405) (lf 130855843250256) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 783709907374686232) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 98966247473176) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 108861046964236) (lf 16711950489) (lf 16711950489)) (lf 141304358756543)) (node (node (lf 846764701413179532) (lf 878307491057238046) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575611) (lf 131954281152576) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 107762072190996) (lf 15504023779) (lf 15504023779)) (lf 3178761))) (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1035930178205564986) (lf 11745419427) (lf 11745419427)) (node (lf 14027399367) (lf 9150611967044938924060) (lf 14027399367) (lf 14027399367)) (node (lf 62129856946225) (lf 140750105870396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17985404941) (lf 3359103) (lf 17985404941) (lf 17985404941)) (node (lf 1369155862660497448) (lf 1035945575126450262) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14430134419) (lf 96766150443016) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 130857722298476) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 1026904287253135384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12752224443) (lf 117658213859356) (lf 12752224443) (lf 12752224443)) (node (lf 137453853434066) (lf 81373390077966) (lf 137453853434066) (lf 137453853434066)) (lf 70927023808577)) (node (node (lf 122606218043535) (lf 1144001176099864606) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567457) (lf 136355548954736) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 8781650059574266019860) (lf 1892455) (lf 1892455)) (lf 3326223))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 11879653513) (lf 1026926277485690944) (lf 11879653513) (lf 11879653513)) (node (lf 1925325) (lf 8855446057362144362542) (lf 1925325) (lf 1925325)) (node (lf 132507057660081) (lf 8707863109667572662340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 1135030260728823904) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 101715631349897) (lf 810733704162213916) (lf 101715631349897) (lf 101715631349897)) (node (lf 11658900736126696767516) (lf 102265856147496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025162911) (lf 8781532962685419290638) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002337)) (node (node (lf 53330676293661) (lf 1144021519011135528) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197728433) (lf 7895918118056491204636) (lf 141300197728433) (lf 141300197728433)) (node (lf 893035) (lf 8781532972581023940640) (lf 893035) (lf 893035)) (lf 3277089))) (node (node (node (lf 1543626759) (lf 3506535) (lf 1543626759) (lf 1543626759)) (node (lf 1941645) (lf 1008916280780783688) (lf 1941645) (lf 1941645)) (node (lf 7449747535) (lf 9150666047623862812768) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 122059079008326) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 15302418532) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1144040758518464614) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 87970325725196) (lf 16711868629) (lf 16711868629)) (lf 1153060609606975724)) (node (node (lf 1946329101) (lf 1035913685531148316) (lf 1946329101) (lf 1946329101)) (node (lf 139101174472861) (lf 131953475846196) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450596896) (lf 129751902421006) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141303419248833)) (node (node (lf 864779649745649816) (lf 1116988374428614702) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 8855220867485170778140) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 103365904662576) (lf 16980517101) (lf 16980517101)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1482885) (lf 1135006071473012788) (lf 1482885) (lf 1482885)) (node (lf 1035945575462789314) (lf 8855392004271011168284) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203907735727) (lf 129754184122416) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458745999) (lf 1080980468130512980) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080987069898653896) (lf 7231790284410349322248) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980549845) (lf 1818718) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429659287) (lf 837753102903230488) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 131951596797976) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 122055186694156) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1153061709118554334)) (node (node (lf 6375612447) (lf 963857191004717086) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 131954818023496) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 7674737328758622568468) (lf 59930162520133) (lf 59930162520133)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 1135009370007896122) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 9298239962830412316700) (lf 114912455598217) (lf 114912455598217)) (node (lf 70926084186193) (lf 108864805060676) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1215997190170861574) (lf 3506559) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16174686383) (lf 1117010368419266646) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 7674728314962298044424) (lf 46734814781461) (lf 46734814781461)) (lf 2056315)) (node (node (lf 10330428900450345582600) (lf 1080947482781679640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16778772667) (lf 131951865233436) (lf 16778772667) (lf 16778772667)) (node (lf 69825498701911) (lf 87970459942926) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590897)) (node (node (lf 999903581619609750) (lf 837761898996252712) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788228421268288241712) (lf 139654620758136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1612345298024710182) (lf 140747421515796) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 163831125229602) (lf 1080971125838446656) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925339) (lf 8855301945472603127860) (lf 1925339) (lf 1925339)) (node (lf 1085498367919390896) (lf 140750642741316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622741) (lf 1035953271707844708) (lf 12416622741) (lf 12416622741)) (node (lf 1540282755446358038) (lf 130851011411976) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 864776899690758172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 131952670539816) (lf 12953559227) (lf 12953559227)) (node (lf 140202699579551) (lf 108861181181966) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904033)) (node (node (lf 10625756967207516225564) (lf 900815592314437678) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 9297870667660967264284) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 114359947362336) (lf 16040960235) (lf 16040960235)) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 3288719399) (lf 1080973871060746312) (lf 3288719399) (lf 3288719399)) (node (lf 5302181903) (lf 9372081028500401651824) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 130855172161606) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564823) (lf 1135039056821846128) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 96766418878476) (lf 15101255833) (lf 15101255833)) (lf 1153060609204256956)) (node (node (lf 33537319477269) (lf 1116999920441557020) (lf 33537319477269) (lf 33537319477269)) (node (lf 9298023808194401697948) (lf 123157785346106) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 7674566191972782178324) (lf 15101321377) (lf 15101321377)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079192) (lf 864790093830291508) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953868501719538221060) (lf 6862999529118679597084) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484301) (lf 8191237171017337569328) (lf 16980484301) (lf 16980484301)) (lf 3473717)))) (node (node (node (node (lf 548883) (lf 3293509) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 864793392365174842) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 9150548916650155622428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144046262788374758) (lf 108864268189756) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 1135023663659057236) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131956429430984) (lf 81372987424776) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443416757) (lf 1933420) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 900803497686532120) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 86871887822876) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 140746884644876) (lf 1794139) (lf 1794139)) (lf 1148555359906676926)) (node (node (lf 6375596047) (lf 1026907585788018718) (lf 6375596047) (lf 6375596047)) (node (lf 17114325167) (lf 131955623329876) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 8191291198819703324692) (lf 130307497681093) (lf 130307497681093)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 900825487919087680) (lf 31339370061833) (lf 31339370061833)) (node (lf 647235) (lf 9372080982320913285148) (lf 647235) (lf 647235)) (node (lf 141303419363565) (lf 8707800059272789360708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593105864873598982) (lf 10470121500) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953460905) (lf 1144031966183538774) (lf 12953460905) (lf 12953460905)) (node (lf 12544308434414017740820) (lf 108860778528776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8523833435)) (node (node (lf 88520954929289) (lf 1134990678310223896) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064504349) (lf 92369580261406) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 96766553096206) (lf 52232909938719) (lf 52232909938719)) (lf 70926889525313)) (node (node (lf 1318945) (lf 1008898684836642856) (lf 1318945) (lf 1318945)) (node (lf 96718788228420168508112928) (lf 6641611576436974796824) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 130857387704518) (lf 8707655924293503942688) (lf 130857387704518) (lf 130857387704518)) (lf 3522841))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (node (lf 1548465) (lf 1135014321366990912) (lf 1548465) (lf 1548465)) (node (lf 14027432133) (lf 9150539925943575281722) (lf 14027432133) (lf 14027432133)) (node (lf 958547) (lf 114362497499206) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925844) (lf 1117018065000661092) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430134471) (lf 78074720927756) (lf 14430134471) (lf 14430134471)) (lf 14020102025499227619436)) (node (node (lf 1270064574955225106) (lf 954848892238331932) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 12685107357) (lf 102266258800686) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621446814) (lf 114358739402766) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 963877534318641198) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545760) (lf 7084306414808068325404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846282987) (lf 1310752) (lf 16846282987) (lf 16846282987)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 1135017066589290568) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 7231754255613330292744) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 122059750096976) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 16913031292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 1135043454868357240) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 7305793435686459179020) (lf 15101239497) (lf 15101239497)) (lf 14093889002893577404478)) (node (node (lf 103914654638229) (lf 1144021518205829148) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592287) (lf 138550948364346) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 7231916391796985692180) (lf 17248821457) (lf 17248821457)) (lf 3195139)) (node (node (lf 811043) (lf 954870335466537012) (lf 811043) (lf 811043)) (node (lf 8412634141899923931268) (lf 9297969746852769595420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 7674737344151785357360) (lf 69826572574827) (lf 69826572574827)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 963872584167505978) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 9150593952646429409308) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 1540156) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171595) (lf 3391869) (lf 1171595) (lf 1171595)) (node (lf 35737416622121) (lf 1008923973604081750) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 87970057289736) (lf 6107619411) (lf 6107619411)) (node (lf 1693423836756607032) (lf 140753461313646) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 18143619768329) (lf 963853892469833752) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405299277976) (lf 102265050841116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 745555) (lf 130851279847436) (lf 745555) (lf 745555)) (lf 70927023841377)) (node (node (lf 122606352326807) (lf 1080971123556745246) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862583869) (lf 138553498501216) (lf 70922862583869) (lf 70922862583869)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 3211535))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 11879653543) (lf 963875882702389312) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 7822257249148155150376) (lf 876635) (lf 876635)) (node (lf 141303419363505) (lf 129755526299716) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95668115988618) (lf 11275427880) (lf 95668115988618) (lf 95668115988618)) (node (lf 1080969475564880040) (lf 1080987065200279648) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 117112149942421) (lf 8707800026287440527368) (lf 117112149942421) (lf 117112149942421)) (lf 16980599003)) (node (node (lf 101715631349909) (lf 711654512359882780) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 131951999451166) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 7674728318260832927758) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785)) (node (node (lf 53328528793625) (lf 1080971124227833896) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744817) (lf 9150593950447406153752) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 7674728328156437577760) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3326235))) (node (node (node (lf 1006706695) (lf 3359079) (lf 1006706695) (lf 1006706695)) (node (lf 15906349233) (lf 954873085252239432) (lf 15906349233) (lf 15906349233)) (node (lf 13758931085) (lf 9372026958916594040896) (lf 13758931085) (lf 13758931085)) (node (lf 1666398940121808978) (lf 122059079008326) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (node (lf 516135) (lf 1080990363735162982) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 8191020978444014092300) (lf 122609976631495) (lf 122609976631495)) (lf 141304224768237)) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 102266661453876) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332689952801) (lf 129751902421006) (lf 53332689952801) (lf 53332689952801)) (lf 141304224555201)) (node (node (lf 106113677893785) (lf 1035923581135798318) (lf 106113677893785) (lf 106113677893785)) (node (lf 565315) (lf 6641611578635998052380) (lf 565315) (lf 565315)) (node (lf 1639378441600868458) (lf 122056528871456) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (node (lf 7449600047) (lf 963886877818667092) (lf 7449600047) (lf 7449600047)) (node (lf 1513262256791076936) (lf 76974940848136) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 140751448047696) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 878287699444989976) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 1144052853146370172) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 107761535320076) (lf 14295834777) (lf 14295834777)) (lf 141304358985967)) (node (node (lf 87971467526284) (lf 810734803673841694) (lf 87971467526284) (lf 87971467526284)) (node (lf 8523341883) (lf 117660629778496) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564843680) (lf 96766955749396) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3449251)) (node (node (lf 15369314467) (lf 1008913530995081268) (lf 15369314467) (lf 15369314467)) (node (lf 56630687899719) (lf 8855274910680699322396) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 114361021104176) (lf 69826438291503) (lf 69826438291503)) (lf 3178813))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1876137) (lf 1080971125033140276) (lf 1876137) (lf 1876137)) (node (lf 127008023060679) (lf 9298023790048298139676) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735787) (lf 130853695766576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 1026937276360065108) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579145) (lf 78074452492296) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712114389) (lf 140751448047696) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 878297595049787416) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 102264782405656) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 114358605185036) (lf 16711753881) (lf 16711753881)) (lf 140204578824415)) (node (node (lf 1302559) (lf 900806796221415454) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 136352327729216) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 8191237155624174780436) (lf 15504007331) (lf 15504007331)) (lf 3211529))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1080971125435793466) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 9298185919634883772444) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926084202577) (lf 7674737355146901635140) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 147336437276676) (lf 3383707) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155863667154990) (lf 1080981567642140758) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14698569875) (lf 103363220307976) (lf 14698569875) (lf 14698569875)) (node (lf 16712114361) (lf 140753327095916) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 1026927927625547800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451705696443) (lf 123155772080156) (lf 137451705696443) (lf 137451705696443)) (node (lf 1826911) (lf 7231844330904412749838) (lf 1826911) (lf 1826911)) (lf 70927023743073)) (node (node (lf 122608365592719) (lf 1144021518340046878) (lf 122608365592719) (lf 122608365592719)) (node (lf 35737953509409) (lf 138554572243056) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029808365639) (lf 9445732846229017837588) (lf 61029808365639) (lf 61029808365639)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 1026927930309902400) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 9150593962542034059310) (lf 1679499) (lf 1679499)) (node (lf 141303419117745) (lf 8781650085962545086532) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 12080734260) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460663054356) (lf 1135030264486920288) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1098995421161226388) (lf 140746616209416) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846250171)) (node (node (lf 10805780617) (lf 878300893853155356) (lf 10805780617) (lf 10805780617)) (node (lf 11658900734477227950108) (lf 105564391079976) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202833862815) (lf 7674737325460087685134) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 810743599766863918) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197728417) (lf 8264852999531353325596) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449960547) (lf 108862389141536) (lf 7449960547) (lf 7449960547)) (lf 3326241))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 15906349197) (lf 1026930679290298440) (lf 15906349197) (lf 15906349197)) (node (lf 5436465167) (lf 9298240000213807661152) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 8707863110767084290118) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 15436177510) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1144040762276560998) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 8707583855704349605900) (lf 14430150809) (lf 14430150809)) (lf 1153060609606975676)) (node (node (lf 4093878293) (lf 1080949681804935196) (lf 4093878293) (lf 4093878293)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 1585337444088807456) (lf 130851414065166) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 9482770506747171700960)) (node (node (lf 1008894837821505688) (lf 1135002772938129454) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1859779) (lf 9150368772665060474908) (lf 1859779) (lf 1859779)) (node (lf 16175177933) (lf 7305793455477668479024) (lf 16175177933) (lf 16175177933)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 1876149) (lf 1135014320561684532) (lf 1876149) (lf 1876149)) (node (lf 963880284776317062) (lf 9150539909450900865052) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407411994799) (lf 130853695766576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 756688309476966532) (lf 3449251) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 1080980471888609364) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123159329734856) (lf 7305577260705321746440) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549813) (lf 129757271130206) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 136349643374616) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 1146892) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1153061709118554302)) (node (node (lf 34636831121423) (lf 963877533244899358) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 136352864600136) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 108861583835156) (lf 64328745918533) (lf 64328745918533)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1135014320964337722) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 9372026939125384740892) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186161) (lf 8707755023276515573828) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1216014782356905990) (lf 3539327) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 1135024763170685014) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851)) (node (node (lf 88520954929301) (lf 1080971123154092056) (lf 88520954929301) (lf 88520954929301)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 7231916388498450808846) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 999903581619609742) (lf 864783496760524840) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 96718788228421268288241696) (lf 139654889193596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1612349146650951718) (lf 7231916398394055458848) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 163834346455074) (lf 1116998270033264704) (lf 163834346455074) (lf 163834346455074)) (node (lf 1794187) (lf 8855446060660679245876) (lf 1794187) (lf 1794187)) (node (lf 1153054011731607728) (lf 8781713136357328388164) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 29139004497941) (lf 12886040640) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058197) (lf 1080989264223535204) (lf 12685058197) (lf 12685058197)) (node (lf 1540278906820018198) (lf 140746616209416) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 70926889607229)) (node (node (lf 3959676957) (lf 878307490923020316) (lf 3959676957) (lf 3959676957)) (node (lf 106115557187741) (lf 136350717116456) (lf 106115557187741) (lf 106115557187741)) (node (lf 1144037465621479638) (lf 8707754993589701623822) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358904001)) (node (node (lf 10625756967207516225560) (lf 954858787842981934) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197630113) (lf 9371657643955939688476) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 114359947362336) (lf 15906726115) (lf 15906726115)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 4228259887) (lf 1080973874818842696) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 9372081032898448162936) (lf 7449862223) (lf 7449862223)) (node (lf 8389599349) (lf 140750776959046) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 1135039060579942512) (lf 1368215) (lf 1368215)) (node (lf 16711868617) (lf 96766418878476) (lf 16711868617) (lf 16711868617)) (lf 2089087)) (node (node (lf 33537319477261) (lf 1134992877333479452) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 87970862596116) (lf 141302345490641) (lf 141302345490641)) (lf 9482770504547611443392)) (node (node (lf 1008911880453062808) (lf 900818890849321012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940559313576148996) (lf 7084360458003596869660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167116) (lf 107763951239216) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 900822189384204346) (lf 2751782947) (lf 2751782947)) (node (lf 1646665) (lf 9371909845535072895004) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796782) (lf 108864268189756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 1135023667417153620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 6493974564656153624584) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 1949806) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7895918115861830975622) (lf 900827138058944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 92369446043676) (lf 12416524441) (lf 12416524441)) (node (lf 6376087635) (lf 122055186694156) (lf 6376087635) (lf 6376087635)) (lf 2105473)) (node (node (lf 52231030431759) (lf 1026927928028200990) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 114359142055956) (lf 15906676963) (lf 15906676963)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 1333096279248805926) (lf 900827140743299136) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 745551) (lf 7822176178857304195102) (lf 745551) (lf 745551)) (node (lf 132507192107217) (lf 8781587035567761784900) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686377) (lf 1026943873429831776) (lf 16174686377) (lf 16174686377)) (node (lf 1531287650685190164) (lf 108860778528776) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 8523833403)) (node (node (lf 10805780631) (lf 1135014318682636312) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 102265185058846) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 103363622961166) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241)) (node (node (lf 18144022470681) (lf 1026927928699289640) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 9371729699350954491928) (lf 106115691421857) (lf 106115691421857)) (node (lf 130857387704486) (lf 8781442900588476366880) (lf 130857387704486) (lf 130857387704486)) (lf 3162395))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 1450125) (lf 1144019867797536832) (lf 1450125) (lf 1450125)) (node (lf 15906513101) (lf 8855446067257749012544) (lf 15906513101) (lf 15906513101)) (node (lf 1007715) (lf 8707800060372300988486) (lf 1007715) (lf 1007715))) (node (node (lf 83417800140907063963435012) (lf 14228217940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516153) (lf 1135032463510175844) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 6936642381429482881036) (lf 14967038151) (lf 14967038151)) (lf 114852675792889672658419772)) (node (node (lf 1270064576834289692) (lf 954870333855924252) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 16980091067) (lf 105564793733166) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 8781587005880947834894) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224751809)) (node (node (lf 106113677910169) (lf 1008901983371526190) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 7822176177757792567324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941613) (lf 129753110380576) (lf 1941613) (lf 1941613)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1135017070347386952) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434569) (lf 7305541231908302716936) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566565) (lf 1704016) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 17046790270) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 1135043458626453624) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 7674728317161321299980) (lf 16711950549) (lf 16711950549)) (lf 14093889002893577273406)) (node (node (lf 103914654638221) (lf 756691608145297438) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 139650460008506) (lf 8523358271) (lf 8523358271)) (node (lf 15101206689) (lf 7674638249566820237332) (lf 15101206689) (lf 15101206689)) (lf 3252619)) (node (node (lf 1368227) (lf 963869285632622644) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 7084387479601361141788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 108863462883376) (lf 69826572574823) (lf 69826572574823)) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 963877535123947578) (lf 11342766243) (lf 11342766243)) (node (lf 44535120437257) (lf 9298167905236374257692) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 122058407919676) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 1008923977362178134) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 8191075019440519381000) (lf 14430150867) (lf 14430150867)) (node (lf 1693423836756607032) (lf 129757271130206) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 18143619751945) (lf 963877532842246168) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228358203) (lf 105563585773596) (lf 4228358203) (lf 4228358203)) (node (lf 1007707) (lf 140746884644876) (lf 1007707) (lf 1007707)) (lf 70927023841345)) (node (node (lf 105014166282383) (lf 1116979578335592478) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 130851816718356) (lf 15906676933) (lf 15906676933)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 963877535526600768) (lf 11342766217) (lf 11342766217)) (node (lf 1486246157188972610) (lf 8855446054063609479208) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507191877809) (lf 130855037943876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783713206178758790) (lf 13087604776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 1080987068958376032) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 122054918258696) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 10805780629) (lf 878288799225069596) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311901) (lf 136350046027806) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862875) (lf 107761669537806) (lf 140202833862875) (lf 140202833862875)) (lf 70926084087873)) (node (node (lf 53330676293663) (lf 1134999474403246120) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 6862900449926877265948) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 107762877497376) (lf 1925227) (lf 1925227)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3408231) (lf 1543577607) (lf 1543577607)) (node (lf 15906250893) (lf 963880280748900424) (lf 15906250893) (lf 15906250893)) (node (lf 15906480269) (lf 9298276011418640646208) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 1622086) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626131) (lf 15033524320) (lf 99516339626131) (lf 99516339626131)) (node (lf 516119) (lf 1080990367493259366) (lf 516119) (lf 516119)) (node (lf 999917328870719638) (lf 81373255860236) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224768189)) (node (node (lf 2214830101) (lf 1008913529384468508) (lf 2214830101) (lf 2214830101)) (node (lf 139101174472885) (lf 105565196386356) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 130851414065166) (lf 70925010329633) (lf 70925010329633)) (lf 141303956250849)) (node (node (lf 123705863938201) (lf 1035935128356700206) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 7084333436405832597532) (lf 581699) (lf 581699)) (node (lf 16175177963) (lf 129753110380576) (lf 16175177963) (lf 16175177963)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 963886881576763476) (lf 7449468943) (lf 7449468943)) (node (lf 1513271052884099144) (lf 8781280757807751200776) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910035) (lf 711652313336627224) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 1144052856904466556) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 8707745985290935238668) (lf 16711852185) (lf 16711852185)) (lf 141304358985951)) (node (node (lf 103364831715476) (lf 878300893987373086) (lf 103364831715476) (lf 103364831715476)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 8707655917696434176020) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 1482915) (lf 1026919680415924276) (lf 1482915) (lf 1482915)) (node (lf 98531217821735768226848834) (lf 9150422815860589019164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332567834702) (lf 114361021104176) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 15369412777) (lf 1116991672963498036) (lf 15369412777) (lf 15369412777)) (node (lf 127007083520135) (lf 8265096193911231774748) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203907735783) (lf 122057602613296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9740205152083657170948) (lf 3375481) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 1035944471856726100) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 78074452492296) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114357) (lf 8781713142954398154832) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671562903) (lf 810731505138958360) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 105563317338136) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 114358605185036) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140204578824383)) (node (node (lf 2214846487) (lf 954849991749959710) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 107762072190996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227913))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 1116994971498381370) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 9371972895929856196636) (lf 13490512009) (lf 13490512009)) (node (lf 70926084202545) (lf 108864805060676) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1369155863667154984) (lf 1080981571400237142) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8043744303020015894674) (lf 103363220307976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018041) (lf 140753461313646) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428896601853558792) (lf 1035911486507892760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705696443) (lf 125354795368476) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825498701915) (lf 7305631307199385174030) (lf 69825498701915) (lf 69825498701915)) (lf 70927023743041)) (node (node (lf 855771900802154638) (lf 783718703467708456) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 70922862469153) (lf 139654083887216) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029808136231) (lf 129752305074196) (lf 61029808136231) (lf 61029808136231)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 1035933476740448320) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794243) (lf 9371954891426951331886) (lf 1794243) (lf 1794243)) (node (lf 1153054011731837136) (lf 129755526299716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 115458788458643) (lf 13087703092) (lf 115458788458643) (lf 115458788458643)) (node (lf 12685090997) (lf 1144037459983581280) (lf 12685090997) (lf 12685090997)) (node (lf 1761367) (lf 122054918258696) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 12416458905) (lf 837755301926486044) (lf 12416458905) (lf 12416458905)) (node (lf 11658900736126696718364) (lf 109962437656616) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202699612375) (lf 108861181181966) (lf 140202699612375) (lf 140202699612375)) (lf 141304358969585)) (node (node (lf 10625612834976808796184) (lf 878300895061114926) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288670369) (lf 8412426952121298173980) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255299691) (lf 8191246169420499304480) (lf 8255299691) (lf 8255299691)) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 129754989985932) (lf 1035937874786959432) (lf 129754989985932) (lf 129754989985932)) (node (lf 6375989319) (lf 9298276037806919712880) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8781650087062056714310) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 1117024658312331376) (lf 1515671) (lf 1515671)) (node (lf 15101255881) (lf 8781370831999322030092) (lf 15101255881) (lf 15101255881)) (lf 1153060609606910140)) (node (node (lf 4093878285) (lf 1080971123422527516) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971869) (lf 105565599039546) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 140747018862606) (lf 15101321425) (lf 15101321425)) (lf 9482770506747171700928)) (node (node (lf 8265006124671624773784) (lf 1144021519413788718) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 9297942725255005323292) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 7674728336952530599984) (lf 16980484325) (lf 16980484325)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 1876101) (lf 1144013270727770164) (lf 1876101) (lf 1876101)) (node (lf 1035937878814244998) (lf 9371900838335818137628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485231) (lf 140749300564016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 1117009265149542484) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131955422757064) (lf 81372987424776) (lf 131955422757064) (lf 131955422757064)) (node (lf 16443547861) (lf 130856782774366) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642899) (lf 864774700667502616) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 138548666662936) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 129751768203276) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1153061709118423230)) (node (node (lf 52229017165839) (lf 1008893187278503966) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 138551887888456) (lf 17114325179) (lf 17114325179)) (node (lf 1603345246266892386) (lf 108861583835156) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1144016569262653498) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 9298275991627431346204) (lf 14027399305) (lf 14027399305)) (node (lf 62129722499121) (lf 8781541999571487998020) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1216014783430647814) (lf 10201686040) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849705) (lf 1135024766928781398) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531270608053633044) (lf 8191237149027105013768) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8389615707)) (node (node (lf 84122774184073) (lf 1116976279800709144) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 138548935098396) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 96766553096206) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 8191210140627843072142) (lf 900827139132686376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288176160) (lf 6198808653873847435288) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407143526599) (lf 96767761055776) (lf 131407143526599) (lf 131407143526599)) (lf 3424537))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 163834346553390) (lf 1116999922857476160) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925259) (lf 8855301948771138011194) (lf 1925259) (lf 1925259)) (node (lf 1153054011597390000) (lf 114362497499206) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 1080989267981631588) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540282755446259734) (lf 7305550241306580729868) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 70926889558077)) (node (node (lf 6107389981) (lf 900805696709787676) (lf 6107389981) (lf 6107389981)) (node (lf 139101174472891) (lf 138549740404776) (lf 139101174472891) (lf 139101174472891)) (node (lf 1008928926708973726) (lf 8781541969884674048014) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 954870335063883822) (lf 88521357631641) (lf 88521357631641)) (node (lf 7121298999747529801888) (lf 6420223628153316507676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 8781587015776552484896) (lf 16846266603) (lf 16846266603)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 1117002668079775816) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 5460866824533992112136) (lf 6375989263) (lf 6375989263)) (node (lf 8121131109) (lf 8781713137456840015942) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 16644595832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104465954029718) (lf 1144046256076603504) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430052505) (lf 103363488743436) (lf 14430052505) (lf 14430052505)) (lf 70927023726687)) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592315) (lf 131953878499386) (lf 4362592315) (lf 4362592315)) (node (lf 123710025113761) (lf 8191075026037589147668) (lf 123710025113761) (lf 123710025113761)) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 900827139937992756) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8855247889082935050268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 8707746005082144538672) (lf 1957999) (lf 1957999)) (lf 3522869)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 900827140340645946) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 8412724189696705167388) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788374702) (lf 8707755018878469062716) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 900812294652502148) (lf 3219847) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 1144030862913814612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 6936696422425988169736) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 2097280) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 954846693215076376) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 95667980976156) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 8707863078881247084556) (lf 8255168603) (lf 8255168603)) (lf 70927023841401)) (node (node (lf 86441664369572614550765582) (lf 1035914785042776094) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9371810785588751483038) (lf 131956428636256) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789637) (lf 122055723565076) (lf 15369789637) (lf 15369789637)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779019272) (lf 954868683447631936) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 876623) (lf 9150539910550412492830) (lf 876623) (lf 876623)) (node (lf 132507192107185) (lf 122058944790596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86871016292486) (lf 10604339230) (lf 86871016292486) (lf 86871016292486)) (node (lf 16174817457) (lf 1035951068926492768) (lf 16174817457) (lf 16174817457)) (node (lf 14295916741) (lf 114358336749576) (lf 14295916741) (lf 14295916741)) (lf 17114833147)) (node (node (lf 10268893321) (lf 1143997877564981272) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 105563719991326) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 103363622961166) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089889)) (node (node (lf 35736342749213) (lf 1035920282600914984) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744829) (lf 8264952076524132401176) (lf 141300197744829) (lf 141300197744829)) (node (lf 127008761233574) (lf 103364830920736) (lf 127008761233574) (lf 127008761233574)) (lf 3195163))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (node (lf 1941681) (lf 1144021520621748288) (lf 1941681) (lf 1941681)) (node (lf 14027432077) (lf 9150666030031676768320) (lf 14027432077) (lf 14027432077)) (node (lf 1007699) (lf 8781587036667273412678) (lf 1007699) (lf 1007699))) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466983) (lf 1144039659006836836) (lf 466983) (lf 466983)) (node (lf 14967038103) (lf 7305577262904345001996) (lf 14967038103) (lf 14967038103)) (lf 14020102025499227619388)) (node (node (lf 1270064576834273298) (lf 963856091493089308) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 139100906021021) (lf 131953073193006) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 122055320911886) (lf 1843297) (lf 1843297)) (lf 141304224686305)) (node (node (lf 123705863954585) (lf 1008913530592428078) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 8264898035527627112476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930661) (lf 130852622024736) (lf 68727060930661) (lf 68727060930661)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 1144024265844047944) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 7674476113383164837896) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 129756331606096) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 1144050654123114616) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 107761535320076) (lf 15101239449) (lf 15101239449)) (lf 14093889002892771967038)) (node (node (lf 103914386137229) (lf 783713205909569566) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341807) (lf 109964048269376) (lf 4228341807) (lf 4228341807)) (node (lf 17248821409) (lf 96766955749396) (lf 17248821409) (lf 17248821409)) (lf 3318163)) (node (node (lf 1859747) (lf 963877534721294388) (lf 1859747) (lf 1859747)) (node (lf 8412670172895966150788) (lf 8264979100320919928860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 108863462883376) (lf 62129856897071) (lf 62129856897071)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1008908580441292858) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9371954881531346681884) (lf 13490512069) (lf 13490512069)) (node (lf 70926084202605) (lf 129754989428796) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 147336437276676) (lf 3441021) (lf 147336437276676) (lf 147336437276676)) (node (lf 62126769446959) (lf 1026938375871692886) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 87970057289736) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144760) (lf 130856782774366) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 31337759285257) (lf 1008889888743620632) (lf 31337759285257) (lf 31337759285257)) (node (lf 499771) (lf 109961632350236) (lf 499771) (lf 499771)) (node (lf 14967070931) (lf 5903624714399380570126) (lf 14967070931) (lf 14967070931)) (lf 70927023808625)) (node (node (lf 122606352326799) (lf 1116999920575774750) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221944865) (lf 138553766936676) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 140747421515796) (lf 16443547845) (lf 16443547845)) (lf 3260687))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 1008911878976176192) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 8264952088618760306734) (lf 1679555) (lf 1679555)) (node (lf 141303419347153) (lf 140750642741316) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 11678081070) (lf 1204243) (lf 1204243)) (node (lf 1387141674337476628) (lf 1117015862219309152) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14295802005) (lf 1114120) (lf 14295802005) (lf 14295802005)) (lf 17114816747)) (node (node (lf 10268876937) (lf 756690508633669660) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 138549069316126) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195679) (lf 107761669537806) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002361)) (node (node (lf 35736342732825) (lf 1135014319756378152) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171361) (lf 7084261378811794538524) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 8191237162221244547104) (lf 7449976939) (lf 7449976939)) (lf 3178785))) (node (node (node (lf 2617319431) (lf 3424615) (lf 2617319431) (lf 2617319431)) (node (lf 1548429) (lf 963880284506996808) (lf 1548429) (lf 1548429)) (node (lf 5436465223) (lf 9372062987713613070400) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 129755660517446) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (node (lf 319511) (lf 1135033559263707238) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 6936696424625011425292) (lf 15101255893) (lf 15101255893)) (lf 141304224719085)) (node (node (lf 2214830093) (lf 1026906486276390940) (lf 2214830093) (lf 2214830093)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 70925010214945) (lf 140747018862606) (lf 70925010214945) (lf 70925010214945)) (lf 141303956250817)) (node (node (lf 123708011454621) (lf 1080959577409585198) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 7822203199355556839452) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 130852622024736) (lf 139104396091621) (lf 139104396091621)) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3473779) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 1008922874092453972) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756686) (lf 5460875831733246869512) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852433461) (lf 8781650092559614853200) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 878288798956634136) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 85772107743256) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 8781532961585907662860) (lf 16711950537) (lf 16711950537)) (lf 141304358887647)) (node (node (lf 103364831715468) (lf 878304192522305566) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341871) (lf 125357211287616) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 103364025614356) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 1876131) (lf 1026927929504596020) (lf 1876131) (lf 1876131)) (node (lf 98530627489893313900199942) (lf 9297996768450533867548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 122057602613296) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309885))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 15369314437) (lf 1116999922052169780) (lf 15369314437) (lf 15369314437)) (node (lf 127008023044231) (lf 8412670146501176623132) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058031) (lf 8707863098672456384560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 1035944475614822484) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 5903624711100845686792) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549861) (lf 9445804936808404729936) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 109961363914776) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 8781587004781436207116) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140203773386943)) (node (node (lf 2214846479) (lf 954870333990141982) (lf 2214846479) (lf 2214846479)) (node (lf 17114341567) (lf 139650862661696) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8781532965983954173972) (lf 1876069) (lf 1876069)) (lf 3293449))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1116999922454822970) (lf 15503581351) (lf 15503581351)) (node (lf 14027399365) (lf 9150666010240467468316) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 8191246189211708604484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 1117010364661170262) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (lf 140754200461496)) (node (node (lf 10330428900450345598984) (lf 1035935126880305176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16778756283) (lf 126454307012636) (lf 16778756283) (lf 16778756283)) (node (lf 53332690034719) (lf 87970459942926) (lf 53332690034719) (lf 53332690034719)) (lf 70927023611969)) (node (node (lf 999887088878010510) (lf 810740301231980584) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 96716463925156082222497824) (lf 138555109113976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1612349146651181094) (lf 130851816718356) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3227925))) (node (node (node (lf 1122437) (lf 3375457) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 1080969473014235200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925315) (lf 8486529190285791756334) (lf 1925315) (lf 1925315)) (node (lf 1153054011731837104) (lf 130855037943876) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 12483387450) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1144037463741677664) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540282755446358086) (lf 129751499767816) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 9372081034554964132026)) (node (node (lf 12416393353) (lf 878304192388087836) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187765) (lf 123156577386536) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612319) (lf 8191246159524894654478) (lf 140202699612319) (lf 140202699612319)) (lf 141304358969537)) (node (node (lf 10625756950164884652056) (lf 864786795295408174) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695665) (lf 9150296715071022415900) (lf 141300197695665) (lf 141300197695665)) (node (lf 909419) (lf 108862389141536) (lf 909419) (lf 909419)) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1035937878545055816) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9372063014101892137072) (lf 7449731143) (lf 7449731143)) (node (lf 137455329886418) (lf 129755660517446) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 99516071190661) (lf 16107266160) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564839) (lf 1117024662070427760) (lf 1564839) (lf 1564839)) (node (lf 16711950551) (lf 7231916387398939181068) (lf 16711950551) (lf 16711950551)) (lf 1139548161054703804)) (node (node (lf 18143888187405) (lf 1116978478823964700) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 116560715481146) (lf 16980091037) (lf 16980091037)) (node (lf 17248821471) (lf 6493974571253223391252) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856)) (node (node (lf 1008911880453079196) (lf 837768496066019380) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042054213) (lf 9371729701549977747484) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676941) (lf 107763951239216) (lf 15906676941) (lf 15906676941)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 1026919682362589316) (lf 1144021519816441908) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 8486466154191170060422) (lf 8265105201110486532124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452463) (lf 107764756545596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900812293645844612) (lf 3506553) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 1117009268907638868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131956429430988) (lf 8191020976244990836744) (lf 131956429430988) (lf 131956429430988)) (node (lf 16443547829) (lf 140752387571806) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 139648178307096) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 130851279847436) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1153061708313116862)) (node (node (lf 4228112399) (lf 1008913529518686238) (lf 4228112399) (lf 4228112399)) (node (lf 12819226783) (lf 139651399532616) (lf 12819226783) (lf 12819226783)) (node (lf 1603345246266892356) (lf 114359142055956) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1144021520219095098) (lf 26940786663433) (lf 26940786663433)) (node (lf 936859236700815496) (lf 9372062967922403770396) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 70926083956785) (lf 114362363281476) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1216014783430770703) (lf 13087473688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607919) (lf 1144031962425442390) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685304852) (lf 107761266884616) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8389615675)) (node (node (lf 10268893333) (lf 1116999920173121560) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 139648446742556) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451415) (lf 8191147080333092323342) (lf 69825364451415) (lf 69825364451415)) (lf 70926889525345)) (node (node (lf 999903581552427150) (lf 954870334661230632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 96718788228421268019740704) (lf 8855139800492854706200) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 96767761055776) (lf 131407143297191) (lf 131407143297191)) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 163834346553378) (lf 1135012668542779456) (lf 163834346553378) (lf 163834346553378)) (node (lf 1053962173263921290) (lf 9298023806540972556346) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1007733) (lf 8191291226307494019142) (lf 1007733) (lf 1007733))) (node (node (lf 46732801155093) (lf 13422911560) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 1117018061242564708) (lf 16443154581) (lf 16443154581)) (node (lf 14967038163) (lf 78074720927756) (lf 14967038163) (lf 14967038163)) (lf 70926889492541)) (node (node (lf 1270046982769180690) (lf 900827138327379996) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 139100906021045) (lf 139649252048936) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621479582) (lf 114358739402766) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224751857)) (node (node (lf 106113677910173) (lf 963865987097739310) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545776) (lf 6862945485923151052828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 122056528871456) (lf 16040943843) (lf 16040943843)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 1117002671837872200) (lf 7449485359) (lf 7449485359)) (node (lf 7449731087) (lf 5903588682303826657288) (lf 7449731087) (lf 7449731087)) (node (lf 8121131093) (lf 9445795924111591833670) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 16912572540) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 1144046259834699888) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 103363488743436) (lf 16711868569) (lf 16711868569)) (lf 14093889002893577404510)) (node (node (lf 88521223348365) (lf 1144000076588236828) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592303) (lf 136351925076026) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 87970862596116) (lf 141302345490593) (lf 141302345490593)) (lf 3162371)) (node (node (lf 319523) (lf 954862086377865268) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 9150395794262824747036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 8781532981377116962864) (lf 62129856929895) (lf 62129856929895)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 954865384912748602) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 8855446047466539712540) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788341934) (lf 114361826410556) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1144030866671910996) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7674566185375712411656) (lf 6107603027) (lf 6107603027)) (node (lf 206716776947828) (lf 130857722298476) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 98966515908636) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 129751768203276) (lf 778331) (lf 778331)) (lf 70927023841393)) (node (node (lf 88521357582479) (lf 1080950781316562974) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 1212436) (lf 134706081079493) (lf 134706081079493)) (lf 3162383))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145800) (lf 954870336271843392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745539) (lf 8264925063722461151272) (lf 745539) (lf 745539)) (node (lf 141303419363537) (lf 1605700) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 95667109314694) (lf 13087522846) (lf 95667109314694) (lf 95667109314694)) (node (lf 132504104607913) (lf 1035951072684589152) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916693) (lf 114358336749576) (lf 14295916693) (lf 14295916693)) (lf 16980599019)) (node (node (lf 88520954912905) (lf 1144021517937393688) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 123155906297886) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 7305793436785970806798) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926621089857)) (node (node (lf 35736342749209) (lf 1080956278874701864) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 8855446045267516456984) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857387475110) (lf 103364830920736) (lf 130857387475110) (lf 130857387475110)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 12685025421) (lf 954873081494143048) (lf 12685025421) (lf 12685025421)) (node (lf 15906480325) (lf 9298239982621621616704) (lf 15906480325) (lf 15906480325)) (node (lf 811091) (lf 9445669823322025230406) (lf 811091) (lf 811091))) (node (node (lf 86321931657363) (lf 14362435670) (lf 86321931657363) (lf 86321931657363)) (node (lf 466967) (lf 1144039662764933220) (lf 466967) (lf 466967)) (node (lf 14430036119) (lf 81373255860236) (lf 14430036119) (lf 14430036119)) (lf 14020088513050675347516)) (node (node (lf 1270064576834289682) (lf 963877533110681628) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 70925010329681) (lf 1163278) (lf 70925010329681) (lf 70925010329681)) (lf 141304224686273)) (node (node (lf 123708011454623) (lf 1026927929101942830) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 8855193845887406506012) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639371844329750628) (lf 140748226822176) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 4228243471) (lf 1144024269602144328) (lf 4228243471) (lf 4228243471)) (node (lf 12396716473473078771784) (lf 76974940848136) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 130855843250256) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 702645114081869848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639541) (lf 1144050657881211000) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 8191237151226128269324) (lf 16711852233) (lf 16711852233)) (lf 14093884496544365527102)) (node (node (lf 846764701413179532) (lf 878297595452440606) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228341791) (lf 116561118134336) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 8191147083631627206676) (lf 141302345375905) (lf 141302345375905)) (lf 3416479)) (node (node (lf 1384611) (lf 1008905281906409524) (lf 1384611) (lf 1384611)) (node (lf 1630279) (lf 8412553052910864777244) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 8781541988576371720240) (lf 69826572574767) (lf 69826572574767)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1026922978950807610) (lf 15503532199) (lf 15503532199)) (node (lf 110514274869385) (lf 8855464061865049227292) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946257) (lf 130854501072956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17985282052) (lf 3539325) (lf 17985282052) (lf 17985282052)) (node (lf 62126769446953) (lf 1035945571368353878) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 96766150443016) (lf 14698602707) (lf 14698602707)) (node (lf 206716776947768) (lf 140752387571806) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 31338296188937) (lf 1008913529116033048) (lf 31338296188937) (lf 31338296188937)) (node (lf 1007675) (lf 116558702215196) (lf 1007675) (lf 1007675)) (node (lf 16846151899) (lf 81373390077966) (lf 16846151899) (lf 16846151899)) (lf 70927023808609)) (node (node (lf 122608365609119) (lf 1134993976845107230) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567473) (lf 138553901154406) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 122055723565076) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 12416589993) (lf 1008913531800387648) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 8486511175887282241582) (lf 1794253) (lf 1794253)) (node (lf 141303419347121) (lf 122058944790596) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 172051) (lf 11677491246) (lf 172051) (lf 172051)) (node (lf 1387172460931514421) (lf 1117015865977405536) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16443416725) (lf 129751499767816) (lf 16443416725) (lf 16443416725)) (lf 17114816731)) (node (node (lf 12416393365) (lf 783712106397941788) (lf 12416393365) (lf 12416393365)) (node (lf 11658630518499585720348) (lf 95668786282536) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202833862871) (lf 8707745986390446866446) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002353)) (node (node (lf 53328528777241) (lf 1144006673658003496) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 7822131141761518780444) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255283307) (lf 107762877497376) (lf 8255283307) (lf 8255283307)) (lf 3211553))) (node (node (node (lf 4764803079) (lf 3457383) (lf 4764803079) (lf 4764803079)) (node (lf 1941693) (lf 1008916277022687304) (lf 1941693) (lf 1941693)) (node (lf 6376005711) (lf 9372081002112122585152) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 130855172161606) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 15301959780) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396149973103722518) (lf 1135033563021803622) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14430150857) (lf 87970325725196) (lf 14430150857) (lf 14430150857)) (lf 141304224719037)) (node (node (lf 4093911069) (lf 1026927927893983260) (lf 4093911069) (lf 4093911069)) (node (lf 16980123837) (lf 123157382692916) (lf 16980123837) (lf 16980123837)) (node (lf 1585337444088922144) (lf 122055320911886) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141303956119745)) (node (node (lf 123708011454617) (lf 1080971124630487086) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 8264925057125391384604) (lf 1630403) (lf 1630403)) (node (lf 16175177957) (lf 140748226822176) (lf 16175177957) (lf 16175177957)) (lf 3309873))) (node (node (node (lf 9740205143286557491204) (lf 3506547) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 1008922877850550356) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756680) (lf 5903597689503081414664) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980582645) (lf 129756331606096) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 756688309610414104) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 92369177608216) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 108861046964236) (lf 15101141145) (lf 15101141145)) (lf 141304358887615)) (node (node (lf 103364630315148) (lf 864777999202385950) (lf 103364630315148) (lf 103364630315148)) (node (lf 8523341855) (lf 126456722931776) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 7674728321559367811092) (lf 7181492323) (lf 7181492323)) (lf 3383707)) (node (node (lf 1482921) (lf 1035926879670681652) (lf 1482921) (lf 1482921)) (node (lf 98531217785703672605851654) (lf 9371783744745506291740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567638062) (lf 1441840) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p30804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13844f98a3912322a6452d8f630e661cec39381c300fa0cb45558aa3155e1ad43858609139e0a641d382371ecb20143e4c88b0f913d66353830b062e00a400c80f31eb227dc53e891d13a6297a7acc6a7062e141c185831105ca0b8404c8f591eca27a4482872701fa283479689789ecb006401486a706160c5c07983111eca28d448689d314613d9600c80290d4e0c2c18b80f305ba0b6c17282e101321c9c7b280fd1eda26147968a949ecb1c9c39d831705de0b847b28929126a1ad4194870b0e1a24242f68609099e1524480866711f60cb414c857b03760e9c2d388011edf228c42c4f6d81fa033c7b68f5714e93db635a870d0a923d5c4c14f598052006407980991e5203f47b48a91019e3d64527899f0e4e06bc2a48af89eb31ccc7ac4a9195221ccc51a4f6994121ccc4f44f6180fa32f27adc02b0d0a006479bc681041d274e0678f56938700ac010870b0e1a182430284d51e6d1eb645c82e105de0c4418b89c313a613dc27084f314b628e448c8f63153201f41b6832d0e761ccc39381c315462aac55781270d6a1eb438587790c1220147aacf55139d274e45c89c3062e0c4417782e113a6245453c8a3509d6139c52b8a7d00fa1cec399872703862a245488a95024e1ad43d683290e161de450b8609100a0db419689cb1eab0a641d349c386160c5c18882ef05c224144f489f309d6139c4f589f700fa1cec3998727038628045048a0d024e1ad43d483290e161dfc4f386090fde0db44e18a9f842a0b7a4e9c31105c60b8445c8099153e274c51c8f631eaa08544e782950c0e183c5518725155d274e45c8f5b1eca033c014801906160c5c0798311004213ac0488f590032008418b84eb0122139c45c8a9f1eb63d94067867d00520c2c07982ef05ca0b8c1708099005a274c33085b50b663c2c0d78f610e761ccc7af86b50c0a2ba27b0ca5f1ec226327afc7330e4e3dac35d8af8953f3d6c014801906160c5c07982e505c202647af81af153d274e170832909ce22e47ad8f65019e19f417782e301323da47b58ac5143a1c947aa8ab9042a274c30382949ed71c9c0e18a2d02460cb43d782c10ef61faa7b4c2e100320c2c351802b0e1a133c3338f678b02083a7b2c31706220b8448689251232139c7aec91d1e521cec3938929126a1ad4302870a9eb700a400c830b062e03cc18882e1042e3d6c7aa8f5d1ec70b8450c83290d821aec557871b15552a7e0108019124a2a7c4ca80cf09d602445328f6180fa31f27afc02900320c2c18b80f300423d7c4928a9f019e13ac0488f5714c93d7e014801906160c5c079831105c2085c7ad8f551ebe3d762738f5d12123ca435d83289ebb033c7ae4f5f85ca0b84225809914320ca4360854b0aa615a40d24f5d862e0b84010801909d6139c0488f5714be284c39383290d8229d27adc3170622008400c8a39121a13ac06780911eb328c47abc07d19213d5633e82ef06da0cb416f87ef0efe1f8c15f4f5382460b7c76c87a89ea3089c30385b69e9f19fc3534f4d870e1ad47a3870c9e970d840be4f498d6a199a7a3c44b013200b401580210032153477e81d303493d1604b802900320d64079817898ff064463f4c8f90020e9a63ec09918fa06446474f438a0223aa7a0c14301213cfe277854c9e7b3cf439d872f149d3cf651e873115813cee35a86e104b21b8a79cca4b0e762af279bc22b05d93cd666b8f3382ba35aa643c0971e66321a2d5c3f90b553cce0ae8c6c9e631ccc55c4f2f8ef61eba578caf11e2e2892796c549035d3cae36086669e532474498873312193c9e03e88ac9e4b04f40484ebb8d823aea791c73315e13c8603e88ce9e3f216445187c49e3b17042ec4f1b914620da78cc6b50e150a4663a8c71082a31ca147c28f05ce0a42374c6e90cb61b9278bc6bb064d319e34486e698cb3b6440043d78446160c2d943d387ae0b841e94c5598aa319438d8c669e2b1a342cf4f138e9a3c461c3870c9e1f0c4c1234f0d82de0f1e04b804b01490ee61e383b905d93c2e269840a9e13219c407c883101d3c1e18682471e0b0b9c1e74eb9809e3ae2206c3df08193c0e57a8abd0e4e292a780c30d062607a277fc21f0b6d3bf608281030a9a112c01a4efb813202da77cc56d0aa13bde1138ef58b0216ca779c2a10f1a22543ee4ef1813202d405b808f011a04441c783131d79150622a809707be01d420580350916029405b80b502160e3c2a081d103513bbe44987ce8ee7027c3c78773101e0faa3ebc49d0ccd1dd63ba87d69ddb17242274eeb8c82123a774c51d0ccd1f4644a87d09dcf09cc0564ec79d8e1f42772c5c704de092a771c4c90cb220e4770c89b10f5205644988149dbf18842eb4edd8b82175a76dc2df0fc63b6645187ee9daf09040474ed580ca02b2769c4530c661232070c3930d6a0382768c43504953b3e3c58ecd91261e5a765c8930f653b263da8ec7912a1e62762c86b108a1e4a761c44109153b0633a86d4909721344254ebf892a1322070c5430e821c3206bc0d701c200d275ec21f05d93aee1c68328840f0e34360832483f307e410380348b1f125433c83e70996163c41b88a3109d3ae622c83f09d6f0dc40dd83ae9d6b183c759c2270b713ac610f85b29d5f136c084850e9d5b15f42c64eab80ee1042754c2f1065a0ea2753c57d0b4d07de0fb82010069) (ReplayFast.packedGroup 6 0x6435a835f0dd21b8c2f2868b041d26ee1af86e28dcb0b7439c871f0e6a1a5479e8a471356294c2f083010d6a1b94370836706c61a2428489bb143a07927c5ca530e722b127c4c8051f0f222c4444f859f062b1438a8ac09f071cac38f8af89ee302641578f709f0300ac01086050c1208aa7bfcf7f15721cac5744f7f8e521cd45604f7d8052006435a86e30d121a2c0794f7b95721c745624f798e6a1c7c15a8aec9eef06e44bf4f759e5e223a7b9c71f0e4228f27aec2f70ce23d727b8c609051d3db611b8f6b8d3a3da63e5887711193d9e04b8f5f15d93d8e18282d09ebf17841324f5d85821f943bb88870d3926ee195809913d2294c48689490ce20d4c06581bf14220b043f2814b0eee25fc3d58393034a03e409149b193621cac4dd49f79eb627dc3958a089eb70c043388f598d3a0afc7aaca99110d3cf679e8ac10e5a28f279ec72b0e72293a79bc105072606920d5c3850349069e0d382e903553cd624a877b106612ba3dfc1c70f1a22543df4f318d0e17742cf86610dc128761c98a1c95e3259c5028f31067a0cc45784f3192ce28140148019125a03b40658d7c9e5b1a2c371484190820e9c794c77d100d3c9e04b8f3498cb025c66f81611ad52b8600c8021011d2ad66858a9f82ba3742548c5810b3d29f61c0832094e31a441ad86e2943b02640888f2c85bb0b7447549ff86b6272e2f086e8863f022c21742dd917200b4010801905ba131418f87ad139613dc27d868309e6102c4f5890501221a9c4fb807d05c60c4450989e913fe1cec39385b71402181450649cb8f5a0c7c16e88b9139627dc50e86810d4e0c444f48f690e761c9c5008a0d0bba299635a86e0943b1eb44fb89ef098a00b4014844b094a113401589fb143a140c48280ff14ca1a9c170831113d23da439d87271402283435a86670e1618142c24a658cb619fc7b48a090e5e1c645008a0d070e1c2c38685ed0c0a148c4ff8a5f9d7e085c753883d907a217e43b885e943b1eb44fd802d088600641fa89ef13d6285e1f38e3693971eb44f784c5088600b401080190a0213f4048840b07de24144f5807d142627fc4e4891113f527263408ad905c61a9a488c3e7195d1eb6342830b0d4d0c7e015801905760c7c79b86a68d47297c091431f91720aec16e802900320c4435183170f5a13f427b80f313920c7c51a890d0af7033c6cb431f898a00b4014844b094a006415d80f305ca0b844e580ff122229f424a867d019e0c7c330857b143a1aec7958ac10e362b122bdc67d05e6026419682c11a421f8c3bf88371d7e148c0c881af13190c7e17983290cce28742bd832d05821f8c18f88798efe21e432c491181fe0b8c17082f3098a070c39d8727142e29941948a7115122a54302891094e3070c07f867d019e048c7b587a90e1a1dfc29188371d7d299607f866114ca16d424a80cf07ee048c2658a299e361ea250bc727005a00a422584a505e6285c3308a650cfa033c5148f2b1ebd299654886b5152928a639981c305e619f406781231ed61ea435a877f15ba28a43f78217153d285e0168021082200a422584a5089a00ac33385850e6601ec47784430dc216442ee848f085d272e016802908961294226802b1e5224747ae8a1693930b74262802d0052112c3d684f7094a13f418b86a3062222e4179844d005600844e4841114e2272c794891d142f1cec3938929126a1ad44e7c6670b0a177437049cb85c60b8417980ff14ca29f44e589cf15221c9c0938a950f521ad43bf83290fde285c54fc36d05bd29c651a890d14cb125433e80cf01fe04943d58777106212ba4e4c7ad09fa1a8c18882e3057600ac00c89c9041d297e54c87aa93932b642c0841d0b3e17942ef8f3d15d23cc4523491185c60b8438586610b651eb618b831105c60b8415d82dd098a22e4016802b00420064048840b0f5a13cc48880ff139201f45098a5f14ca291252fc07d004200b420582e314e2297c54f8ad9156a1c9c5704ad98b0216d254fc2bb005600641074a71888600b400c848914e21cec55a8cb3196e16d420a858107e232ba538c2bb0056006456c8a659ece16d252fc2e305c20bcc52f8ab503861ccc0938add0f521ad43bf83290e161fbc510860906da2a7c4ec4a5f8c0a16da509c3f9196527261798a3114be1ccc39d8727038629c45348a750d6a0ca43858a130c0a18241b6832d14ca272410b829905be31941d34911898a0084016840b121a3ca448e89110e761c9c49489350d6a1c2c302892507f23c9c65947ad85ba13140108019062e024418888b9057600a407985070f5a22b2401c8031533226c3f24a8585ca0b8404c81a50ad206ba3d6c02d098a008420582e305c20bcc07f87ad14ae28d403e89cb139e049c3d4877f0fde0b7c1b9836d06e22a5450b89850a86274e360870c939f0b941708099036206dc0d289849397085c10a8a85139616dc7a8860f15121c9454a47ad819e3d5c46742ef8efe1fbc16f42dd917200a401080191eb61a9c18b830b05ba13cc27384fd01e629e44f9891914b602444e942dd9eb61a9c3d682db06160c5c18882ef05c222e416e84f709d629e44f98a3912322a6433e80cf1ec61ccc39d872703860cb45558aa3155e0b0435a87e50e161ddc30488031ea90b767ad86a70f5a0b7416d830b062e0c4417782e11172008400c80911eb2)) (q (ReplayFast.packedGroup 6 0x24440b08cf519fe105c4674911812e058463b490992d61cb44a44657818e056c6324195832a195c47949019eea049232bc2dd0cae1b9638a88ee8caf22b4372890912320b741818915127e195c0d881d7118619c445888b5100b032c07e89110245195e3728909123222c448a893f0cae3e4440246579212245449f89010dca2464278865700fa27ac7c8894c922b1b9448489190052006448a80ec9233077448c4915920224240ca86e505ba00a400c891503ba03bc27889ff124201f445c4915920224240ca86e505ba00a400c891901de13c44ff865700fa2482480c2dd060624243728029003224544a289191202031c07680ef024a0d6c18284dd07a20e147c949018dca242416e8303122a251448c8099127e240409280f901fa3c9c0d5893892031b9448482dd060624544a28919013225745428385034a0f4407c832b1202049c0ad8f5b1281257618188b1019625e407e81b3024d25160d881dd03ae04a409380c701fa24fc49c80cb12f1245616e83030f5e1dec4478915125319bc34e49159212245449489190052008400c80ef12a224fc4f780cb0116321a49fc35b060a1a2c16849298dca008400c84f1012232f248cc0971e95195e484819505ba025c0148019137e1c744db890113fe05f432b49158dca24240eb819505ba245448c8a950e3a2a2248cc7af0ef6223c3d4877f106e0c0c26e8f930d3a19444928aed154624644cb49258e3a23ca490ca750e3a29a248ac7af0ef6223c3d4877f106e0c0c48a869d03ae077401480190ca219a4338892101de27bc1ad8f62924313744ff8f9312f227cc48cc5350991245648889ff0ce22832488c7af0ef6223c34e49099196065416e88ff8e4223ca3bcc0970052006407780f306ca05f21a7c09702f21c8449a896f037a31920cac2dd0dca25140ca80970ef215a43dd834f11fe26ac1c389011efa0f440be8305127a3e444d3490191fe00a400c836106b6195e49e89a701da3e421a7c2dd0dca25140ca87790ad2150c291853f0f76195c1d3890d12020d3c7be4901812e05e44a481b318c90d3e47b89e906ca0d3c4a4814b142123de1958f5a8caf1ad447b8f930cad23de35a8387012e24047be83d102fa1b8c18288f70d12241479380d112292406195835b1eb6241232bc6570d1229c4371832b11133d6c46146578d6a0e1c38585ed13ce0c04014801912020d841ad80ef100a22243388f910c1e195c4b04901870e1ad404b8f7d07a205f437183050cd21a74442877f106e20147c889511d7e2552444c09702f20d6c49f880593de3c844a047bb8e6e239a3bcc6b51e261c341b5839307220e9c3dd8779121a1cdc49447bb93561cdc4db477981fa0c0c3bc86870bca1b823bcc7bb0e6e271c3bc8a408f7727745658779842a19b47cb43a792fe1cdc4cb41958d6a00ac00c8195036215a4789870d0e120dac1c885ed0c0a1eec1d389090d1624421d3c8ff121a240448a89250602085414c866f0d3a2214444877f0ef221644028ea7074e248419585dd0dd12446343820e92131eec226844b088600b401580290042006437085dd07ea161433384a509ca024446788b911a6237c03e89108f7700b4010801909e21374048840b119e235c45c88ad11c601f450941958d6a28240ca86690cda19c437186e10bba26444fd8365069e25740a58a1e86eb026468e81911ad906564ec8a090d6a1a541ba836b072226d438485230a7e242447f89ab134a25cc1818f93036e3e543dd87ef032a09d416f49098d6a1a541ba89b50e1214fc1c8836b14120c0434e88850efe1fbc48488fb1202246410a810105bd242635a87090a7e28247c98908936b0ba435a80210e0e18142bc84870c661034370865f0d12136c285490986020e441b5869d110a1dfc3f782df042a22f21bac9d914121ad44f3870b0e1a17b430286090a4614fc48483031f260dd404b89ab135226944b989b506da06dc10c82df0fde1dfc3d48123018e052c0bc88b093b3282435a8ae911723c4c29f8f71070e279c291870b0c0a24247c983030bda0dd632b89d906ea288232bc2170d3a22143bf87ef106e216416f85a70cae132450c837713110dd610a83751f2d3e66451888495d319a433686710dc61b841ad85dd13f5242647f88fb1202242448c8301042a0dd408082df0fde1fd43bf877b110a20fc34e8651099125164a28f9895bb2b743968729148d2b765748737149d278e04c8211042e085456e89e30c0a0e4414a4f6d86023db27ccc2dd1f1f23bc39688ca8f9721dc3e54f8385c60a2a790c0cd1e4d282604c8543034d279e3608328928b22b47c1835706ba0cac37282dd060625144f386711402032c16087e50eee221c4738f8f117128064b5872912c5279e50487291401251600c802906ae0d740768349070e3dc415a88b91e420f54542893f13ce25e40a58940927f0c0c3388f91127e251449c821506ea03f47cbc2df0fde3e563bf88850d393e460658f269e43006401480ed070e00841de856903ae1c3c0458f8105da22c446188b50226032c63e84e51e413e0e16e83871f220c141e782b51f053e4e07f80fd13113e467c18f67812e0ad47b382649f1f0c043948a091f1b19c434e4f8391de1ca44734f67805600642ef820e8dcb236c16e87350e3e1b947c68f791f060d7c7b34f8d85ba1cac47786e50056) (ReplayFast.packedGroup 6 0x3e4221802d005200644b18a4b0e3a294c35a80e112fe280432e86690d121a2c3438a3513d20fd452082f70d3a22143bf8837125a1c3449082e70b6a0fdc4b58a3909ca13a4518890d01e60f9c0678d8492d7040424a84ca925b148c29f8889147121060ca80f90e6e278c35a8ebb12c628941b6896b09e213fc2728a8d125a2a9c17d80ff092a27dc386892105ce0e4c1c8899b13c206dc500829d0cba1a2c2da8a0507ee0cb442084ca93ef025c2b4877913ed280635a8a1092d7258c35a896b0ad21c341c9899b14022846371825f0dc128065368443013200b400c86890d0e2a341f78acf07ce34f40c88e3e92d73aec5128a09133625ac4ffc09713d527de3be89f692431ad4226892093f714fc38682e909b527de0bc896693d70d9c0be46a381961a8c16049e38e4a1cdc07c896315e9277610e82ab05151896317862b0c4a3a124ecc021003224260a1808c832b06541af8908935719c44d549c3885a122a4dfc4d30a9926c6276848a921324244d849b7885a091a4d8c0f912c623aa4d5c2f71eb1269e09d80ec852b0e44304821d052925ae0a58966832b03e40ca8963862a3d3a490c70d138e23de1c88612832b23ac07c819512420c3447b838712c30ac41e7492192422ae45728739148d248679c89210e6a28f2490c7370e722ae2488c2e705c2091a0cac19501f20a4447589099212236a148c30d070e0adc1e74195852203e43f782b707a606540ec850f1e0e10b416ec5e10c9906563f78f1705ba065437447ef8fde3c0a47bcf7b0e6a1c7c57642918d1203e414888eb0f770c5435342dd861a2af4512896715ea1c8c57282b7079e0e140a5899a85231a2437186e90d6a06560ca87350e3e17845764195958a1c742f08ab881f30b7407c8909122103e616e89110e3e1cd43dd86e5032a0c3c07c8aed070e0d7c1e840f985ba24443dd86e501f2065414888f706b63de41e948f78e3e26fc49088f7141924f63378ebf0d3a3e6441b4291861e3d341c386b5143a1c2c1ea82910c6b18d43704921861e0f4c1e883871ef1245611982df1db21f123ddc7bb122303e446d47bb85ba1eec484c739119522260808ebe8fdf3dcc7c547bb832a04ec37282dd127e07640e987bb06560d34458888912c51eee37280f905ba1ba42f088db0e6a239a372c0f9032a0b7479e8f85061e0e1c37287bb0fde0bb407c82dd1efe3e140ca8f3d070e24440e98f71089600ac01089089223065416e80f90dca1eec3f78f3d1efe3e141c38f71061e112c04c802b00420694176890984563e04387870b0a9a198426985b08fdf04cc097877c8fdb110c016801909c613b41f747bb92b21cac4b5477d8cae3c9a372c2dd01f23cf40ca89b1012e07640be832b06b227da148c44b0cb61c344e1854c81f3065416e809701f2076c0bc81db09ea031c07182910cde19c44f744b1812e12c2148c2911186025c34e88870eee12c63f282c1065605f21bac77d0fd90a4618082f7134d03e60ca84e909ea0b74148893d12a22554180866f0d3a22143bf883701f2148c2b48ebf1242040449c40f986ea24440ca84f5052225442748955092a0b74337893d060213fc4a6869d110e1ddc41884b1110a1dfc41b87bb01f204ec4a2891512d6280448483f90e2a25844b78605074f0e1c38740f989d2255427a895101f20e9a1bac2dd052224f4180819509ea254433784ff129a1a74442877f106e13a44aa8145061e251448440f981f204cc0828ebf127206241ba43a789fe25342748021005a102c1d386e48f77065427f8ae08dcb052463e81d512710e9e03d8417083605242b98d888523065427484ff09ea0b74148856903aa077c7c783a7117222d446b88cb11a6233c1808101092a1c8433788f30d3a271c44286050efe238c41b83f909950e9e3dd88ca852324440ca84e909fe13d416e802900321b943f78f27027a03d434583a7052215e44db89aa938f1ad438449b78d1616ac4b988f30a6a37624d5ca390e422abc4b9c6b50e123b4c3704291805a008420585230aca235c14888b88b5706d446542918032110c01683ef119e0a4446943a7832a0b7427a84ff09d23c9c09e8019088600b41f783a70aca25cc45a8543135616ac51c8721155d26ae54a8721146925ce4b989ab0a861c844df45ab8a460084016840b116a150c1488a750e4228c2148c301092a19bc04b869d110a221c3bf8777106e20c426384b1082e1054148815d192d0e9e04c81a712e626144c1898912fe0e9c180866f0e421a744d088850d6a1dfc386870910b20e442f6860512ea265410a85aa9353226c44347ef92221fbc79349a5812e0dd40c4815d19b11fbe3f786e492c726a40a589728fdf00a400c819509ea03d41ad83d304aa1ba2372c911032a13d446982dd032a22e418084e90cde1b943f7872d134a28e23f7cadd0cde0c045558a4f0e421a744db88851412278c3bf899f0fde04041b882de8dcb0b740ca88b909d2258c37289b78cde0c0455789a5892a1a742578887132f226c4184963870e279c50488b512bb052c4634911832a24444584945892a24541fc8961124224e40808ebf0a4614d44b786b50e123c4c30289490e6e258a490c099034e04142a181a512de0e143908948922b026426584c70202148c0d389389223195c27a8019088600b427f83ef09d2008420580970286))) (q (q (ReplayFast.packedGroup 6 0xe141ae83cc8caf228c3bc81b301f2025c0d8892509da1fb446781790cae37e46f3841b193d24962258f47070e152a451c1b10132069c4924779926222c20d9c0f9013206c446d86c90896232c399877b0ef2070c7068767034e22b4277854a81f324a446589511242228c4a481b1089603e41ea83870aa625540d983d3116213747a241b3836622b24aac9490896254449088a3036203e41ea838709d2154a07cc8a31c1a0c3407c4951929222d2451c9291146232a498c0971261228e3af874d0e2625240d88097116a23cc475818906fe1aac33586f31142228c44b895102fa29f44ae88b092a30cac36a4949836202640d38567036224a441888ca928b02644a0c2e505c20692418c099106124a60d889411c1a1c6c4948a0911e524a649488b4928324a40d88099116a159c0d3493182ba33a2496c8a3114124a61cb81b1012e060c1b889290e261ddc263817d02f20cac06380e301ca230c46982f10cfa0b0440183a89253383439681831e861dda492c8b5124302640c481871a5d241679e8a4a91ff145c0c8815091f70ba41ea48e383ba0f4a46bc6a70fdd216605f8150906f1f9404f480d912a2032418c38507aa0b940d24813817e0274403c151100b3b2c3c547e7813a0fa43f2c7950ffe204a3bfc38f05160bac0d2477d900e202444f477b836200b40158019004202643bc81a70a920e4c0d28efd11b6070c4564779916a06ec46d4777916a06dc456465780320084322c13d011918d644587e68b57033c16044b1837623ea249c1b70386263216ecac1038624c20cac0f9120a0acc0ca890503b615cc16e434f871e0a2a0edc1db120a06541a78487119d0d3e0ed849301f224140ca834f0896246418682b707aa0e1c1c285790962154c272894c869f03e40ed849312c606542d58523069e18d45188a6d14ae1c8417e8a750a7e296c080893c8c6b025c27f877902f224821a7c0970c6a13fc3bc8179069d18d65188a6d13061c840708a74869f1de44fb877d129224e4070834e8b5715e40ca44c7916216ac45a41db81f2258c0ed88ea896300a400c83d30efa0d6c07a41db81f224142498019032a00a40ed830305fa0bdc25888cb12320adc1e9835b01ea1df44a044b19196077c45641db892624140ca80f9005200640ed84e90962131c48c82b701de24fc32b81b103ae234c46188b5116219bc40244c7832a076c274849301f224144b18097098e1de43be817912920d3c35a853f0e1a26d44e344c7832a076c48280f9098e258c47f44c78ad2104c01086b50e1a271c17082e705d2181420684db0cbe18d44ec8246896306540ed84e91159076e209849301f224144b181950052006428581db036212c426388ff056e24b41e944c788260084016840b0052112c25280190dd61ad432288e3110a131c3bf80f5106e1df44a8894512a9131e226802d00561a2c4e744b183b606c44ff41db8826124c07c890512c6142c0ca8097098e24640ed817d02f20cac1b280c7027a1dec2588777147229e44f987210cde0b047aa88e28ef7038447f44b1812e05e4063817d06ca25fc4c289790e4219bc47189a909611dde2098021005a102c00c844307de112c0c1810110621dec2a986eb11c6221c49e877713de1f9433882c0906302644188859082e06446924859813206446914831813231fa3bdcdbd1b8a105c64d44c781f2124c48289630826142c0ca84c7056e077c32bc35f07a5131e2098021005a102c24980f912c6142c00c844307de065432b8a39146a19bc4188a450d3a0fe4447877b107e125404c896b098e25fc29181d5034d20c610f8ad9142e290232bc413092603e448289630a16065439088e3110a221c3bf877710b220c446b8925152a2abc4b789a10cde12540ea8657095d24962098021005a102c04c86b5052a03843228975131217844ca86e107f2086434385a90afa2642471c8e30d6a1a74334866d0cde1b842ee8a8091c724a454a48d78032110c016841307de235c54a8f31142e2b5246bc83708260084016840b0c8a234c46b88e307f225aa3d7cdfb1bea10546f546458c0a3bfa249c0f9120a258c0ca844d005a008434484f509e213742058645036215cc4928443003200b41f888eb119e235c45688df060603fc336869d110a223c3bf877b106e1ebc0938123018e130c24984cb0832105c71746358d6a18d44e34645832a13c427a868901f224144b186450af225cc4cd857912e6258c014801911d623cc39088cb12320f4c1ad89a5116119160ca84dd09e21a2407c89050aca1784322499b856e23fe46588ff11d51916016844d0042102c37086610d6a193432282ad0c3224d610f85b4924b1774370864d0c8a1ad415689350c3124164738195108224142798689133624924ddc38313b92696076877c93371ad44dd4935843e2b62482c0f910820c340ca89190052006448286b5070e3c4c2b483d1125b0d6c07a89218efa22c2482c0f9108206544b181ff0052006448c80f5125a113404c877d0ad2077c0eb8921151a2bc44cd83b3120a277430a492183be246438e8920924b2494475492d92ce1c744b74921952a19bc4b78029003203bc49a893f06060334506869d110e1ddc3f282c106560cc478b8a2c920b24144d28573125a0644490492d9b42188c6c84905819a034448249218132347a420c841032a) (ReplayFast.packedGroup 6 0x1b9c28f84eb0a9528965388565052e29c45538aaf144a2aac22a8ad507a6068c1908adc95c31b3c5c24add873a0c745b24a2588aa122c2478097017202d41438289002e01c40528ae1144a05ea555ca71154e2abc22a8ad50dd22b746ed839f08aa0a5c56a83d315562e12570c0b9016a1824011855102f6137c27680f295bb11546eb8ad58ad620c2567c455091d2b2e5c38b7b0e3e2e0a562c0b90c12153a560c3cd05c616d255ecb8515731b3c6ae4aaf852e0992555c6cf1bad2a9e72d84671d252a8e1ce82a2934b06744d24a95828607a24d2c09913492a3673a8099016a01c403986cf1cf224e404c80b9051202d4038807305da15bc445c14503d12176445885c9513059468147e18ffe1f82542c1e703c60c3c1e74a8182aa003c1274a798936199a43dc87b0cb129d618e87f988661fe2538ce5b08ba39ca536c15f14691fe61a081531d961fe2534c865112a26d252dc4651cf5278e37e89e292bb1bf431b843f0882257450c86110332089c49c4a579702121c5ba4a5390ca225441349e38ed21d8c18883cd03460a242a784490c291e963b489e30c29021644a87a4810702140008082949f0ba41e647a791061e9a525cf871091291e449880a9077222c41d4a45843a0a320e2c11b13de07143d988930f79267e37e899e8f871ffc3e14a418ba2173c3334a3d833a257251cc099017128d61ce81c89463265418e87d50f6e054a516c20f144b0b241764a21943e39542358e4e943f118422f8e64943b0454077495d8ade257250cc637142f1bf430a4a138cfe1b9a508c6bb064528361f18666940b0c3c1e64995886a2652500c2c901e527fe49c81e893ef15dc41849f388aa0264389839f0546099c05b8017014a1ba40e78b8493df10cc42c49e98aee123a4f1c267072e0a8a4f0c1e7027605fa4eec04d014927660348efa93a721c43fd47958ffe1e524e7c11500fd1f0643887c0936b1f7415149b1863a0d024d2c56f016a02e40398071051224e44d249a9863a2dc24d2c1e913430514176499f8ace153a4cdc43504ce265618e824c9313025c4c44991813226224c6c0371305262603480b4930b00dc04f4983886a2542409c161102525fe01b808092f30594050497388ba396a403c15d123a02fc40347b790e21eda4b7c6390c29257637e854e8db71b6c36f866692b301bc20f840c92ab1a9428649519262027a4a2c4bd01dd24e61dd83c905d924c676285d8854b04540e18091045a0a92492c6a10ccd24863b686090ecd1f7e42287de8fcf00fc3f3491d807a059c04e4919832e066c176490d842e3a9a482c84510d523ce02a83f28c07180c22748eb871a274a469c04908560fca456c315048d228e35587170bee1bc2450c0e310830c2416848318c6e123a3cbc07f0f2e224c3c04823920a3cf47918abc900702643f7c2e505c206ba3c2cf8f11d51dfe411843a8ef3203441346f7807e1a6e04f865788f2131e3ca87ff1059124e1c5832085bb0e1c1e741db813e1e3c04081b391061e120d2c8eb0e56236a0cac28b044e184207cc0f911de1de40ca81b106c20f4c0d2819503621d0c49288a2834b03e447781a5032a06c43ac8831116906963bc8921032a03e40d281b1124a23bc1b0874307a506960ca80f9123223ba0cac0f90362112c04c81b303b6069c263854b032a293c56082dd15f21c9c4868e0c832b076c0d880990896069c0d984c70a9604440d2838b06d60b9c2498523089a065470684d31196195c2f686150c321d3c56c88df11e6231c475866d0d661bdc17e869b0ef73e6445046578362076c249865711791dde3cc86e5912a219232bc0990fdd06563898194898f06c404c81db034e03e44778567032a3832249c0990efd076e0d980f90362124c70684c70cae076c52746579c1a03e422586571242154c27487768caf06c40ed899e898f124c70681b30896153c490898d12fe1c9c4d044938366112c249854f1145124e46587770e2603e40d88097116a131c477837102f205f41aa8751018e0394071832b118e23ac46988c305fa19bc754880305810b7616e8a4e836706cc07c86e511ce23bc3a088411c1906ce07c81b1013206cc39f8749149e2b040dd82dd1e6e267a0d9ce0d01f2065447740f981f206cc32b8a3d0ef606cc07c8657147a06c424986c90896026456288ad0e36069c48e8e0c915b06cc07c844b131a153c49041b3892606c40d98931061e0f541c388ac926306c424981b31c1a1ccc38c893101f21b24225897f120a3cfc49049318132041441881a50726294a0d9c49301f21b240d8844b013206cc0d38105034a1c041c2891d8a9624362778766836706cc45a48d782f224e20d9c493036603e422589210a9a110c4d847ef9a6212c613d8e0a892703e40d88097003200a432b8493128a12c44868e0d11ae1fbc341868501e624c40bc89590e3225ba486c6c9089612c407c8657092606c404c81a70a9606cc221876709d6122a258c0f90cae1b92249c4b1147a124c48e44b192a212c4486495183863dda4a4c50d0a0e1d14494c6830f751b963bd88ca8caf06c407c81b30cae1b2445189250e961fb4706830d0dc9249622580990a9e152c26a81aa915b03e40d8844b1c1a20c42a78921131a1c644d047ed870e1d2c1ea46578886123a0d9c0f90362236c0d987790cae22b40dc88b5128a)) (q (ReplayFast.packedGroup 6 0x1704136881b0026092a73cc41707d139be0a180929cc7398c1254e659442022a731c7d90efd395e22c804f0149385602c8ee69b8b214442d4da38ad21532200c4c50801368603a8d9184ce02ea6c4c1f3006935b625c86669abb0f2c31c82b89a5f014c1fa45958b2a167433346599e52196253ac05114e9349643985fc9a470124037841f011d34760238241011529a61db8a6899b300dc04e4c97850a3bea643c5171025320602c80aa827304ac09c82ec98ff0a1451c4c7d80b202b250fc77d0da926c603a80ba93531704136824c934309cc57c4915832223fc00480aa913700bc07648998b7a09cc2ff4895801602c211ec23d048a0bb2449c0750169222e1e2888a910701643c58ecd01592206056800b049521fe01b891490fb01a477841c582b607123b9c03f0ee5204e01e881290f711744d8487788ba26a2426c1611e650fa61ec83e887d70f641f5440187b610021fdc3db07f50ffe1ed83fe87fb0f6c1fe480986da3aa23ffc9a108ba287a3e6c8090f991ec640487b08fb31ffc3ec47b98ffe1ee23d0c7ff0f41206e44a881a802b225400a483f909a20fa419c84d1065214e43b885290a3226c43d484591362262421c89b10a11ff642287fc9033220c40c47f391261fca3b7c8930edd208644988428cb3220432c481f90fe196240ec87d0cb110ee40f843a9037207421d47f5904210ea3f9c81b08750b7e3fa82de8fe31fcc16f47718fe20b7a00ac77100291dbe3b7801498cb02640d34af988d23b5256ec04907e1234e1ee88d291470df445148f387ba23ca148c74b052110461ef841088130f7c20440bb813202ea56ac3df1d5512961f084a487df0f741f7440f87be103a205c3df081516161f1858487db0f741f643f587ba0fd21f9c3dd07e50fc61ee83f0816b026405a40a5812e0292560c74f12c52af61ee8eb8955f01bc09b8045151b10940464a7585da04e416480ec94e309fc1764873908a21ca4f9c13713e529a61e28a2094b701941ed87830f32205c03f8081015602b41fe80ff06f6085448a4a2180d62882141c3b705060ae2510c06d05d927ce4f980ee943316f42ff491592fe01fc17f891493e7008c04549e39e3e08ca4e1cf090bad26c601b89b08f131ffc3c449b19352209c3c6809c9353106423d40959c36155c70b40938126005c04a443180be25fa05cc0b90862385a4d2c2df0cb23b843f84431886211743168e14816f02640398287016d1ece34386e6817302e421887b314b61ecc72849a1944211942338e7c8f67117422f862d1cc502e621887b3033a26844e1845d08ce27cc3748a8d013202e41448321135126863d989a1134a26c24d0c7b3086211744d289a08f6710c43d989c308ba29a23d9ca71143229c4557818313c615546e4839d08660c740a987b3112628c63de81c893c710c455e861b155e060c14b89e30d9210cc53a829d14612abe55784310c362af414b8567013202d400b802301720a2437e89e30a9e10fc28f80a51426319c0bd83cd061e0c140794abd94e226c621889b1134129c6218845d0c5a39723fbc2df10121fda509c76914261daa534ce750c5639e23dac8950f6928660af8dc893ef229c7c3869693e7189474349c39386394c3178e6e938718ac3168e569363119c74049a19342394c2308e6c934318843168e5493370f7422883ee931b33b44aec15d1b6921c63c1878d912a1e32218c4311c3121ae2b284888ff70f7402a83f08f9f0e9471044319cb610c43e7846508d2357a3e7ca710f9e056455387fa90d3058c68f47fb8f9e10c472d846902ca333a3e7c4311cb611a46ac8a711cb611a423384311ac61f3c22a8ad508d210d455c85d910d221c43fd8d5d073e26c23e7c4311cb611a46b087cf1cb629c450c843108d221ac2348cd090d715b421a8ab90bb2263443588450f26028c01f895d1386114469d495d932a32023e7ce5b08d2119c5388a190862358c2b6863715aa12444ae8adc886328645388e5b08ca0a5c21881590f9e2a9c432c1651a111f3e04c856d033a02e40f181e707062a143e7848f09161d2c57c47cf8ada10fc2a7854d0e9613b4248443194e2286472d8431157a11942338e9d086a2abc22a89f7158217644318865112622543d987cf0fba11544fb8f0d0132266c05c818313e62682523c6bf0e1926864f78da2932b1144213848a886329c450c8099052e15b40ce8991017202d41338017004a2abc22a848f0916104c4d0828915ea182477c842709da07a41cb83cf1e0e0c14107858714d210c465f8e39007626541f58a470f9d29a621a8a690bad26865388a190ada2abc22a8099033a02d4247807100e602e414b864714e228642b68455091624e40f489a107222be62768ef895eb28f421f8ad495c303cc0bf4a199432396c2328e9b14e22abc72d846508ce28646ec829715ea15c45704af59bb20a5c57a8ae187a61ba41ce8ae11d1d2bd622a848f0c6e3a72578c069008a022a576c6ff05121852574c30f15cb293c0a4432587160c92560c6cf1d3d2af62328e9a95571a9409f8508954f11544eec09713b928960af816519bd28665388565144a29c45578455154e396c2348297155628646ac86e9052e0f4c1ce8abc943318dc2448add14320e0c7c183cc94332b7431b86fd1432185c22485cf0a9e0e145604add8c6e1bf43b4876b0cfe) (ReplayFast.packedGroup 6 0xf9c59250d18cde1a62867c543219b0e4c38750c98b2a4322865cb6117020cb45b650c980aa0fd2863c2070c29431620d803b00fd430e01f809ea183118c056479780b21e5c05649159d963b342368914a17f1e34413847a9f6b00fc7da50bd901e0faa85dc5ad082102a602c80a8a17314a475f50b7925a211a85ac463015d42ce02083e8a163112421f86310bd542be3389004a15b0dd444f4837807e20dc1f450ab88ba11ea854c0590101429e02880eca14b0304076477387b21dca851c1631c2d23fe76488fea00f014480380eea1432884048509f8f16027a201c4db0806143a84ec6370911426e2de84610fe54266316847c9d570164755878a92df1bf44b750978306153284ac0430119405628b90149ff7145c0c48ffb0f15424e270840aa12301941ff508fa0e62caa846c38f0519422e22a80a49dc309b415187dd0fb61f447668ee120153fce0ad8ff2a1131154246410f821e04140465087811a023c10e8fea926324c4051508580ca0ff2841c049083e21f2840c575078607aa83fc19f03d141f6263847ca0f71704127507980be0ff27fac77907d11e8e01f809c81ab046c0ad80bf01aa1e8c7668ecb1fe920763e5881ca0ef109404884ef081541d610b8234a0e719b434b4f1380fa3db229fc6b50a7e3c4a3d5c0ff05ea048c3d487ab1e362a64264865105813d9601a822105d91ae67b283ae8d6f1adc35c844e9fab014c20e8fd4a0e30df4378506f851241b60cd8a38a0d709bc126506983ba0d641e8506780ea3bea832c67505f60ce42d5506380de102c274808ca0c31c6c1b983aaa0bf0dc41d5505d8c061c2a56ec45115b9416e1b288a0a0b3033c091505786e2415639682fd0d323e241d550538c5a21da828c46308f640e4056504f8d6a1c32826c4530911407e0c88517203e02aa4f1c78f0f1a203c4f183eaa06740cc43b504b87261c42824c1ef0432092a823c1f103de1f1a4f1c05f0f06205c03f808107fe0bfc4f150459b8a24323e3c2330f8e1632821c05f1f1e00ec1ec8783102e209c03f83fd08f204642ac81bf013a1f9c3c78fd7101e19e41f54fb3833a07a23e3c8430f8d35b601c8fb2898313046b64133828a04cc17650419d561e0281fc7d10f1a170440d80a1013e0534002824ea07b067405a503b9d9e3cfa81cc7a1105940de0c380aa8f131e24416503580be3e3e01b8f8ea06720644145031898e027a817c19d18fd40b615080af20573b343ed502988da063405750278016402a812cecd2025408e3ba879f015140862e48614a03f1e843bf500781820bb2692cd250fe92bc609e8af08f7317043bf87b90fb2401a80eca712037068405a5019804603ca803d00702a1405e28f851d0b2140562e087f2a027019423480aa943b00ec1f4807f094e2872808c5c110353fbe25e8feea01f26241c789d8a01b09cc057500b8b82092a43ec06f081a21f4205500980de0f7c2128f0aa00f003c1254ee788de3b9a802c2f70d31400e13d8af8a0030bac1464fff817e3f7a1c6c6c1071a1c2a7fec39705713fee41085369ff317442e78f088b2316442cb86669fef17f4439879e9feb01644f74ff3807201647d987830f021ed476689ee9fe3061c6404fef883a0fba7f6c4a7101e0fa276fc5bd1dbd3fae0a3813505d93fa63c6891c9fcf145c23587f294e302d45388efa850f0a1c14482ec9fcb01a468e4fe38342068c1764a71871e29c27f0c04700d23b5a7efc1890a2e05427c7c1671f1e3eca500c13f14013f7626b82ec9fb701c403982ec9fb312bc40fc833103d3e867d0844e93c7085c4f1890c9faf125426484af132e20e27eac457097a0fba7e9c59515b93f46012820e846f0bbc3e282369f9f04fc09782ec9f9b0f7c7764fcb831a071a7e4cfbd1f8f071c7e2c7c10f393c960228f249f87011c0464fc180f20bb27dec46d1f7927be0c389ef01553efe05f80d49f7b063405544a5899e12927ddc06508d2061c0ae8fb981563b3c04e4fb780b201fa7dac7e501393ece08d807e9f63010c0524faf8322204a7d6cfa515f13eae2368191015d3ea6076869101dd3e9e0ce89908fcb1f941f54fa58f323e8e3c6809e9f4317342e586669f3f02fc0b088fe9f3b0ffc13385a10c253e6e2e389850f2a1dfa7ccc3dd08ae113a4a2c053128903de22b80f69f1711b47c547fb89a2030c25240f78b361fea078c0f7003603c27cbc98510e225fa7cac07511263bec13f8919078a3e4e0a281ea9f230e245084f8f90e202727c5c191015536460c18d909f0b3b3c57c4ed980923b627c1c42b01193e0636e866691031e4c3c587751d9a22027bfc00b01593df622b841f0b362b727bdc04902863b627bccf451eef1e643c680a09eeb1e2c0514f7380aa166c1fa4f718eda1dac7acc6b50e213d361c686c10e213d1e2c6885310393d161368af89da33b4463e4f438e7a1b8a79fc46f04f631f279ec85f0fe13ce605a807105d93cce25e83f49c2b11bc70a4f318f6e10ea793c04700d20904791c14301153c862e685cb1e1312d425d86669e07135c0894efd884a023a743c049097a3a1a77cc6890dc53bc608a84a701a93b8600580a89db3107c037808c9dab1bf42a543258d8a0c9275cc2ed0216043c01a4eab9d9a02aa754c02301193a1e21583ee9d0b138c205440989a6102273ec26d00261e6405640138fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x18b423e920da3de2092891d1232269482e80e81a8a41305ac0e4520782d6372280dc071203548161ef842f11a1480e175807314e1480603a8893032e29c24aec16b12b936d66da816d1ad547fe140819b017547f6230845f1d1947ee20a8e5aa3f300fc26ad03108f506862a185490a1104be03881a109aa03040978112a3ef12b466251f5997612cc65851f3863a38628f8c46720f147be22f91ed8a2e1fca80ec413196e105c2598e5081a7046c6b6800901a5051e7f28147203947ae230845d1cbd4076034901ca3d3042c08290a6a3cf15642ae8e8ea3cb105423d51e38826454a8f0c5650a9d44d62ac9134a3bf104c25651dda0fa02728edc19d147147661c08a109e73246479c51d782220bb2376c6ed1749461621691c0a03f11b480f49ef82b627ba562c09915890eae39683aaa0ef01bc83b4faf8a2e3eba82bc66b20ad418e21290629133188444c508588d242127aac2f71ea945ee22a89e8a2d315bc8b450f38aca43ca893c037224d035601c80d4a0d30c14834509186e646127f7c46921210de61bc917a9f1b0bdc7c644a58a3a12927b1c0531fdd270e4e183ea86b30d647b1510b809e442a1fac45907e9416e345905aa3ab1a043dd51d397522e1c3968baa8ef31de423d51d180de108c76b47798ef20faa8e7c3830525473631085fca39704e407648f791ee18428e4c5811d613c962128f24a38f0f643f34add88522b728e2c05f2189470e22e8419222947062298641091946fe09b8d1c9daf011c76b44018b4210042a651bd9fd60242484c069121146ee0378a8ca373209476688270fa209b48139138a36f11ac6924eeb88a63baa8dacecf21a946ce07e887ea363036401a447988be11e28d7c0591f7946b643c88970da928361f08a0c8a831154210807520ce1504449848d081a08841c782a90c0e0a327ffc15b1ffd287602b8a1c9f7f056c7df51aba24621da8d4c0751e15469e230861f08f5469631d848ca347150c3864f3380a63cca7b9c4571ee546863e8900a88f3156423c5085882e42128cfc421233b134c283519b8ae612428c5c63b08521144246508780d2325a7e4c18d1f913e460348991210e27621a9c3531f213d568c58f55215d36261ef80791b111836306844ea3331abc36a4a258cf60b024c6ca2513192106295888881d31a440748840a2df038c8b75197843217d4753519586021a628c9c30321a145e6180869e9e2f0d3478b444d86f245e20cac44d013206541475191822206ba8c7c573091d463627d80eca00b03fc09143a9875219c4802477d8cee0b021d5c2fd0cd60cbc35783ab0efa1b4a8c5c671057d46260718176a30f0e4438751858e36460e35586f2a3030d8c374438987121852802cf8920093aae7558cd8a2ff24b437841559dde3b2c12682490872003c0aa514788de451a82ac66b20a945f61c8904ea2f71acc37951798d6614b43794ed18f163b343c987751da11ae617c86b90465274e18582d08feb11a43fa434382ca0c74051834313a61e428bbc26705713d8e34880eb1ec545d63e4823294a7294c2ec5173925a1f128b8c389064145be04b817ea2db237446d803495cb0c3c0ec8ae4a2d710842485087871e421a322c0450c8945a6380819f0a9d459e18982eca2cb0d741e9502b815e40ac151516385420be415150f580b643d28b0c4d70b5e0bb286ac46d21a9457e89c902b0541457613682a0a2b711547865159888e18628abc073051941ae2e3906aa2ab181c324513d80be106489e51538ae6122a8a8c56d091544f689e8876a29f0a843ee87df0fa220ac125843508f5451e8a380aca29b078427f81e6a2970a148335149827a024a820d04100fd451e3cf88730bfd451601283d70819450e39385fea28301bc206513f8ae607aa89ec789010144ee77980a0a27309b405651378b32164c333513588be11f2821c45d208544ce02483f28fef0ddc3fb512f842e44ba898c1f314e944be2be85a8a25b0d7c374418b83163202895c4610c3e11f284bc469212d2a562b98a949f3b16f42e28f468feb019476688151f3a02b221dc5c1063a10ec3fa87b70eea0554007907aa2531594245510d885a010c831910ca24f05ac05151258c5a170423e912394a6175a890c03b08360fa2807c9d9201e421a88fc03f07d144762be85bf1b8a3a9a84bc8151d9a019484280ab098a425a88dd0491d4d446648c81e8a22f1084245511580be0ffa889c0b503d201c40398938a22315c4248510f9db64192886c4550846122a82cc19d11253c2e1ef841d1e152016402809c896701d4256c3df1e150b5e2598651095904a617a9058824304a416b81209f6311547d84fc180ee3f02885c45907dd44261758246a20f0c4c0a45105922a1e2a881c8910d39440673f90ff882a399a87ec41b00b2118c3c5878f1d9a06cc05680ab0102431407e837b042a0bfc7a950fb82ca24521fac04f07e943ce21090f2a1f33abc28250f780be105c03f50f580ba0bba879c4d30a0943be1618a9921dd43c624a84aea1df221c7c646578cae0272876c3df089d26962be89a4a1d705743d150e980ea102a873c41b198d439618783d09fa3005c7e850e388c2189c23d50e19eaa0b0a86fc05101e64376017820ea033011480c808aa1b711a484250d995fa2c5c0678b1ea1af118c23c50d583223202869cb1d163e) (ReplayFast.packedGroup 6 0x41bc1828f3888ef3a4465e89891f4e3a242e0862d08ba0f6428b91ed20221dfc412881710de1f6423b8e931dca09bc50c800b0a520ff24c4c989032e01a48378143008631be11d808a955701d4269819d0ad21544208860f01750ffe01d83ff0101297e23d882507b240521ffd07907fe471407f8a5e8b87170c7ce4aa389a61542536c7431e31225e1c183ce90eb0e0c146405b80b639ca32cc6210cb121862de84670fe51fe62de846710351b0e41f88888a5f1d841e944a580fe02040e2c115045a437a033c4b70389016e44b920b00b6019a1fdd011104d016e02d8dfe84d31b0c19342318b5e104202dc05b1ba1071606184a480b732f4748805b038a438c74941c58c5a00ec2e089c30b12162c413882b10521f7c43981b31d2611841fd40b983ea161202dce91197a18b402d905308f211ec23f85550aba396c03a8e891d2a134c90686fd082242ec76a85510b5e147428f81830cce097470c91f3073a057c0e287f91b2e12fc118405b84ba209c4069121094e20b43e186e50c5a3c7405c805b04d238642978e8884d301d4269920d082216bc118ce191b2e1b3c0978e9505da159c55540b98c5a209c3728f1d0b8200ec40683eb0b12448433c83d90172016c40d86ad092e3f6202dc62d104e1b9478e803b101a0fac2c491210cf220a40d987d1023635b425480830016016c118900b20f609a43578850838b0e7443a8da1038914be2ac852e8fc309bc43a47db845a083a3eac4a721bd1f4e24a87c5903e43c23dbc5bd0bb11e1e38186c68ee3083c01780f48cb309bc15140c981921dba033c06719d5053642f888c80cf019c0a68ce52416225c6378d1707b218b423090e3104a209c37287d110561f7c439880d224200ec1f586790b1212662de826f20d61fcc2ec82a322c617fc357832f092e1964830414d80ce345c905814d0076346423090e3104e20ac414880d0fbe21cc0d9912107d619e42c483fb8b7a203489087d10dca18b41ec826f20160934907881b0bb2458c151904900161abc1b68497218a214408c8770829b019c68b8897241631ec8718825102a20ac41384610c5a12643f0406799c2225c68b862d24160fec1338c790076019c4498183029a11ec23f84330f6e29b4028858b0f0e1f4a3dbc62d08fe11ec2198183007629b42c587870fa61f14005800920161f5477787b70fb631cc15147c58c5a29b42c3803b218a02040e1822d05461f143ee81ed23411f4e31688610016402c8a787d31dde08c43d387db15460a8c1cd81c119b6034c15f90f50fc51e1e3c187870f6a1f443ef900b0546003c639c1c102a1053641388290fa206cc0a68051204e21866b68cda829b00ec413880d07d6161c316882b0fbe20a40d987d120160a8400581ed045a35b43e28cda80cf019c8298d0080cf00ec2f6862d07b2209c4158829105a1b943e8880d0fbe06cc3e1912107d62a8c33c85890b82402c12685d90546002c6b690c50386019c00b8051016a334c66a814d08ba206a033c03b104e20341f585890b0e448433c88290366209440a87d10f6a1b9431683d90b82402c2ec800b03da31cc22e806710350fee44b8d172416419c77d80570bda0fec2f688611a0131ce6b6808119aa08b43e248618c5a117443043fb8c5a0f64639845d23ca170441388250fe61b943e888151dba17641fe83ff0b16162435683fa90c300ec43b913d104e2094414822f101a20540d983e907d6445483c8d6d0cf23a9c878883310c1400633c8fff9d5a3a9c7b7884e9cdb10fc2a5449987b209bc24c4897912e39ca671c5170875216621c8858912f482c67188971d213716174900094db170476e89c310c60014777900a92e709bc5aa48979bfe276403d89730c5a11ec4138825102a20ac13383d90932396a417c62711d109ae230845d1cd908ee121823b05d909a6134826b0ee11f1610782cb04c9126643987df0fa21b942e0900b0f8a206c0059075093217fa3e2c5c11dba402c1509163001607bc11a83ff0f8a3dbc88d41c9820a0bb20a6c32b0d5a060c28c814d10f2072444b83a523311f863ef846120ea15643f0452f831229b224cc52f07f90fee24c8dc52235019e356849710a221e442d8839105e446c25783ff07f6019c7ff84c8a43f16f44e14ce399c64876212900ea24b187c7054d158c4e3a82671d12519c601a490584252012102c68a84c508be156423c921b904a208429b520f8b8e483a90cc5490ecd36860c18da0a41b068c8b9c2891361449680483d90b82344c906912490b3056c42c50758c4216f443987df120a09bc2ec85ff0bfa0a841519163212245cc83a521780ea106c20991f7198e3274650862d2269485620a8d00a24b338467590090c5a44d46894f318aa613a42a74f1f874a156c0e447e18c5a09bc3f091250542458c8978f1f20e914de0c485170a6d349628b8f311ffd21d61ce815f063a0a8c0aa87da8fc309bc2de862107b211ac69285fd0a26145443788750dca1f443f085d71dca458c150858b0b1207bc40e8234a11b224c8469066a41f09bc2fe520ba416483a909c3850799483e209920f1a0a403c908ce51082e32da907c413083610546598d01201f01a4021900ea417483c209807520ce224c1c7840b022221f4905520f882601d4907887d808e21f2907c41307b2106c6638c9d23ee32842e0845f0ab2)) (q (ReplayFast.packedGroup 6 0x2a46ab8e9504a229a43b98587007e219c040815901461e4c3c78905101e0fa425380bd197a04dc12091bf20320b2478e861b0506288205ec03f02b2028c3c7880f07d2129c0d98793120a09442e986e900b212943d68f1d174e1cd439b8b9903ba2e12040c03f10ce09440288081197a09048df89f3004601b403584a707d220444828f1d0c360a0c53a40818b160a5c2e9803f07b201644c28fb7106e1e2c3c78115094e06cc07880ef01021eb405e82ff0ede084c11987cd11221ba434e8ba690cf094414b803f10ce3a948358ccb026e0904049914f085a3a0a433c86714d31b3c70c4867807e219c0ac80a30f2624149058e9290cf00fc90b88671c3e3fb466491bf14d244fa7f6c03f130a3edc41b8793022a129c48280f11e3a07fc30d920c90cf014401f920b2462219c1208fed13e548c6905886d0f2a48be4c28cbca45b385c0b68d92a457488c710504180b2410289fccc91d0204dc89f52298c76463a913c6291ac94896017801d01e9045e08b887e873305b408b80cf01920d140f7839910fd488e0b68d9ca4431b3c5d149e3807e278a90fc61d0b7a24c290bc629218948360b283409ffb15b424849318d9e05b4498434181461e4c3fe9015063a099c7fe8340a41718743db49e388d2278a7dbc98510e23eda835d06b13091e0e3678165126102a63c180a9082647f61208e6e8f071e0c054842d21191e0e3c1861b1aae00fc8f5ce73218b118c26a478381520f2c12082b90f0643141e582511c2e090415c8267007e4052862c267007e41d23c1c3cb0152090415c826704a24312054cd570f0602a43218cb70c8618e474091b7a0762612835c46f00b21e2c3c78ecd036602ac056906b00fd02a66ab8783015146ce3b687690d4a1bfc8bbcfc122c3102c8b0840ca2373f0425640a98152104c8468e7281530f2c7398577197a00fc4c280590f161e3c76681b300fe020408a822d01514236321908c8f07355c3c1803f052e446c20d8cc9229f09ec83a511b813e1e3c0d9878b1d9a118c779911b199144f601f809f0f1e06cc3c58ecd08c632f488dc05918fa02ac03f827504ee46ca3c1c63907961e0c20d8cbc8f0700fc04f878d08c61e0c65e50f584ce4052873c03f190a358c20d8ef2a18b00fc80a8d348bb316f430f85d8a17716f430f85d6a16f11bc84dc27b1103220404f508d8aee124283ac4631eff027c3c9878b0eea3b347bf900a9feb3fd423d489b8276226a054c1e90572060c13380a8a0d703f41bd827d84fa21fa3d2c03f0f49412623289e2a02b0c740b281551ee91e0e02c87830f3225fc63e822d22ed3fee21e848e9fb3058404e4f9d8c3e487a79ac03f07d6447c3eac5870fa93bce30f846109a928760118a1c9dab15d43b44e97818206a21a6c34d142110c620b84308193032403f4cd59b26321c73d4a0180a22802637c46523d921562c68f3510a926460348991032e41bc0a1804718dd334e3c98873241d20160ae880508e51a861f181f50069072e2ad83a50395016e02d8e728b8b171428a87f28c17089c2db447382ba3f7a02dc60b083611cc65084730c16104c02d8cd507fe4024702845f00d2102c262803f1b5e156474b44738c16106c350862d198e182c20983ff19a6182c20986a10c5a402474d847308ea016c01f8069081613146ed8e979ff6027a669c6a10c5a334a4ffc77b0de11a8602d860b0836104c01f83d913fe0ffc76a8075081a12b42d08ef3013e1e4c3c5878d10e6209c3508e969e331bcc85b855e9d2f332466284610b7a426c74b912a8d43104c03a840b09ae12b42068cc50b5e117c23e85550aae332c49c90670c1e181c350876a9de7104c1ff90e69dab182c20d8413082a27fc1ff8cb29a2b3bcc04f49ff80b6182c01f809f0f1a209c4ff92171a2911de23084769a2b27fc3058c7b882a106c65949ff99aa016c01f8c7b013e1e2c1ec8d1513fd3a5e29285fa93ff40244ff8dd89a2b016c01f809f0f1a209c89a8cd519cb40247444cd5a3f6182a669d0ff0c1531ee30584150836016c01f8cc7013e1e344138e6720123a6c89a8dda98e711848fc4983a06242aa350c4d109ae01d427586a50d42103452085af15da0bb2305c60b1bfd1e9622e89e28c17016c748803f013e1e3441390e31d2618b401f809f0f1a209c23f847b13061b242aa845f21561e4c3ef8e5b00ea419c13382a30e663a2426984110c0e183c30587a51d29297e18282ec90fb109443e49cf8aba11fa4e1c517236d126603a840d20ce089c84642c7858e03c21ffc047121109ae18e906a80b739cc02d8d0b07fe09aa23bc5bd0bf90ffe20d8413009a242465e426b80b611dc6ff826b07fe18b422f8a5e87ff09ac1ff862d007606c41ec89cf1d1a47f42e090e31386209c41588250b16162437287d1101a1f7c43984992241273e0ce90590ad240f48ed91eb00ae01cc23d828d10520e0c0d981e9022a4312135ce0907fe09ac68a845f07b211ec4128e970b8e47b2135c3ff00763a2c68a819d20b215a481e91db04d6015c039828d08f60e0c41481e90366273a50cc5c113850ffe6ff8e9107fe18b41ec8e8908be11ec41289ff8b8247ba1ffc5ed0a46416481e80571cb618b401d845d10ee209c4128829101a20540d9912107fe0faa4c4c57513fd11de02d8d0b1bfe11dc65e80431212109472d47d9816e) (ReplayFast.packedGroup 6 0x6cc3c58ecb0f261dd469a818520290cfe01f809f0f1e06cc3c58ecd0ee616242c588371e7e205401f881f1a910aa601f809f06861e3c0d98837094e1dcc2c382510f261ff414b833f055201644f184a51c2639ac15d881c855334d46b28d4902d6017c15482bb0949103e73489e31ac50d0e0408297007e34a430e8dc6831f00fc04f878f036620dc25387730b0e1e2c76687930ffa04bc0c78421081e15c4028803f013e1e3c40781b30f163b3441b84a70ee6161c6ab80591f7a12941a18e88881f1084128840f00b23ef425282bb0f5a43cc74f881d1c35103e2e986e91a6a2ae45c6434389a612b428380e314390cfe2f6803f013e09443c989052076358c69a840f1ac9063e01f809f0f1e06cc41b84a70ee6161c1288081052e36dc694805912fe129415d809f0f163b2c3c987fd0eea05943e69015063a0d0c0c78215067e1b3c35c486194be083a40fc05f0f4a47c407f807e903b05ac15447a5902a0f64233886123e2220c24b90f10b8a207a141c4210911091640e8232825f04bc65b812f007e02046e5809f0f1e06cc2e082450f163b2c3c98775052e094470b81858f9a0c741bd818520f6002c0f7887e848b027c3c781b30f261dd414b824d0496002c0f7807f0232094443f831b1c2d04be0978cbc8427060c3e6412f825e084c14b89f3007e027c3d282451362396a122c03f013e1e2c76587930eea0a5c4f987a503061f3412890671c25084e097803f013e1e3441389f30102084c1228479102235946af82830c721bf430a85d104a234d40b58d3501360c9c18e817d1631084e0408297227a34a2097c03f013e1e34413878f101e1e4c3ba89f30102099c10989cf04fe0a141408ddd0b82092c23c800b1d3a3e3c0ed8da7045a04ba4e7c09f0f1e06cc3c98775052e34a42e0824d0496002c0f7807f0232094443f831b1a69204604f878d104e1e2c76684631f6e32040dc90d6825f204409782ec910720547eb91f090cf00fc8244811859204fc79a47cd82ca1e0e18e907b001e053a30ed06b13c50d0638a8f5485531b3c1d08344848b18a44e7423d820a0522109c03f08c6220c04f40bd8dd62b2c3908727172d020604082130826091405e806923fe02ec0cb823c817b020412290670426104c1a08c7b2422423405e42458102084c20982a9050209fc73782451e710aa60408281050a09fc10984130682187420985d305524074908889300ea10340cb85b305da04cc32e8661078a08fc3888e830aea1a947ca876706320d9437342a98836219c30f8cc884270204793808105520a1405b906f20ce476c109863b2452110430986150b6a198479c870d047e3572109c081055231fc0cb828520de02dc1098d5d047e0bb2109c08105520a1463f91db016e0d04109861b14d231cc15c42139d06084c74f42a98682020415487830f9a3bec51c807303363a945348f390c8620423e6c0810f061f343218577211a0f2c140827f013609444f08f710a061a9488c47cd85520d047524783855202043c190670f9a08b401f8cc91cd2017c0ed47cd81021e0c8ed82a906823a941e582b90c361f3474047ff902a41e23c1c2510552099c01f87828f9b084c74e42a981020aa43ff8efb147201cc3e68c73847e24623e6c081068228e477d807314d2476c83383d904a20ae43218e6b1d3e388423387cc94d30f1448c47ff81020aa48ed90670ffe09445344a7585fa1a62534c08123b60f644f98e7b0f9a385a154c3410102026c13f828114d20aa474a83cb0aee09444f08f710d4a3ce2534c26704a200fc4f990151c2d27860ce89e11f6527ce30f8c7293870dcc35c423d847a39ba498c4171cb51876154919a887710b47f0434181020d04389843b050a02dc837863b20ce476c91484410c2618542da86610e1910ee30e808107b20e6474e893120ce39a4232851704a210ec70f4931807e099c1288783a02a387a30ec03f0b7a187412887831c310d060408931050a02dc83783410c363ce41e28811847e0ae21a0c811007e17041a0493190223a04408803f0b7a18741a0c2510681204604086291022104c7f088678836105420983d919660e648338075081a17046628267050a16844e18cc8902318a40408811050a419c8ed821323f211747304811902218a4040821307323a72408c62918e51f3628b843b82ca10ea207c6cf24150e6681e856923b601cc14081331e720f147d943418f06385a109c45f23f102f666584171cd50206040841323fa02f42b984910c763a4c6ab91b7197902f605e8e72822f1eb410740bd8102106c20991fd19790076012801d011902a6037840e810309440408297007e02f405485ed0c76355c6cb8e1902da028c2b9916b0922396c21689e3197902a605e8251010202a414b803f0f9a045c752906b199609042168e6e822f365c08b861d1d25045e01f81171022387a08bc03f0b7a24c470c40bd84a202040548297007e219c05e89f30c360d049158e831c42028c83a878f0ee609d413b81b30baa084c02c81171f6d0d0601f80bd13e6186c14b83d9242e29a470b922d01461e4c3c5878f0ffa06cc40783e90732084e109824106810e6602c83991f6d27ce8628e1710223a0a433cd651a42354469a92271023170449847cd9aca34846b1921f1a690a0e8738d52842732dc90b8cca817b364c90b8da88103))) (q (q (ReplayFast.packedGroup 6 0x38a402e85a30c3e118467c891d0f1a209c23d9135082612cc71f405d8b46187c23085bd094a0a5c1ec841b0076019c23d8cdb104e203489083eb095612a42c4881b02b6187c230847b105206cc41380850dca017435685d880bb35b402e811b0106091406945a3894a32dc6828e2f0b7a12941ec8067203a364c4338e7a86373744126ca69160e093412d831b08b23ccc2c38e731d2216f42d1424d9ce6342c2d2824d04b23862126c419052e09322d2c419006e3bcc74845a38c3e46aa18dc5a31c6d09e62cd84571e6509362e3805f08ce00dc89387930f161e3c3ba88150366445403f85a5023221fc13c831b0499168e1288b070b4639cc12d80c70f8a3a422d1c5a30ff2342a2d1c417160e031c23383db094a385c6828067240e1f9c3d18fb50f1619e440a911523e2168c42a47f98076105c04f878d20851f1601d841707b63e748d3858b0b12209c41286e5101a1fe440a85d9224247c435684970f891e2602f88770f1235b2583cdd11b2e2c1c1308e73094a32f402f84191ada06cc41491a71d21095e12b817a98ff129c885424585e60912639c54f09ba154a583ce731a1612946e88cbd083240d46cb4ad59f0e41ca0c4c189190d2ae620c9034950310647174a71882e40d2534c4a5197929062528cb4945b0c041194a1d809210ac48445f18a2e06240ae846b100a0274008878b0f1a20848f788270a7217c489a49f3885619124f1c25713c305ec72b49cf8aba11f2441c4151cd1219e2358d2490c34854682483d82fe07aa252cfe5094a2762361c105035110d61c281a887d315646cf424fa0fa027a11fc15d1931054e5948b1b0e4a2cba0a7c14f02a6003c21c824e847301646b640fb847e08e417640c981f60fa441e8d57031e026c14b86c31ba2365c0648167197a10d4739842d163a09640c046c3831e0a5c6cb80c9197a1b0c0a182131cb601bc68e46c38d8639ca41ec3e9007e186c32091eb1aad20460b38d968f4b155c6ec476f80de108c20543e9831e3a4219fcf65044a0bb2064c03f07b2027c41b878f217a19e404f878f036603243c5411d830e02ba064cfb700b242a4064811d208d0ace06683e881f703ec6ab82b3230a0cfa361c573085a124219fc33f1ce610d601f809f0f1a209c1098dd11cb611e467243438f76143a19fcaaf1ce6084c72d42b39aae03ec063833f197a1904229898500b21e2c766834304b210d414182b2886b15946e88fbd1d110d0e2b98eea867f32f40638d57102239ca159c03f013e1e3c0d9878b102a3b2c76687930eea20dc7db833f1b8e384c0b58ff1063a0aca19fc03f21520bfc02c8469210a44548098af901fe085c1bd833f05be3ef4361433f85fe016463e80ab042a1e92159c433086a2a0213ac569233903ee0c7803f01f6011413a813d068639fc216833f011a015c0378e6708d20acc6ed809f160e1e2c1588ecd16ea06dc05542b38ae60acc2484343831e084c8dd8e66842700fc04f878f101e0fac3c688270f1620547668837218a084c86b42778b8e0d0a13ac18f1ac103ee0c7803f07b20a5c6b08cc71f6e261402c878b0f1e20dc0d9880f21520fac17f8679208e1dbc76880fb04ea09dc43f4811930a00fc40890fc8f4b03f41bd8f52887711b4820427da012396a109c2130f49063e13e81470876063a40fc241067d1ae601f8fba828f094413e8081031e01a40a38e171b9605ac35c414784fa063c843803f103e027c779878d104e11e40a38e9c903f09f40c7806904a202046db824115e235bc0b686b8831f061401f809f0f261e2c3ba8ecb0f9a05ac0c78d56903b01bc79247cd84a238623d2cfef21b6404c57c82191d4e20f442046b9807e028c3c58ecb0f261dd480a8d910f0518761c38614894b09fc1408fea881f10b42464343807e42da19fc42d22910aa6216912884fb019c65e421395f217d47f7418f830e1e0a0c5c051004a01c4516412f8aca1242033c12f052e00fc3b98837013e161c2c585890f261e2c3c787750366019c0c58213031e25fc03f822d030a3e3c08c8d8d0f4a369c433863b050a02dc64b8d9f14720ae400b802500e2068c4304213807e027c3c987750102419c1338dd12016002c7c78d96831704bc033803f013e1e3c0d987930eea20dc25387730b0e063c4bf84a5031608b41648e930c760a1405b8c9714720ae4038838505d9063e00580571df6099c805418b807e027c41b87730b1616243c5878f0366031c0c7818b00fe04643d28e5a831f00fc04f878f036620dc25387730b0e1e4c3ba906704ce409c833828104fe0f7c028809900ea325c449807f094a0454164900714e2475c06d8ad507ae00d20c5c03f013e1e3c0d98837094e1dcc2c38251018e1e2c76587930eea16242c58081052e36dc0c58dc700be1294164818f1bba219c14280b71bb23f8c51c418f807e017c03f88150f4a03fc8f8418b8426224a033c03f013e1e3c0d9878b1d9a04bc14b8067030a063c13e80591f6e3e3c08c8d8d0316278a13ecd21206a35220c7c03f013e1e2c7668837094e355c02c8fb71f7a3e3c08a8d9f0aca467a0c5c05908de062c13e80ac830b02046e84067807e027c3c781b30f163b3441b84a70ee6161c0978297018e09440c783430552190c19f840f030a01644f18fbd094a384c73082cf00ce1bf452090f50c29061601f809f0f1e) (ReplayFast.packedGroup 6 0x94c4504bf99c32057c6e848a186121a9c872838714fa22848818e9523e62fe45fd871d17fd304e18482d1027a0c2416880d9114244ac07383b91b1203a410588f322222c74540c89918262a04714513d863a061c5dd512b84a62632893c5511782386a892c3dd224317742cf511d870e297a88cc383044e297a881c3b7131943f609d82d082db05b40b18cd682db05b46cb50f585a2197c06250f397ea2fec38f8bfe9ed3032469e4c13913232ba5e5ca2d0cd62f2a1f9ce731a16396c1f98e36981f187c7494bcb9ed21a5a5e1c30120f92f065e08bc3181e14d460e4bc38a5a14ac6094bc197862f042948bcaa1d701cc05a427f80e609fc05d493d860224f2873c4ed081a136a86bc0e7236131fe2098c7ea18f25242a550c5828610ac0494a8d80de050c5465095828601bc2129094a17b182414641c78832071a21dc18d08753ef67678fbc9f4b00fc7d28fbc8bdf17bc88a47e580761f944c250bb88c646e484c50b7831a3d4a854c069016e02340478b5b020e459a84ec08906260ab412350938d3e2caa843c66d0d3141f62fb871d06fa1a643bd86f4a0f71af438450758c664132149c21d05253bb604c8eeca0d7109c246406780ce0282824c3610dd1411e18e8e0e8ccb19943308520a08b1dec8575017863a38827d0c3dd202e3e82821c455055141060cc903f833e08ea81ac6150c22089c2da454180961502819c15d206517c62ac803f0be140ce48a878b21d53f661c283ce9f3f1e347ec4ec99f3e3b2486a503188a2109c8944f59802e266a78ac4a71f7d3b8e07f8ee29993114c6644ed98a9a154428f8f269d2f1a3426186651e2931a610e8e9687630c1c17643ad87223d62169c3b105a60eb262acc5b18aa31a462c40a980de107c0248ed9011e138c8e480a8a04b3ef481c9134a03b012420f806f012140660b38d7c9f2715d47c94c5b8dd6316a042c33301093f6601e8fd8849b06c41264c6f87b631ba63dc62d2249226663d921087570db41d5459388de22620fac59303e932b622a91a48cfb19f46564a5b88d2296a806c58b223939fe73f89d8a00f1af42274feda2d618142a54feb8ae242727f4c4250c891ffe2958e1a8f73106423285171fb2204c3c5852b0ffd02c6136846d0322004c3dc8799001a02c27f2c56d159d3f8e0498ea91fc307fc0764fdf816e41bc79c4f9387923e4a23bc61f08ed3ede0c181910a9e386a7d9c5bd08d64732259c4210965084e20a82129d0b00fc20a898298e33a1489941f583ea16b46384f9d883a03da7cac8f705153e0e30888f7148d3dfe2168f718c7a15c48264e6b882e1fd2029c0531cd53d962288e6e9ea711bc8064f3580923e0a754c01b1d513c9e30483910e153c965ad828c9e1b0e0c1c781e89da331a462a8c6b98d231aa62dcc5b18aa31a47684c5b8e3a1c9438b8c5a9de70e3c1494c6b8e6231aa634c7370e4231a2768c71d0e2a315a634c72d18d13a5e1c791d69cff050c21680930ae61244156821d1cfe0ffc1454e7f87060e3c54a4e6b884e39aa737c42722a539ae25e899a9ca33fa43cc4e1f82ce1efc48e4e1389b614226d4c78d130935761428d5c9b4309b47bf4d9f8fbe0a8a0bac175078d364e1bc877b1f1936468b890c682ab099c0aa4d6d83063b8269ad1b908f534962b5909c9a3b0e947704cf788421232664c633091d160e313846108f9088e11185830b69331e0c390128fef03f43fb9102995b0bd406782c2994f15f48224c2b9856309c38f8c16820f041408380b499131c545c24c87817a2e6a638c5cb0b09300e27b909297e746843cc4b5b9df60e3c05a4b3f9ba2204468544a18a76113a086c4a1021a0312583cb4916860a7459f4b03a066470a520c441087e21fe1c383810d8d001e3c6809f000e40fa433c0750819215622c8f0c905b168490747f9a1c6189c41384d50fa21f9e0028ee48f8b118c63e47c3894a03223c4c45b1e1912ae2558ffe8caf129402d45d98c6a229a2d2c4190f11168e5ad8b6506662e12254c4bd22150fce20a80c884af116472b8e8704ad0fa6812878a848b0c7458141c7807a195a0a3cc0306662fca042c6772331020e5b48b5f065a2dea02ec31b00ba396a033cec521750176685805d00ea019c785808300ea12942568413028e32aa041c0d31c6d0176033805d0bda021404184a518f209144128d1319ea16f41ec8fe6810b17b404184a5010a0fa4413878d038d0fa630f9135198902160698037010a156471f42458c3e44d48d3841b19ed071e04f803f1955034e20d818e80cf0c6c72880671481020e029807507be026406940679a0a01d425280831e16019c25640d3897a10741f9840d228a3bd477b803505ce3a5c4d8408382ba00dc2de809d0f163b2c73d8fe700223f7a033c41300ce38ba02ec05d0636396a02ec0831ce6017418d84a5191a129463b841d0c3e129448e878d104e44d48fa408380ea017478580831ce6335c01b83e9010b40c4895408380ea0174785805d1ce6020c08d8075083a10342d0808502b6187c895882b105a1f0c43981c71b4211da042c5591a11020e03a861f123a1e3441391351e163a2202ec31b094a168c30f805d010631c46448ca7123a01d43c68827226a469c8ef8cac8107129464884a51966187c252807518f2063c48e84130f1a47dc413913480bb01746c2805d0636)) (q (ReplayFast.packedGroup 6 0x2caa073c41b23f1021e0ff830902ee021c17383cd01ce04ec49f433591d2230414d88ba81cf0c240bb808705ce0f342fb8a7d10d20cd45b88a7d16de1d7c53e80e71681236e355852d06fe3c62073c30902ee021c17383cd03be29f45b48a7d02ee0c2404382e7079e0f340d881d3166619d438980e7110a221c4478f6f108a212c2b1855f0a5a236c09d90d691b70c240bb808705ce0f3c389821114fa2dcc3a58b6d0c5a0a6c31386d116a2194c88c85a716d50cd6434830902ee021c17383cd0ebe0f3c38981d311b619d419a889d1f0e052c4a681770612021c17383cd03a62cea4a6c0e702962cc246dc30902ee021c17383cd03a62cf40a5875e90d303a45c9875f061205dc04382e7079a074c53e80e910d230d40a58c5090d31d7c1848177010e0b9c1e783cd03a629f407488db10d1237e296837f2305236e389866b232a221c4228b67066b0cd48cc48699866052c61c475f861205dc04382e7079a07640748b1f061205dc04382e7079a07640ef88df0d92236c1e7871303a606c453e88690ebe1d2c591894d16561a5c447884b0ac62ca458884750a562c742768b20929b1b24434871303622cac34b8a4b0abd1d7e5918b2b0d9221a43af48df91b605dc0438a7d06120b9c1e681d3079e07640ef80e9165a1d0c59189671781236e1848177010e0b9c1e685f78d0a43f2226ca4b0ac10fce4af88df00690dae4a6894f0069021e0bb836b127e236c2fb8087089a0fcc0748967963e19bc59548db8ea6259a347c069017517de0bb836b0d1e17dc043844d07e6297c1c2911d14fa2c8c3afce7d15aa2c62347c1df0eb20f4a2fbc3f3010e1134595436b810e11341f98a5f070a447453e80e904160dac2fb868f17ee2f146128c07184230542968869177d1a3e2fb836b010e11341f98a5f070a447453e80e917862764879875f0d1e236c60c49d981d20fcc043844d0bee27645e1c66d0cf2302a4ecc0e914fa447452f838507e6021c226836b0bee27645e0cb191cfa2cac56acbbf165d276660286791cfa2fd23afcc3113b2306c5df8c2c8bef0dac1058087089a0fcc52f8385223a03a428184ef11e615445e090d31c7d0dae043844d07e6297c608911d02ee29f40ef852f07a61c4c3af8b1501d20dac10585f715aa30946038c1f1842228c43489f695ab2ca41b5820b0bee2cbc45188a71f0e423a2fbcbfd18622f946118c29185a1acc2fb8ad50de12efe38f8bf895ab2b544534bbb965a2cbc38a8b2a92cf04ec1e948698cde19d4616444d83b24622073c30121a1021e1f98a5f070a0dac608911d14fa03a4043868b20b6098437486e70e261d643a987570d5207fc4b3886901ce2efc5ee8c0d181630245e9844d042a0c0414d9175114d259e60e8bdf180a306460b8bd50cde17dc4ff919481cf021c13086e90eae1d4c3ac8a5f07e60e14608911d01cd21a65dd8bff17f614b437988a71f0e41cc8bc8bf7040a2f3a073d05b03fe2cac3378b15165e39f45948bc31625021e1f98a5f070a44740bb808707a607640ef830902760b440268685014a426c5918b2d01ce1a3e3958719185d039e73e8e8e810f297c49c808701ce03a47b5886907e60e1488e820b12ce1a3c7b5909b01491a3e0748f6b10d21a3a4eccc1b179214b4618468f8d1e13b45e08e8892cf13fc347d0d31c6d021e1848a5f12723dac4b383f3070a304453e814913ba10f4347804d012e021c0fd80348d1f0c240a489d905a21a3c0748869225514be0ef852e9cfb2c8c588852d165d34ce052826497eb30645fa8c1d17f31a5c59bc77b06f1116e22d85ea87e70fcc0ef8bf890d3082c1fa43f387e62fe2005c00b1cc50fce52f8385182244740bb83bb027605641f9896702da0984553804d014a10f40fd8a39006a015c84d90d71cfa428c59b88691a652cde84d843f02c6388470d8fb70aae2cda73ecd8f1b2a347c6cc851708c639f286bcde102c635d284dc43f0a9d21964328e1a812b02547104c118706297a5e3c0b505152a261048034886b074c21a42258706089452f49678612036487a48db8e2a3072118c079046122863958c2883571ca48814177856205dc34a909b11b60a5c07488a082ef2a2484d88db02ee140c27f84ed0356447453e8bfb12ce0e1418e912692cf297c0d5c8db14fa426c0bb850317f625a44b380e9181613b460884ff183204ec06382e703e6439486b871300e606ac5e38101108214ac41f88a906f230bc3a18c2d0cea3f5a544d09b11b603a418482d10d0a44f40a483b701f62a2289ec30905a21a140bb909b11b603a40448a88a13707647b5c0e302f52a2614b88a1854e228246dc25317f2233e09d816c87e7025c0b6417782ee110c8b78097119e22c415a848d11ce0fcc46d8475145b2a2470b43f382ee45bc458809707e522865898b1f162a2cac10a8a2d060219bc7b5488988de16f484d4177856a05da0b6c16d1c310fce0ef898c84ff14d4444417791421a3c53e80e906120b3c479817704a609fc0ef913c84ff2284167865f018a0c240748a7d11421a3c167913f03a60edc52f827f11e6124412982091b120fca89fc17704a623cc89ec149167e12940d5912a82ef0764129817691430c24168813b114144ae8698e0f1b7e44f469e4c139c1e059467c48a198262282615cc2b22061cbc38b8c1ca20730b439a8c1a9143) (q (ReplayFast.packedGroup 6 0x2aea86bc96d12ca1ca44b44ae795ce2bac39a8af295cf1cbc3958ae6a1a704ec07950c7a18e1c943988afaa18f2bbc38d8aeaa17f23b439488f0a17300fc85ac26d1f59428e23483428f071e643da87d10f05427e019801f004e00c48b64f31888a3cc27d2c0651f491e5e01b87968b73087c2dc508f91ca17cc47a425b887a007c052825b22c942361968e20a11710f400f835d014941ce46688f106722312830c62723c9417e1ee83df20bb2a049024ecf8c4e3a9260acecf130905ce0b9908a8b2f115c2cb4a8983f62a22480c0ff0606240434c48fb85ca23ea5fec8251d9a09ec85a4147828e0cb419c8bfc946b172460a40ab88ca01940c680ab1f8a28d24f4c4530c7a27a26dac06f084a3f0a66ec047197905a66da8cdd02d605a466b503f8ae6374280ccdef04da35027b4cf691a610f5e1eb8ef5041d403e17386ff0b6534563108bc304e6000468a4fbd9f7a2472736c491091e13ac736500b8bc21d3c3744c638626318a16dc529125a3c6c8c182db2171401633586ab0da93fde1c281cf07993f8e0678c1e9fb70c3415b87ec9f6f1c543558ec09f430a7c11982d9075d3e261cb861b053e2c1a6dacdb519bd33b635d86e699bb337480c8cec99bb36d466e4f6b870a0e0c51c4f5181fa0dc41774f2d87060aac1ea4eff8ea628a2094c0ff02513b1e3aa89ca8f6717943d9435587160d52761c5750f593ae61a884929d1f01147f14961861a2582502c1d9140939fe18682b10799395e18283570799368608d90ee907f0bf41d78f89210d1ea685f80a08ca30c0c38f80ff200a1ea43d88f1b112213243288698899b1a0c51442df85be20fc2664d81a00e417200cc029003203b2351c2f50d4534d67ed80ba983f0bd43be4a9581a203344834949983e196c514437b84320dea351c6710d4525061828357079d1b4639485d5232622344438853108a163432986d08edf250490945858c22089c30a4223844616d41f18034846f0dbc10a82f9046d10d608284348a0f3854139846f1fed0d0e1368da10b820014000824b1d8e44e2087cdbf003b050c2b9842d012600747808ec5068628847e1401d9a6a10b40a180930ae612442868929021e334c863875d03d61dbc31b8eff0e9e141c34189491d86007473f823b152a1b1c6c085850cce12dc75c81731d1d360621681430406024a087c047021d34d62168143012634d432f8111008e08ec546819f09b534d60c18573085a12440a18e7f1b02423469a84e10eba07ac0ac8e571d8a3c647968e5b007e028c3c58ecd2026355a796c1591c4a379c7bc8d3a9e3301244cd4ec5808e2a3272bce570ae610b42488d811a6a1d747628ed1a2b6342a762c1430ae607ac2b9842d1d7305fc22a848a8163145c0584e579cae050c2b98d81085a124469a875d03d639fc0b981711d1f342c6ab8e891cfb3ebc6cb4e57828615cc6c0842d0222334c72b80929a6b10b46c085730222334c0a180930a1e126c7b28d3509b6395e8b4823a9b0304442b9842d0286024c7b287bb0a1e126c69a903f09b534d655784c2868715cc66982e705d207a44c48387125234d432f849b068534d62a784da9253141c494850c952b0e041c58a9499a710fc2454c63843a07220f6c1ed0fb521e62898878849f118c1274c5398c2318c3968c5298ff10942d6914098a318143b34c3988be155c263c09f098e4262114c5b71ea208a477d40858e56021261ac313062a1432619c305061a083a618c65b0b3d30be36c86dd141930b631684631a6930a610c85f91d4d309608490e698470dbc82a47fb83ea1fec3334c218aca3baa5b9c5bd08c609ec440800500022dcc805486d9dbe218c4368ecd0f2a3b9c000809e983f1d1c3854c1d884e03da604c03f1811306e5ad81a8983301e42d7840c982b18cc30a4c118856403a606d0e31ffe470a605ccd3013d30263fa909e980f01bc2128ed68fcf1f9c04f4c058c62285a46dcb1316520a7c58d41b983721c6446d42c1867a034416041b585fa06d482f4bff837a4152514c3110d4d287e1c38a468ee30b2c028877093a7070450f906091530e3c75c41c9871e072215fc67706720afa44fc51f0a950d961b28f2c824f03fc093427f8a6a0dfc13f9183107e22a2419c74306b60f3a3f5c68513a512be1ad8753079d049607f8495019e132c514812486ab0d5450842c18cea0b043f583751066227c25786550da92fee07780f3059605f25fcc41722292fde072814897eb16f4237877e97cb1fd43c5412f885a04ba5efc42d19592f762b6848e94271bf450940d59fe631fc06a4bd5a20a027a207c455081d2f4e62d8ed118bd2f3e0eb80b4979310844334871806e21c404f4bc5930a3b1476f4bc384e611bc8af487190e210c23bbcedd0eee44e25e0c8f517271c844764b739d8e43025b5c24121892d9e0b98e5696c7118c6d04b4f806e135259ecb63065a2dc259dc54907260444386866309b50dee1bd80fd05dd165e2cb8fa08a8b15145234b33972e2e6438a8b9a95ab1cac34f48a187c20f7426141ab914230640d58c1691432284616872f184d228639a88a094fb27643f686190c8d297e3638a0c94971c545a74967910a259a4ecc383055e0f524b3c3010d39257e20b8e58929f0e1c3a383d4929b33d4434cd8102ce36ea3afc417031d021e1ab80868bef05746dd41778e56) (ReplayFast.packedGroup 6 0xccc3ff4117822e0bbc18883cf003e00c4158835d128245e408b801f06d6098c0b9864c86d70d74177916700620d244c9832b022e439c019801f004e0edc2e986c112860fcc4a389530cee1abc1f386d706d6227428186351fc623e2360c61b087a0f7c360848b0f5605844f88d0319fe074c20a9171029628523d5cd8b19ae3a146c746c18a061b021dbc993062206c421e83e30066007c1ef820f126a1eec32686470cb60074123821d22b23c4424585230a0613ac1db86c193e2365a1dbc8f91286254c4ab80cf0f550ac608b82ef06220f3c1ae894122be459c1888e951452439434082b10e5e25948c28d9685632aec4ad8a95156617546cc41179d2a024415a85ab076e0bbc4a482ef07be0ad422382a70c26272401982b1022d16ae577872f158d08de11b88cc85df08dc4668e9511da1cac0488033003e009c018916d1d2a1cac26681d7116e23d40a582ef119115ee10c88c0899b427c0ee88b2868f0e041828347079d0bbe1c389e6812302444788e950e2a23b216fc30507020d1c1e84129888e11141c08a5e81231bac74a82ef012204a427982df06de133450590e707be139c27e8501155a29cc49983e705ea2b4c8ea89c9137a049456f436f89e60dba266ce950e2e024409484f305be439c1ef8a0309ce13f42808aa514d624ac8c482f523aa27244dc8adb024b01f41fc812485bf2a4c38b8a8a825304a438b8719157504a65758723158502463758445003e00c404881290a0613f427b893309d62b0c3d68a93155a152c50580f30a52033c6ca41299326024416f8a728123264c17786eb1d2a1c640948ab309e60dbc280899313fa13f4279801f006203cc2798a831246033c53183df09ce2a74048910307f23632048c01f004e08b40488f5682533a5438c801f006204a428184fd09ee247c3d68a7f13f203cc2bd41299d2a1c6417781290b561b042668a7e8d830bbc37584f306de140427984e714f6007c01880f313260f8c1ef86c1135e0adc49a8a8707f236344f8895303ba4592360c033003e1f6a2d5ca6109e62962094ce950e320bbc87383e7025229821b7c447088a007c01885010d0a28343638381068e41a407787ea8253439c1f386730a021eb4273891313da29740678129106a43c2094c3750f623f8c094832b0362454a177c6eb046e439c74a8a5114aa1c5c2798a49146e264c27e8a4307ce28ca11bd0e71d2a0e5c11b86eb0e36295457990c709fa13cc4c98a7315260f9c5694237846e23c216fc7ad15a6439c019801f07ce2a4c34187bb041d08de74a8733223a08dc16f912722ea3c9c32d87bb15990b7e11b911d21ce13cc177836f09fa3acc4ef84e70722182479390cf0e1e196c35486c10a4614043dd85ab130e0dc44cc89af150e245c16f8a7a93330f9c4d98ac912462a7416fc2f9042e03fc1fc82de8b5726b452c8a631226297450a8a6705f2085c33a80ff092a0db44d2436f85de3a5439890e72312467a177ce950e620f8c1f083df23aa1a044e485011326431c54589b912562b6c2738f2b0cea0be410b8aa5144603fc1b6832f05de1f8c2d587ad140508de88e8e9521ce26641b784f3167608dc86384fd1326277a11bce950e62439c22383df09ce433c8c686a90a0213f411b89c91326184a11bc5ed046e29ac4d68a5914c629743028675092a329c5334237939a0f9c4eb89b3124608dc54e49cd939a26bc48b8a7b046f0a6403e80ff046d2cee87391d509fa277c8c6865b0f75277e53b8ad707ce2a5a1b7ce950e66439c1f183df224e275459d836f1536277c8ea87ad0f7624d455989f90d062adc1788a7f04320f9c5308503123e03fc88749df9d2a2b348ba4999a23a3a54399899922ea27544c789df159b2b344c98ab2959b161c0198117803e045a4efc36f1d2a1ccc87383e307be47543d687bb126a2acc4fc8683156e0bc453f821907ce298428189df123d26668ce899893bf419407e8eda9333447474a873107c60f8486389df133213cc1b78a8b23422b348ea86811372140479582f9042a0a644958a23036e0cbc7a88c8ea3433a5439890e707ce467e27e8a6aa33b44748ccc4fd11a213cc87388d507ce23844c9c5df22dd261e4c983e7130d0dee17d83e307be3d441bd821511ca24d445d435186a2081a8c6c3932345462656683e71515447688e8e94952b27e40688a7e93e32a544f880cb122d461654580d1140529568938a5514a21c6451f5179a31a03d28bad17515d61cec56151758e621ccc55d4afb8d1643f2579caf30e5a1c8457d517192f603444c3516f87c60f74340859e94cb19fc53251678d0622828afce95003e00c407680f503be13ec5734a2b888e18761c1861c944f289c3948a2aa2b7422c8a9c2b507a5453e1c1828aa293007c01880ed09ea03d289fc43d1ff613f4246511987c60f7c88c505d82da22ca791cf2320b92f3e0138bcea27b2a3c545871d152d3ace1f183df0c0e3aca895c2171ed9449e8938afb0e4e2b0a893c7330e362b1a579caf70e362bca80cd01904f609bc695511d8e5a23b288cc6050b613c161718f04a2070f8c1ef8ac9126a26ca87ec6b514190afe17882bea1eb111c7ed830d13b21862879c42f09fe022a877c5030115439e1ee8e36a1cb111c21e8f4f0d4e1a042f5487f888e1114188887f07a142fe85f88e895cf2b9c55f8ac30e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158432a8ab7158e1fb44ea41278362024408b863708e20f8c10a83e1004e07a4093876707260fe4291903d0df60a4c33386690652024438987ab113223b434c888f1096158446e43f9842a045c04886370362049c3b381e90ace236431e83e307ba3d34825865b0b3e0fe43d5889910fe19ac3398ad091330c0c17d8a4c90ff06c43d580910e2621fc441c69911d921fe07f81e90ace06c41ee83e1111e3cbc09180c7098614223d5c90f125e242c481832f18450fe610e85aa852b19dc3358a06824f045c0488215088e11141f183e10e8a049c3638924824f07a41c58315087a122c222842d09d6091c2a582eb10fd045e04887130066007c0138031052a1bac093811707f206c42ba876709ee13ac8b688d511b214a43d5487f804e0bb4423c1af0fff087477d47ab85b6211c2af43f9822e21fc09382950dd602442228033003e009c01883f90ece45b43fb84eb11b2152c2948dce87f3045c43f88af07ba0f7c217807b01221c4c3ad84e509e223b446c88d50cd624040678832822f0a541f183df126a1bac22383dd003e009c1ef88e511a2417c04683f918c6186446085f9022e391a1fcc8e50dd60f8401383df116e3cc461288d907f214d47304127852a1aac048871307c60f7c49a8033003e009c018875d0ec2049c82f808d11ca23b48b6866b0d2e221449683b70fda22dc63188c0837f10f400f80a521162812093c0910ec21d7418682950d561c4c1f183df126a08541ee8033003e009c018842f10fe01ec47288ed22da22bc1818ad5110a223c4968f2f076e1fb445b88c1070a31a446c8529024e0de40d881bf11920f341a588b28ddf19ac048871313ee1aac0488713076e23f43f689030f5631a42f6891b0a521bba3f6c5f920e10a5604887ed0ffe024414a88f50e921fdc46681b10066007c013803122da06ec79b88b690ff0f741ef887e8fef00cc00f802700621fda43fc089085d0a563ff88f501221d1414a88ed119a23046118339106707fc46247ff842a009c77d821d0b5623d23fbc8cd22da070c45747ed8e9623d23edcf25051d1eae10e8ef28acf08dc1f083df0222136c2b392188e5710f41ef8413091a2262340c3dd07be1a022bbc5771ff5085610a88f101221b5c39587658c6a417a395c24104291b5e32186958482417a10ac8f10122085447682a720be190c89f42a7803e009c153421591e2085404888bb052e1a5433586c10eda1d942b8869120be01ec7b646c191760a5c1f183df0c72190c2d8905f11ca01ec895421581221b0410a88ec8d83007c013875d227e417c153d0ef011d0856048871311760a5c3359195110a24b415a82a711d2230410a88a31eda23d403d874d1ff6417a348c3e307be085410b88c11d6a239211ec4f909da235446c884121e222dc063823c8d0b25f4199897a8d07081c3b24681885e18d62b88ffa8b8b06c44ae45ab872242f2257c03b21ed0b6e38c82da88530e1c41943f3861612ba094c72502510f4601f83ea876f1c6446f437786ce3b1a1b7c21d21390dae3ac9048863f19fc77f42ef88523c62157c38714d902463648090845700dc52d418b8b7a40320a5c073031504a630d8c6a80bb06c402e412588d6171208bc8831d0104161f183df1269032e47880919d2a04940488033003e009c01888ed0e5645b2048c0cb09fe024447a8237020a045c0658fdb090e0f7400f802707be0c7a065c0cb020b3a5409290be8197049411b81170122439c22383e307be032c18682b71fb624d479683d515ee2b8c4f28385070204a43358219134628bc08289df0d22283c17b87f705dd041615b830d0b3229f2065c125046e045c15888bb11a244641c390e70066009c065830f09d227643f6822b052e0bb408288ed0cd613d40a582af1e36259a157cf6d082e236445b896b11a9032e88c88ed0cd60c04157821506d61fb41e98305115e1a744438a990656231460f835d019622ca1b5c2971e2622ba157c66b06d60a5c157890313b6085c789436b8fda0f4c182832b06d63d6c4e2436b8fda0b8c1c390bc85df13d449b4173932613f416f412582e613cc11b8311022e0244873812510fe0f441c38a0d0d0213f44ef412582e613f40b984f3046e024487383df05de0dbc5c789df152e283c8ea89c909ce14044e08ae3156224dc179812485df045c11b81730622253c873825909e645bc16fc8e111a20f9c46a41739d2a05cc08b8237062202442d5894f070e09441e84173846e045c0488e95088a007c018817305be0aec1778ac7171e140c27b893709d62a5c07980cf0a9635ac2ad8d9485df0c443f68fdb11a20e1c1ee801f004e0f7c281808b145210bc32d863b0e150b7e11b831105de02443d68a0e82e708dc188841302e60bbc4c98237022e02448738447088a277c507868305be297a177c237022e0ad43f64173846e045c04881730576104c4c990e70066007c34189df1fb6083a0b9ca29046d052e10a821713b5045e11b82ef022e13cc0b9814b0563024447a414b87660cac0ee803109e6077c0eb8311004e139c08982ed0422279c46487ad056225ec0a5894285630ac40a588b68563254c49d88f906ee0bd407e8edb1fc505ce0ee8031003e077c077843d014a15540b684cc822f0bbc048844507c20f7c08b82e9070e0e141c0812907662b1c51789a30a9e1a1426d8a0f1562) (ReplayFast.packedGroup 6 0x24408288bb11e20b544608713046e00cc00f8027006223b4180866b0d32221c4478891108a212c79482a7119a05ec459833b036a22dc1c782dd22da24843b381c10daa157c35485230e210b7619d87130cd61a6444388450e9223d41b98fb717fe235427a88ae82f7041445d8091046e045c47882d511820a9c466871311da19ac1808699110a24b410a802702f623743a488f50d560dcc37885ed05ba0cbc194c8c91d7202d414742dd91ba1d2447a871305b905ee08288bb012208dc08b88f105aa230415388cd0e2623b433583010d32221c42282150aaa24843b3832906a2155446688ed11921abc1b68ec120aa05ec6e288d503621fdc1718bf686530cac197820711910a9e38988ed11e219ac08288bb06021a64442892d022e0854019801f004e00c43a5876111ea45b41db88b702620de415388c885bb19ac1808699110e211480242a7887a007c15342d58e2600cc00f802700620a64466874b0ec21d7447a916d11da0df4180866b0d32221449683b723060ac609888b6854f0d2475c8d32846f045c065863d20bd024608b8105042a0f8c1ee83df117623c4048905f0c6e16c44728217046e37d46f58ca1082e234424388cd01221c4c5e588ed0e8a140c47a87f7138508de08288bb11ca085c47880910e26045c3ae8bcb11d904c629185290fda236208bc13120be045c11b8105003e009c047808b054e1322098c1170c6a08da08bc11706ae045c182821505aa0ac42bb813085630b7415842d5822e0c1410a83d3079a0ba4043836e8263041408b905f003e009c0458131010d045e08281170066007c107411791e2024408b833d020a0b5400f80270eca022c1878329042a0d741e6838306690cf6082801f004e1d940458329087a029409e8b3f11650ca61ee801f004e0f7c2bb8f22822f161c08b8215087a0f7400f83df065202941fc8deb067a18d43d7877287f308546754329865204140ac8587042a0f7412e8ceb1bd6007c013803f01461e3c40783d10826023c395433d9d2a08dc86b81611af205748af8dae8653045c10a8de1067a3a5404882b106522bac505896d0662081c513433d842a37841b783f911e2231419e88b2899313fc3b643f9842a37841ef9073140a0b9c5158e0b15b228141c383f886df041421e801f004e022c340848d20bd0ca674a823711c62b9a111c52d116d00b6223801f005a009c01883df0b0a088c30842d5917623a414f88cc822f23c408280910c6a0a9c82f4105822e23c40828203065105ee01387da820b080c478817b020a233447088e50ce63ab442b8375057e20ca0bdc447022e10f42f5836f02f6087410a83dd05aa473c02d8ded1c9620bc71842d591e2045c47081050ce617b404884470066007c01380310c2223943a3874d1d5a23b48b68fff10860b544438ad487f3423c474436f91e2024408b8634865323842ea88e885ef27fc85742d18a6a21920bdc117088e05ec30a823d11e223d446088e911ca228c453885d05a105ee08b88f1012205ec3a388c111d223b417b844707c60f7c0dc42f78cd60244389823d11ca1a5c4428f6f05a3465c10188e0847b0f8c1ef85b8837324d4309417b9182233408b88e9053a085422381050c2623942fa8e02822f045c478412784ba05ea08bc091022e15c409341ad85ca4422093c43d022e122c2168127047a045c048863d042a024438983e307be24d447288cd115e0c343ae874b048e132447688f5043a0c0c34c86ab0ef62302093c23d024e10f408b848b012208542228033003e009c018842d12220b443a284eb115a152c175821d1df606b447a88af22da06e445b42d18122045c31e84c91066024438982f1057e2a644438882847b049c21e81170916024431e82150626140c04484c91e1e0bac0a480c705a213e404887130066007c013803122da235411e88ed05fa434211ec885110e3c6c4cb823c85a3024438988ed037e231404388cc837f0bdc87090ae824f10f408b848b012218dc31e8471042a049c189850306de0224264891109da13e409d81bf0ece0b4419588cd11da06c41949057184607344bb42d1836210f400f82d1039a02941fc816d12950fe6476832981221c4c17e8699111e212c1948c23067622ca194c0910e26158c4ea42d1888a15347a687110cb60b44295832914762aa41fc89f48a5726044bb899d0d0a308a194c0910e2604042b3852b0ac20ca44248a8f146e3e1c53a4567947e2afc4fc83f98672415a194c0910e263afc41c883b153221242b08a3f057e27e20dfc0910e261d2c1e181d303b206fc0b6897112a624ec13f8956824f085408b843d0916049c186844501221d2c363854f0caa18dc1dd8027016a0a4c31e875d07c60f7c49a85670992024418681b108e21c4c1fc83288cab0f841ef86548d8f0854093830d01220f0c377874b088e1114363843d07c6007c1f080311fee02943338fa920b91fb61f083df0f57044426d477b8ef61fb2377c091024e0eec1e183208cab136c17589b68acf2a845588a9b13a2262c2fc852d1d3913261f183dd0cd219ac339859f15a10fe61fc89370a52247a1fcc4c901221c4c1fc8885111e24b44258567156e2b1c4ea86ab0fd9159e04887130ac5132657b8529157d0ca64768329124e24dc377891e865303fc19483f986061a62194c885111e24b478d884b0992)) (q (ReplayFast.packedGroup 6 0x233414b809107c60f7447687391d2a0534462868b21fa1dac31f859f11c21b5c33686c0829b032c46688ed05fa1ce404890af11223ca475b8809116e23241aa88b303820cdc1694117865a202470b8e1d1002187c8bf40e18196233408b8e9504463fec070809106ce05346f08e1711d206d63168c2f1c39053604880e1022e3a54111814d036206d4617823701220d9c46486bb06aa33b43d988b70cfe23841b8883f11d908de04888c911d20d4c14e88c0836b045c74a8091065a06d46178223012203841b386e70d6a23a408b809101c20cb40a681b10066007c013803122da23d408288c506f2416c0ff88a7115622bc45d87c91e520bec7d042358066007c013803122da23b447a88c9020a364c4624223812203841b38f5e842b03ac45041bf86e6221449681050de5045e06581bf119a045c46e41bf812219fc09841b986ce272a0a6c14d037204c609888dc837302441f183e11d2a1b6c74a8091185e09920a6c0910cfe053447688dd1d2a032c39c88cc829b03840a681b5812205ee34588c4829b024436f81810cfe23b406387130cd206fa070c14d019603840f5809111660f8c1f086db1319053646e8e95019603840f58091003e00c4091873902f603bc0a68727012243f459f897082f73a5404886890261048e06588cc81c303840198031003e009c8b6812302623a5404883e307c21b6a098c0cb119a024439381348247032c46680910dbe19fc74a81178e7223b2070c123119e22ca065c11701960244019801f004e00c446a8131036206d40bd80e9127e0c1421488af018e23d407083f3079e23b438987570eb20c0c474916d020a194446c84df11a211d4226869e81c3045c048817b060a10a447a81b50196235407088b3087a007c052844507c20f7c174838518e622dc26d82d111b105ee09880910196235434480e102f506d609880910196235434480e106b605ee1ee801f07c200c44d384c28263024407088b3087a007c052835f1319045e21e801f01c2029408b83cb0782048e4c688b2822f0ad409181171d2a04c446e41238122048c3448135a1fa23d208bc0cb11aa0ad408b90e701220f741f080270d12130c87e84f10c8a1cac53b41178dd63a5421e801f01c2029406580910062045c38e813506b60efc0bd84f30a02254c0798b3e82f725a48a48b3e826b3a54065809107ba0f84013813502f644f434484c309e219120bdc31f012104d621e801f01c202940658031026a2a3c4a9850101de05b209ad0e709e613c43958a6e822f439c065809107ba0f840138a8b0d12130c27886450e5629aa070c09101c204d408b836b04b63d2a08bc11711b904d608b80910eb2237208bc11701c23d2c04841318e4623a208bc0e101220d8409183590d1204c409a91d9022e23d209ac7431e760f4a08bc11711d104c6048875722b5045e39188c5020a232459b81168247032c46a40e181c2073c0ec81b101220d840ac80cb11aa133445788b711d20d6434488a101fa231406382f502461ec444881170e261c8c77c86b511e9045e0488e95215e1d4c47640e181220d843ab89ca805b0f8c1ef802d0b61032e065809107c600cc00f83e1004e00c408b8e9502621ad415780e122da04d447487350cce053633f88ec826b17b404886b507c60f84302866711ca1a1c33f868b11c223b4462890d029a3e32070c0910262038445b853f11b204041c38117209e148c35a80cb07c60f84333867f127a23b2098c1171d2a024447a813511d21c74098413581220f8c1ee81350d0e448209ac4a7022e04d446e90e7019608b41ee801f004e0f7c16f848721e505ce0b990e6826b3a54048871f02630c7c476411781960244019801f004e00c43ab87430eb21d4c47488f522da23b4180866f020a41f45df88c111920e0c1a641058262088a065c4a701220f8c1ee8033003e009c01888bb01960abc11e88f5020a23a484781170e261d643a9916d11da19bc34b88851ede24b409a88e10d0e30bc2cf4135847a239404882af11ea009c6148ea711820b64155838305261bd409880b4822f024474a871d12c623b2082c091055e23d415b87571582041474a90e711da0b7c38f88dd090e192a065c8bb01220f8c1ef8117126a1d5c56090f51d2a23b406588f522b21c7c4dd8bcf11b9045e45d802d1456045c1868091088e0f8c01383df0e86413c1ea903d137606e208bc44707c60f7c15b82ab037104162ee8646819702441af82908123041445d81050122007c013808f011613e446a81050122007c013808b011e13fc28180cb022e1d9c478871300f619d40bd83010d3222343e586910469045e082801f004e0244045808f09da04d428184ff11e2032c3898117042a1d2c0438295036a05ec222854b06021a644428887108a09fc11b89f505b6283a13fc4450a962a6c563827f086a263a11bc2c1010a08dc50d895707020d2c50242379e36210416d8435134506d6082801f004e0244045808f09f223520bdc105003e009c048808b011e140c4764091819608dc0488117020a0854019801f004e00c438988bb11e20b544608eb311ca05ec3ad87450eba45bc8b688f5119a238417c8673054e229c42e890d0bda06d419d832f065222ca0dac2a7114a211454c86ab13a606d445942a7876e0ac484841b59d8223548b380c701d61df4462417b822e) (ReplayFast.packedGroup 6 0x5be0b7845d07b635d46469053104e20945b387d11afa17040f78c2d04d647b414a85111a3e366c6ca8a3d1b390ad632d8520802b005471b42af885643141018abc83df18b41fd847a802b094c00a85d306b502fe5348d56802b094c0b7847103de098402d8e01017e00546ac41ef84c23662020c065057d005602082af00ca0f6c7a287990f36203400a881921660fac0f784ab1fdd053e0c3831d02be053a0b7c09b056a104c021816f06ba04dc747435d882611c41fb84a915010ad615a8e370136215402142b584a60ad4748835b88e2016c6ff8355985a355a15ac09b0f12010e15a8d0b06a21174021806506b60d542098abd0b0e0d64316877686ab0d44021825306a90d6e1298e37082a0d566168dfe80870d441aa835b0826106465e80431aad0d6e22c809708ba0f6c1298dff0c5a11ec41386e520223b74288858705b63fe41fa435586a2174c23883551aad0d4e28f85d105b50c6e02d8e38856b0c6c1a98d0b1ba20ad46ab806508ba3a4c30f8cc71d9a20948d38413157a12a44f185870eee37fa1acc2531bfd0ad66ab8e37056a3a4a1a9c3511a150c6e685835308b20d442e984711d260c6c71b435386a2174c6e8847106a60d6471b8c1119790d661298c7b0b4a0d6463d8e931b2e16f4799858723550d6623885d306ab38dc1a9c25300b50d461308e90869b016c6b0431b8636016a1a5c33d1c1a0e846f043498e362e9219fc11b08750cf61ce87ce86773ba416d4043808642a219ac6271d250cc621586fd133e426c28f851d1fa50c9e2158049064d0ca68a182a285270a4c4b74327897a04f446980931d52081407943039d52251200fc01f15110bf600f8d8085f7007c45442f9803e3bb217bc01f09410bd600f860c85bf007c35b42dd803e180a0fcc01f03f10b6e00f844e81af007c06b41f7803e07da01ac01f00690b6621580f685ab0e4c169c54702f50b4631684d4858310543e142498c4e092215fc8ff1f150ade1368156856b105415a42af88c60aba15ad0032072469a124c27320a1055e18e851703223eac3cc87b50fa209240ab42b18b0e3b72124c00f04910abe4d0903920c10aae3628326854f170480f42958c521b3c5298876852711244cf4291845e303213fc65f0a4108f6287823d0a19096e30783ac847b1a3453c42378e361c845d342358b7a18842834233a07242da111c1670ab2477210ac33306622cb20e4cb6d16520cc45b041bf8cc230c20dac01f07220cfa0bdc01f148e401c3864173835234d20b5c451084e3faa0a6cf77198d04d6628876c826310848744123867200ca08bc099051d041607a84f901d903860b580a081a3087430940cf9bfe188474940a59bfe3a4c3108e9081230b9452740338cee0afc018d0ad0da500b601f8fac803f00c400f919900662354048868921fa048c0168bc11d2900ce25390e70066007c0528501019e0b7a052c033003e029427380d1019e129c091802d21ce3a5447089df07ce1c8453740d1805a007c04883e107be1ad44fd40cf824600b474a8b9301221a1c09a40a58066129c018801f02e6142a019c123003e13f427f803305f60bf4497403381220294019868711c100ce0918031005a3a5404883e307ba00cc390912115a100ce04890fd00662b5a052c031003e024405280e101a2033c1bb88f881c30294018801f0122038449780cd06ee25a2070c123005a3a543908105005a3a54091872101c10416048890715f624da070c02d0122033447a88b3118a1ad41b240a58122029447680e102f643f2070c02d1d2a048c39088f481970d8c4e540a591da19e434e8887153228941958031005a272c0484033806202441f19124806300b474a80cb0122233447480310e6e23b433f90fc806300b474a80cb119a23a439288f4805b007c04883e307c21c4c3aa8741024600b42d0803105fa00cc34588e911ea423c1b986670d521bc44538f87210e045a019c01f01221d0447a8031005a1684091801f01221d043aa871306e600cc11b86b311d2231484782f6806700c43898033118a41140918373006200b42d0801f01221d043aa871311d2423c46486f1215e194c4428f6f0b4e0d4c2bd403382460dcc0188713118a0bf419683a88063007c048875111d900b600f80910e821d5401688e4804f1ad433f8f42803f024400f843d01c202941b380cb088a00cc1f0802700620f7c466916d020a04c42f0900b037223b4389873f029a231411a90af0d760d541a9888518ce22dc2a788c11e362354420837b11b222bc2768eae829b03840828131012210f400f80a503721cfc47a80cb119a0d9c80588ed0e2617840198031004e45b4345905b042a1b9c45788d50d5206fc8c94131806600c400f802722da10f405280911ff604c4462905b03fe022c82f413181962334474873b1d2a024400f843d014a0d9c0da814d0cfe04c20dac091003e10f40528367046e0cb40da8e168263032c466809107c60f846f08667065a1aec464410584a6038604880e1044619fc0988e950e9e3fec34a8104822f082c470410587c20244111867f02623a541f182970e9e3fec36d8c2f0e7a23d406588cd11d2199c35483730d76232408b88c5061600cc018801f004e45b408286f311563ca445387c911760ae417c8eb7075e08cc45b87f704220722111c0330062007c013916d0196))) (q (q (ReplayFast.packedGroup 6 0xbc060820f088a07ac223c4dd09e2102a222c961079224e4068cebd01a110563b68de11c4218bc2ab8c5285e31a247a4412d828e2fbc5f58bf107562fa2089c4151cfe0bc4037823b0182135c09691e902250bc606382550ba626345948b17164a2c6c33d82f105861fa454c8853110e3ab459385af115a2cac39b9092882b0144107802f03e6105221ec4b7226d10ee7e0841322c110e67ee840a87db0fb4652443582ca3442218c4e3020a102a20cd2231a2110567e780ec8253316c5e98c5502521ca462e4401880a143a1fdcf0305d90fe62ac8c9881ff03fc4428f1b09950fd68eb8fc108150fce8f38dd687db106c7074389990a0adc6624323840e0e2419143eb833e1c1c2a843e38e2a405a1f0cb41168a106c82343df8726413a148c457052217aa1eec1871f710f065ca8729172d0b1e0b882c6876f1afc3b143af983602d21d0c42508150df6212914086ef01bc7f4436fa0663a221b5c18d1c3d0d861a58b1a86b709b40c6902a829f1e4c3c587751d96053a19dd095066b09e472d431b82fe05b4458430388be118c6a3412b80a20b2c0b8812b21490b460a19080858315bc2e48631142e1bf41be82271e1a0a2a020c041122a000c7ba4295943e1852149c1ad220d0a4669782df098109fe1a9833a84f3001c73940cd819a447a0b7c16f227109ae331865b0985071e0618520831f1ad43a086e282c322e4473829f119505363a0904e817f3e54309406785be09fc37140158ae220c2003c015029a019c05f8007002a053401b841908ba303c26a40bf82c2001c00a814d006e017c20c845d1f2e135405f822d0c52374474a8d5d1aad058600a814d000e0c6c6ff4007829a0054003806780ce2612003ce91031e071c00a82791b4a058400381c704f2053400a8da515723744135841908ba33647048ea10f160dac21c8c6f06dd09ae0a6801502c221ea0e3c007066a0054135814c800f001c0a6801504f236940b08ab91ba200dc22e81c71c12358481787b91d3509e612a8dfe800f00540a680370832001c22e898509aa1e2c30d862f102a44542d08e910b363dcc22b85c906ee3a5414a85ea849b3e7c3cc418f84f2001a033c01500be106422e878b0f1e1e3476681b3104e2be44bf847b053608aa003c3a1000d010e85c8c9e800f38dc0038015082a063c7488255000f38dc0a680070086005403381651bc1019e1488014800f005420a845d07ba00543d1800700ce32f20a6c0071979010e0038015008605346f3831b1955053602185d3002a11742388415007e016c1688d2c808711c412f804280cf0a44126400780ce0c9c033800704820f040a6881100290536033814d16d6001a109ce8905263a520a6cdd10426053400a42b19f0a2472109c3b7000d019e160800780ce0c9c00340678562019c1098dea8563019c15f85d308e2058e6f5805b1a6104de1658171214d019e00382b1026e058c0ac8015057e18b474280671c6d0ac60b18a9f0029058e0038015057e18b474280a10c5a1e4c4828e37097a0ac4469406788560c0a003cdff002a0afc033845d06b60d0c00a8161057e18b402380072156104c0b14007802a0afc413845d000d0d6e033884d0029019e6ff83af06c20afc22e801507be104c6cb8067054b0ffc6ab406781421e34413909907be104c0238dd106ba02843c688270c5a44d401e85550f1e1e9c3c58ecb0f261f7c4828e951aae3a2403482a51f7e0d6c25386fd11a63a4c2c3806686c30f846f582bf002a11741a1836087c3084c1b043df8c5a1ea21b0c2bf008e0d8420984151f2234f21b0c01508ba0f746f583611b090f762e98471007e016c1688f68857f3a4415f841301ee0f7a15fc2d9057e0f7471b42bf85b20afc1efc4151c6d0afe15f8dfe87bb1f0c00a42bf857e005422e87f88797059c6cc43c1a18a374215fc2bf1d220b6416043bf82ce366a160c015058238da1dbc4a51aad0ebe7bc8014857f0afc16c8e90875b3c9477d43a9a172382215fc2bf074338dc109c21300290afe15f8dd11d2626446ab42bf88e2010c7498e37002a117420a803f1bfe0e8431786f71d2a156474482bf04ce405412f8e1887433a1400a437d8b9218c4308437b81ee13c47b943799e121c0c44f401b803643721bbc5cb01710dce2c883ec86e3050c79a424d882a11743c5878f102a06cc40791150862471488f83d1042e0bfc2be86790f8d02fe04f878d104e1e2c40a845d08e202fc6ab841908f64454126869b08f2186c2d08e930aba3a2414286170dfa3a521b7cd6107323a6a1b6c4010c250dae1ed836a8523430c3c688270f1e06cc3c58815082a20dc3b9867908ba00fc168829108610dae3f988150bdd0d963c687d10fcd0d8601e82d086bb18a44e7435b9e2a012489983ef0b0e426c2eb818310b10c6e22e8419006e0b4215fc5c91809005600a8d0a852b1b64784426b806e10644c141ef8aae37a20b7c79f04da367a021c31b1ab1005600a809b082a010c0b782af1c6d05be20c8cbc82c72424690407f8f0212ba00ac09b00860054157825300fd05561a98a1280ff0d4400a845d07b605bc0aa8dff0072017c2e0845d07b6414c31681ef104e20944148b032356145c28d85190dca20540d9857d1e3a41e403f86731dc5055664f862d03de30b45b3847b0a2e320c65188251976058c18e815523b5) (ReplayFast.packedGroup 6 0x7be013863100561eb416480510bc607bc01180211f8203bc7e684b70a420aac38283e083df009c01586310f5a065412a85d3035a18140f781e1068e0f86074837c87132d345258b4a86fb2c645958b2d07c62cba0f7c1b10926075c07481cd96322cac59683ab163506b620884e508190666302837c825b124c0cf819905a60bb433384d9046104061c9817a805f136428e84110c0a154a015c377032a0954096810112223f4401581d921be300c12a8101004e0654096802b070e18c447185e103de134c1f5402b84aa04044888fd1004e18c40ca8051025a083c2f185e100563f341558159071200bc07281e90726300c0e6402f80a2083c01790d282030654096815904aa009c3188321020206b4783813b03d20e2630d85e105220bc670b85551faa0912169c51f0f0d09161f6847f104e1e340508cee835b04040ca812d00a209540138631041e3f442f185e1005e00ac0f98fcd0272437c0d688e3079e0c440d78aa303df3a545998e730aae3a220d7c6050a8a10420d6c1e909e60c641fd4101832a04b4190802704aa07440e78101035a07bc0d78245115a134c11842458c6217242f185e1039a0a442a38e21104643b20f7c12d032a073c0e880270c62095403a8efb016e182445685e1039b0a440f74101839a073c0e88051064218c41078fd121be178c2f0802b1f9a0a4471082d318060402096c25500a206540968911086108965c58715171d0846710843508b904b6096825500a2065401386310422083c78382248423014401781f3239504b60ca80270c62014412a812d12220e4c1c58385033e083c2f0802f244a0a440768e1703aa13ec108412da3d209540288195004e18c41908245041e178c2f08f07025a1eec09d82c1897e03c2096d1e9036218c42e9812d058206bc3c28fcd0a8e14f408042c180ea419c3038c63082203c426e81ea848b00bc89841ef820238820cac0270c6209540be83d3131a2c6c1a58daf1b6e0e7c6ef411387e63a0a080c0bd23a5009e1bb802681b307bc706402781b2172412a802705d20b9c170838f022603ac0718f7302fa113c0f48ec30202185413389890342063c6ff839f1c31063e5c08b830e3a2e1a080c5c9071e0b841678705020217ac21f87fa8227095401385c9071e244417080d900a23f44107802f0226113c86980e5088e07a2061d1e70f49009e12a80d90b92009c06182cf0592036c0718fc102fa0374080814d8b0a2f1c30a41018852063c0f440dd8bd6110c00f40c384aa1724028811302760bdc06188ad0202437a061c5c904aa014417b80d902260c840ca813b004e030c06e8893051640840a682c10e063be42f5843f137e077427882911c2e37841f68e210c5e2e220a6c893094e0c840ac814d05e2091217bc2e303e6034410742f180ee3c0a122c32105da3c0473980df08260fb46ff838907c201f4122414d894e05640ee814d0522385c1f680de8343068471040c380a2044c19082550b9204ec0d8802703ea174c07990df004600a406180d1061a0b8c7808bc720420bc42f482f702990bc634982910cce385c6f086f91c4218bc5b68ba117460eac5c041a19996392468d803b2029009e12a80d90b92068416782c901d6038c0be81d1036e0bc4118850905161eb481086f9004e42c43fd42f1a3ae46442a48584836f02dc79c41a1822604ec12a81a1036e13841188100836f068408980d9039e0c8412a85c9036e06640ce82c105e2101e2c2840385161852178c0dd032a17242a4870304623be417680bf0bd60a4418c84431c2e37841f68e2103ee18bc2028b88836f03640d080dd04aa044c0e781d1064217240db81ad01a206bc401807503ed084670d8e210aae321a0dbc05103ea083c18c81f312320a2c25b902105e208420d0c25501b2044c02885c901e6437c06080c301a20b8c18a81b7051606bc0d09020836f073c0e89059036e100c28441b78642172412a81f50c2206dc827821184220a4470b421184220a462d18b3d065e0ce45ac4211882a386a0dbc76d0df23e02089c17d01b104064568fd1180503661bb80d881d3342c0b28e1881bf342c8e38e3681b3037c2e4838f02260b24167825503ea03a40db80c301b2199c0f08101148217aa0dbc1130b92037c1c7825501d206dc108822582760782108c2e9044a11320dbc5c905920b3c00f84430bd604ec080c1e303c21d640c7844481d3095406f89110b920e3c47b8113059e07d413c80e9018603644c6866715fa2c44382861507062c6c46d81b71b5d03a62e9898d11622c945898b11003e10142038b1d164204042c78b1f01d23d8457e40df84aa037c0cac5c903ea115c7b982910bd612e417881950c29037e06f811305920b3c2e4825503ea04ec10880c101860bb433382311832161437c83cf09ca07aa108c1130592037c09d8fc100a203bc25381fb006a22c421d8c13106e342a068c1ad01a2091a06fc1130592174c2f684790182037c176898d163e08442d78b2520022c9a23cc2c91f8201440fd8035131a22c21f3c3e71c5d117658b82151631113e1dd8897089b0e1c810412d9c4210d40964445912e1852218c89b041d044e08982e105ce09541bb843080672c5c58c8b2d1636051c3578032871f0e4c1c78614886301441238fd1041e00bc912843101d9044e08985c900a204ec85380f10046)) (q (ReplayFast.packedGroup 6 0x37a018c5c9003e36442f2820b052217240fa801f0b32166c2f3801902fe05f42f2820d0416080c0ac82551c2e378406d81611f9a09fc06f84a721a6071c35f8ed51c4218bc010cb8106922e8a00cc5c9003e166c12a820303fa082c10685e70bca364400c816d06363f3401080311b1200d403a80bf162e2c64202821501b62c72018c5c909460434062913704620b9417480910d7e3f7c201401983ea007c2cc85c90bce095400c80331e0a019c7e6827f00620a5403a914e80cf03a445840318032007c2cc8033145209547828203041617940fa85c90bce36440188fcd04fe0a5450f8383178e075c10880e9185500ce00c85c9003e36442f2820d04160954019802301ea429c27d8291028d00ce12a801f0406082c2f285c91b22006401885c9027607ac0f080f109e20e3c042403187a626340104019818e172400f85e70ba636442f2820b04061c4c018803307760f2409d80f1003215d47e68fc1087a300c1db40338ba6007c10585e50b92364438980e9006500c64c68b17165a2c4c58c82f30cee0b0c19986af0061007e00f80d1008e068403380d10112007c18d85e303323f342f0806f008e095404381f7036e06bc54683d2835f03bc0d741b789461eec80482b483432a340c04087810e034606885e1036d063e58d8b2b0e422cba068c01f02fe034206ec18f03421cdc3928ba881a3037412a8911036e284406841a197421c845d240d181ba172412a801f12220344183806703423c1c0b68b2916362cac58b8b190e6e42320dbc01f02fe095403380dd03423c1c00f85d3035e03bc103816d06c207320d7ce2108322c6c59681ff06722c5a0d2c0ef052238820d0c8ad046213ac60c41479c2e3784710862f02072e8c5d0872d1701037612a801f00ce02240818147034a178406e8ae503a614bc54283870702068206ec01f02fe03720d2c7eb09de140c7e8840a832b2da45bd832f173103760a38255003e019c04481030362174c2f1816d01ba079c28088b1039a0aac7e640dd83aa2c6c5968b2301ba1ccc71041478112178400f817f028e095400f80670112040c30d81a503c615540b6831b035e2c5c2f18fcd05562c6410a837b032906be3f58305068e0f3c1c381a0834b095400f806701120e141e7830506223f447b385e31f9a0c940d781a182da0df20a3c01f02fe051a0cac2451c2d051e04485e104aa007c0338089020607ac0f0816d0aaa186c58d8b2d01ba385c7ce824482070f4c0b4818116360d2c6db85e1165a0ce458b87eb16561cb46ef40dd916217241978b19064a178c8764089803e05fc12a801f00ce05b45948dff1d2a18bc7394085835a16bc20583f509ce0c62033c08500ce007c3188f7d008e0374044806f0816050c0b4818109c62c748318b2516522c8c58f847507cd0376042808780de011c77e402191b600846f0408580ce18c412a85c9010a0c4c48880d0810b095400f863100ce051c2e4808503a60eec1e488931f82021c3a18406810f18c457285c9032a03740818086832b17240b68d91165a2c5c58c83331c31021600f817f04aa007c318816d0109051e0b4818115d20a4c042c8db1bfd019e6da801f02fe051c042863104aa17240ca81eb03c60c7c3a185850c2a17a4033834e832b15d40a3c0850db218c4389801f04aa17240b4818115fa051c48880d1062a0c1c1868b2b162e2c6c7aa832d06462c620a3c631165222c436e81f50b922c4c0a388db053624fc3a18091162a3f442c283830bd20a2c13f83ae828f32846d7812d823635e2042cdb5010903fe6268c490666315a042c01f02fe03fc12a801f010a18c42e485eb08ae07ac0f183bb079206dc0968413028e13ac3a382310805051e0b68b2d164a2bf45948b2b01be19cc368412d98320fd207fc255003e15d4042c6310b9209e42e9816903022bf4594812d16260bfc07f8b23028e2c7404287eb09ee43646cb408596462cb4389876d0ec62cac84986ff040e221c72b8b19108a021458b414780fa11d465b412d8e2607fc10089111cfe0bdc01988ad0d0503fe38982ff1ec22c7427884e509fa2c7c5909093092a03fa06dc3ed1c2d019e04c82df0b9243b40fa80db1556019a06dc6dd0cce15d424f849d0a11022e0868034805f00bc6008bd705322f82017c02f053a0a6c5e8402f979a0a7c5ed402b8e761c8c62f40279ce6392420d8cca8043051c5f48bf1065e2faa00fc1950276009c2f08051005600bc06d808b004203ac0ca80270c621eb416485c9003e3f0478681a1070e04b20d0cf0d03d20e4c096c4010c31007e3d6801f11de069474a408b80de07fc0454021832a15a40ca802f04aa07740e8802b01d63dcc0ac80270c621eb416481b10c36031c2e9812d004201e412385e31f823f3415582f103de03bc1ca8267034107be15581ef0bda182430287050a42127c11b82cf173a2e7c5ab866d04323ffa167c72d0d961b345be8b7716fe2de42be87d2846f383411b901716e108de335823706021a644428f6f059e2df44868b7e859f0a641978b50846f2d041d58b4283df2dbc5d3832f170504b631887ad035a181474a80efa3a608dc6448b82805f09540138631032a00ac16480ef005e07ba077c1e31fb207aa017c2c9059e01440fa802f0046008407785e31f9a0d4c3eb402f8c6207d42e4812d03c200bc1a382d30ccd) (ReplayFast.packedGroup 6 0x117c43e83431a75039e0a68e8903ae016c0738c77199e077620d8c2c81cf18b422f80e71979075e0018e36829b000c7448e2f00b6075c6824029800e399a006c5591ba5000e7488e73018a000c7398e89001a117c20e8abd0b0e18b476e88631dde355c3bb826d204d00360018459029a3a52001ce73000607bc001800d005239cc3168e890092077c0ee40039ce600343168e8908be37442ac9135098e209c00187b508e500367448e73005200340f081ef800e33fa006c1e1001a420c0ecd0bb199d003602480c3048618b422f8d112106333c02480c3045a076468785bd178609cc00682a1205a1f74293881a83c33dec50e800708be0d0c6a241d9885615540378c7f081645dc26883bb03b20992014c0291a15077e2ac8cde80533a24739802908be077c1fc9099104e1e3411f80a083bf117c01b84c7024315646e840299d2a3a247398029018b001c72d4029805210740d8862d07ca2e246ab80c5018e04ec25e8b0911e62e4416b883506ea1ec433e812116c201f41028b48818b39f4685402980aa107403a8867018a00a425e88f31dee3bea062c86721d203140ef414d8132107402a83f107de16740a641df89ae15d483382271272077c35288ad0fd60a1c1eb41df8eda096c3b540c5a1d2135c26885750786031487484d110ce01d404c8d890d4207642d941dda0c62e52014c41d0aea3d8c25e813b183211042878aed0d4a00a20ecc6db2365075e0e88d5083a7074c681414d80ea43a44338c0309ba138c2c0814d047907560328fbc83a70d0c6a74087810e2e520d0c1a1068507462368342839b01bc271810d03f240720e4cd5f035b118c1a1414d85be13743b186bd029a0b6a0ccc6210b7a09cc237886d1a2a3b9c2c989a11ea6458c2fe8217225e01841bf8f3c82ef1e845fa414784de0d944da41418076106c3bc40dba0f61c2435f82da804f00646ee401f804e39c400c801f004e036c0a082611a11050670d809b10ca0504317839f000e02843c987df0546099c8338e58828338d4746862308c2039c6fe84a51975036e01382631a26009c00c80db1c6a00fc317809f0f261e343ef8873104e3a7423085c704de0ca42c1408386ca21ba013ce730282019c3118557003e1c4c00c80270e1e41ec4e3918701d2066c4d88083000e32c2041c9b108d600ec20d80070ef2161c22d808319fd050600f87130032009c3879187033626c4091c0071c4903f62128498804f009c03340e98e1e461c0cd868e81b709646ff40d1894a37aa041c41b0ded019e00c8e9280630a3c5aa401f8e26007a013c6230dd9007e1308255003e034412f85e500320a3c4e3806701060c7c01881dd01d22ca40138e728107037433f89631e9e1eb43718033028a1aec0418de081a3095400c801f04be271c0338177063e24fc78b80d11ce5019e1478e0d00ce3a0a068c1b10062009c0ee81d703be07245d08b6116522ce458480fd0d4502566038e5a80cf3a647678972805739540158e3280672c1c0198f89033100ce5c0829916a900ae68390b91aa5007e00f8334804f18bc3118e0a803f0984762801904be009c0158255074e0e5c00f8e0d1d3e3a0c7528d651996117c313805902dd007e00f80e9177500ae3d68a290cba166412a802b1e0a3c1c2d98fd10399009e7628026805703443dd84250cba3ac48a0402784aa097c01581ff1222009c0a383210521009e00c825512221c3c2e988ad00ce087c03c81ad004d00ae12a8019051e097c06d802b012238347418ea51aca189c1398b548057095400c85d30f5a3f440198067004e1c3c38482e10cb61a9a013c7ad0056009a033c14101ed009e3d68e210522009c0918503092607a2015c02b00cd00ce27384fd081500ae01580950065036e12a801904be174c2c3859b0416036c0a380910522009c1c6812306420e2c8a681591a163ed472440db841616642cd825f0032174c35382e10e1e0b8418b87ef064207a414884fd01b6048a0e6c41109d6103200fc1dd003d03fe26780fe806307340188ba10e3e2e920e6cb9b172e1c745ca411f8ce2047a015c72f0055071e04b845505ba18dc30482d5147106de0288bfa823f047c6d041af8aca39b20d0c3031c9e11b46a1419985362d4a041d0cb21be13cc041873b0e462e1a0bbc16d02fe054a0b0cb3f177503fe0ce8da2812b02541cf80ff18ae23ac38c8c588037006c85340ff873e03fa0a6c6bf0cce127c24e850a828313dc7b94123971a2d745c78b750d561c6c0914113882603dc5404103844a2e3200cc2790032396a06fc61d080d034602380c380de10947a040878226030c0438e70817f01bc2128c19237902f612182c5077a050418c401984be0062048c10301221cc439b8ba681232e0c3948b8481132b2c05e8c870e722ea2043c55b1b9102165968b230e662c6a03bc177165900ce6fe85571bf1007e019801e80cf2dec5ca8725173500ce0188ba50e322e8a018c7350e462ea2014cfc10871007e1e08b988033098400c801f00de011c2128203011d006600f85df003205642e4801f0b32166c12a81f503fa082c10685e70bca05f40bf8d91006207640e7861d112600a40338fcd04fe00cc30e80351b1201dc14589390529019e46388c3066623ba014c0db0052112c13f80df094e03cc019c023038e1afc0a6402981b643b401480f3094e)))) (q (q (q (ReplayFast.packedGroup 6 0x125c40d41c984de06b2033c47100cd06b62e1881b0bfe17f4358857d1e8d06a623087f8834306345fe9134833f328c0af8c98833737141d7405d80ba37fa0ccc28120d9064e02c83d9054d050e40b907880bb094c02e40d380b2050c70c405d80f2017468580d30325017602e806b84aa3a4202ec07900ba034c0f7405d80f201ac02e80d31a310176069841b07b211c42de805d234e209466f90591fce3422035c07901a6346403c80d30836469c4128ecd00d501e66ff80791979065e5f980ac832711c400c8e908287057c0c38783206d01e61298078817b061c05dcfc71fe101e605d8079000e452c72d40799c6e342c05d80791aae11c400c8e9108c626143c58ecd1902060c3e282670f1a209c6e891af06ba084a03cc0c51aae01e44c2878b03ba3a2205dce37018a064c0cb91a901763a4404c841d21d213440a18f9909ae219c33280bd112502ee8d48d0b006e419c449826703063e747458517202a204c70e80bb1b31065e7498d0b006e419c133809f0f261e34439882708ee08048d341939aae342c4c2878b1d9a1f1413d8e92801b0034745416d83be3422035cd1900d633420b1c0552192165426f83f08287115c2e68f2106e5048600c8e0881a311c430d8629040d02ee25e80d080f302ec03c40d1a402051416340bd83520b9c2d94079883a3c2c26985690812005c03c8ef50b660fc4330843f137e152c0cf870b223604cc4aa4029803200a205dc41d183215a4269840907d616b4099837904e9021e00c8d1680db01d426b84d3075d01ae02c827b218100ae0158579010d01060688d44803f3b14020801f00da01ac5b381ee803f007c05d8ec502423b140208a1d017904866fa800700d902f60368019000e399c0c9806d808201ac5b38d050082287405e806d1d8a37c205ec06d003e010405e86491efa39540308d42817b01ac00f802b008202f400c806d1d8a350c0d08e5280db01040358b671a0a007c03680bb8c920b64020406d80da02ea05ec56f0092050c2158331033e410405e40bb81360fdc00c80ba817b428435280bc80db2874020406b80820124546806d00d6010415781ee80db01041578d0300d7010400f802b0136050c2ba8371064e01b40358939107903f63678e00808301046ff40d981b234da074c0191cd1010619d804110fa0cd2020c04119ea34ec07480611c7503a673980411a76118c67a80190686391206cc0611c5901060208d0a81a3027c3c58ecd0f2621cc3ef80fd1cb901060208d5704ee3a4a020ce730032355c01f8b631d2100ae32680190c95007e00f80d11efa00aa00fc02b01a20104804801e805700ac1028dfb0057034416c80d10032010400f8fa7005618bc003828f16aa09b41378d4c80570344020801f1f4e354406882610082007c68282611f4e018401540d181a23dec07480d9005103a673a80d981a20abc06c80d1009203a4546820481d337ec06cc0d901a2012450e8a8d000e05b40f740d981a201245468a1d0175034606c8e091ce6010406c80d10e26097437480410c5209749108de081b30364739812101a10366068804104ba39cc84a80d88063406401840d9800e18bc38986e917461b3c70840d181d2382407481631ce60104314871301b2034469540d999ce118c0038de3201237a406c847d104e20943c68ecd013e00047c5416381d233ac7398163007e010400386291bea40247028557049d03a60748e73008218bc0238197000e38ac8048425018639041ff822d08be155c69f847d10561f7c8ae419781d2345c07486571ce601040cc834d201218bc0cb4199800e18bc6a5846321fe47e20cbc03f049e155c74d40e981d2065c67c40e99ce6001c0cb80410c5e06640748425054903a63898d371f4e264471380e90dda38b20ccc1ad1ce5065e0cb86571ce601040cc90091a26155c0ec4199832e195c7398861000e30b466641979ce6195c020803f1872064c80481c88327001c0b64177877a0ecc176416d835a3512020ce730082042e003827c81fb066472f408b88164514045402b803200aa05dce751bf239346a7846903a5027616682c08083081c130804080c7189c723406184e611bc2e3836511021e640bb4041840e0b646858dff040e097c10380411ce6006407e8041040e38dc00c8aaf1d263a2401f83f70c4e11840b6809d23ba1e4c3c587df10e63b346ab8ee71ea609cc0318061032614b48b186010bfe1fc42bf885f0b51010610380410ba60afc72d4041840e3a0c2ba8143008202ec1e18d05028607a40c18cd4817705fc0f1818319aa340a020ce7b008205c416840418032042c0208af100d2065c1dd81cf148a02ea0cbcaf10aea050c0f4819b032e08ea085c0450aea050c0f181eb1f260eec5108e650216211c49c410b808a042c7f04041945a08546798e23008234e210aca2d1a9e341488287a284230fa4050420d80de0e82103c0031bfd08160038df28403104c2d0886683f346d44c241f7a1f61e2c4bc41f5822a07862ac836a83af15640eb41dd9d9a4352001c0031d21075e119858282ef00047734121a12a00a2073c29b0059000e0018e371ce63a2402d80e71aae048485d40e780b639cc0738177197a07746ab4177800e425472d414d87b205dc70a40e7829a031468580e7029a3a2422f805b0686355a073c00319ea039c0a68e890006) (ReplayFast.packedGroup 6 0x4360038ca88217001c7114109800e38ba07ec0071b7103a60038d7e81a3001c6c740c5800e35a204ac0071ae5021e0038e768107001c6fd4079800e39ea031c0071b95013e0038e828063001c7264029800e32d2013c0071a090036321917a800f00a4238804f0032018c68c8031004e358c252801f1bba001c734800d1c8e430c3c59009084a208474e90e908be15640434063805211c402780190062009c6b18007243a39a2014c10900f200a403180c480530424014803f00f2001c2388031052e007c3138461004e34a46a48377201234841118d5e805301e40848027001a34f4031802880f304242388031010601e4252801f1b5e001c6fa90090be2381203cc02700f234c2043c4c50a6d020e0188083094a021a041c0d1004f00c40748377006211c4074806f021210947e181152012009c041804f00323a740f08da6804f11c40188095052e007c0418026812b04240418471009e0064018810b01d201bc80484251f86045409e809501fa0efc3d187910f823f2c74e40958212020c238804f003200340188def04820252085c083006203a403784251dae11c402780190062007c6d940e981d2020e04180310222075c672810b022247ec086411180f237fa086c5c70c4e09cc1ec8463009e174c87181c90492209c4158001103621cc3bc84970cf206b2085c079010600340188deb005240240eb8e3e8213013c1308d0a81fb11c402780190ab23a32074c00708e203a40274027804e013a070c56920fd013e0278e9081a3003469e40a98c720ee4807876a812b00c4037800d2012109440e8e431f8607d46c34087801a37aa02ecde101fa3832027c03108e2017432b8d570106013c03c8e890ab242ec6ff408388e200c405480798062001c04a405d801a38da027c10b006100ae1c8909a8053048c006c471009e006403c80d1039e00c4014806900ba00ac00f80e1018a107c20584c51d16003422f921b226900a6015802908e2013c00c8d5880f300c48048471009e00640038e67005700c4062908300620314037841f00523f0c015862d0106170480480791aa9020e018847100ba007c0148d2680570174698802988e2013c00c8031005204240159009039d00ae0188029009e020c691822d010e0384084802b08e20064018837704da0f2c89d408380de107c041840a810f013c238802b010d042602e8471005604840274029805611c4014804e8057118c015834301a301746ff4035a13600d2015c10d009e031401889590b5a01bc20f840b08e2017400f801900923f0c691810904764024268906309de034401586db076a04d2086c0c5006201bc20f840b01060314238803100ba007c024900906ee418c0b6818102d22c8a070c47100620174054c01f1ba1020e04b8abd221612a40e6405d84a200c42528d57018a00c402e8f7b1c3237440a780e080f301e42c3912280bb017401882571a1501760188049151a0312027c0071cb6020c02e804f1d21020e7be803080bb3dec018404f809e0174018808301523a346878d5b1baa303c89a9025104e00047d140a98062020c027805d083e01bc7e180790b0e02a40868b731a4d043630f85bd22462dcc6aa40a98c3e342466f81a1199d020e20f8abd0152442a03cc06f083e31c202ed0830061013e8048030806b153c2a8851d006900c665e805d006238da01ac51f02c500c6062810d022200c402e8079006a26143c98905006e104c43390e900ea013c3168083183246a426b8e891e3a3b7422f8c390d92161c2638e9511e6155449c8c030269020e018805d00f200d401b82970ba611c432491a9040e30e47444035806a342a027c083022600d402e80790062013c413878d130a30b466841138106044601a805d00f200c43168d0b006e135422f91a91d11020e01a805d00f200c431685d308e2020c086c035021a00dc685410d9aae00d402e807900622d8c685408388260a5c03a889320ce43a44338b5b044e04448eb915504ce0a5c0418b4907623c3c456830d16c22c245d08b811356047c19b913b19c1020e03e8b09061e0c5c1848b8117422d844d5833721963ae45944035818a017471b8035010600d408680591aad043601a8413157a161c6ab803100ba01e431684630eed020e018805d06aa01e2027c05d00f200c4316847b08c6355a01ac05d1c6e01d422c804f012e10747b18abd21d204340fe803480cf01f457e4031800e00c465980070062399c13084710032001c0188e6900ce03dc209805d00f2001c01881a91a01019e018805d00f2001c2388cf1003238b4230862702262d3a018c0311979018e041806680633a447ce803100ba3912018c26100ba01e4031803119f634fc13681408063017403c806308e200640e982970c4e00c480c828f19f2118445f88bd1f3614442ed85e305b5074e14b90191a8233f40a0c059182a4302031c05d00c63912033c4610c4e05043fc406380ba11c400c8e4700c6017403c81d308c2104c433806719f1074e02e807908c21fe467c40678b4200dc605406388e2006402e806300f1017665e805d03a6106c0338c2d1d21074e02e806708e20a5c02d8d56839f0a5c238861b0c5e000a0e4c62708c209240008ff480cf019c65e4141882620b4433406780ce017401d841b0ba60f64230862721c605047fa8827105621cc33c85c70392)) (q (ReplayFast.packedGroup 6 0x337c00c842d23823dfc053825f07a60d2c0d38187131a05f45de4043835a15540c680af1461004e0888043009e32740278cbf009e02c41ec8cbb0a2e004a058c253193d004e65d818708da004a027c45504a610b47d88feb02b2459474880a70016069c22a817504a6013c6d780b11bb1013e1a581871669010e0278cdf1a1a344c236818707b2010c674404f822231e440f800a8087145c009c5c104da004c7318799112900e600382b70105002e00580190392010c005801902da00e4087804f030a361476480cc830b010c71f404f808633e201cc0431b0a033401c809b008625340278ec91b79013e06680430016013c71a41338f163b3476589ee809f046c01b8059067e07447e44039808636140218cf51b7e0334021800b04a6006401c8e35009e0cfc2098f70819b010c0058019019a10b465540cd8342002a021c00b008601fe0e480188087365c021813300160064229816d030a15cc0d682830826396c0b685c90fea01fc3c5880b019a1e8a0c2c0590342104c0c24133801600640b68133021e342a099cdd100160064021811b00fe068401d841308420cfc72c407f82da172403f4043808604cc005801908a605b4435842d191904ce021800b0266080400c845302da172400e8573035a0a0c2098c0919150806005801902da00740878c6c8267010c0998d95206635aa099c0430266010c6484133801605b400c842d2112336a021c133001608040b6801908a600742b982831dd6010c65842018266002c00c816d003a043c63b41d18aaa104c0d641338016006409981c98aca06a2099c00b003204cc0e88201035a374404d800b02ce24743c58e891d9a155400c84530b92063481480af04ce14440e482db1412235a0e8c1330016019400c8205085a0742102c01923820fdc10280651f7a088a100c42d084232c20e5d0350b6a0b9c0bd416f885a32f2099c00b00320684216826118ed043e22a918e815705bc10a8449021d002e0058e36809f379c71a8dbb039638f2005ce911b2e02ac027800b02221594100842109a612b460c83eb1f8204cc61a82750a1a3a5c1858fd08403020472d90a31bfd013e088804f0156002c2b282010153108426980a88403016449881859f1e3742055c1110016013c0c280ab0186342a0eec63b092102ae2b280591a1608047f2861b0c6e37fc72d8e9504ba11a40558e18830b002c088804f030a3fcc6e841858aca104c20b8e5b09a610246858dd108aa08044358d251bfe186c3028e95074a35b42a8400b9b2e002c744407f9cd601fa005c04f00b211b40058fbd030a0d0c6ff400b8222013c68581dd001637fa0eec455007618ec6568413091e0cfc81f41cb823606348d78fc50395074664c8fbd1989013e0278cbc82df159484b8413042902ae1cf816e809f02ac0278e44821f104c3fa404f809e02ac10c810f03ba04242168cf908aa410c2468feb0c3638942348e351c7a07446f34219809e02ac0848219021f043c0844219843218ec0978e29036221a403282271b06063410842279f7a38fa10ccbdf19e902ae6cb804f0156396a10bc637222102ae055804f042e0864112d0b91bfd08562b2886b087e110410a4223a17237f210cc219030a00746ed42199cb601947de863b025e3a2210bc0d10156013c10b801f00c600c448e878b1d9a2be41368082842f02ac05380c9009e440404081eb80c61ae401840ab8222013c68581eb015600746e840ab88aa10b4821848b0aaa396c7d881591bfe3a2412e80ab1c31085603284691d9a20548098af90306099c1b641eb97be342a0e8c3a506b502860c68f1e809f32f4050804f03d6391480482152012074210acde91f5e35c20f5c1110142013c0f58215003a402401f826d013e1e2c7668e9b2052374210ac01d201236c48198e0683d707ac804820d868611b474441eb803a402470290331b5d02a62048cd31fd902860278111014231e465f80a90187115405fc573222d02a621084551fd602a4269856510d6102430d86050aa2327c64c8cc303063472054c42108aa3fac64f8c99198632ec0c683a503d502868868d0a801709b42e083d90015013e02791d11979013e10a8029201201bc1208047084a41dc63f820d018602fc60c91411f86135c2748115015201e402780c5206603a2027c063009e059c0c6855b0141085610a91d104a631e210acc070051055e70c81571d11084e13482ab05b5081e23483db0fe616ec3fa41ef863a07ba0eec1dd1bcd07460e88e3e83b700ec02c81da840b36b485c8dc2840318ec56740af88da05b47668821015e14e413386eb204107f68098e5e82ab18dc2b5815483eb05f44c68b1a83df09b481189a8801711b428b800b203d07ae3158ee083c30af42ec86f483bf2ce4598829f166907768518e2483b339848518d1283af10cc40341d38c6e1bf42b5876881431efc050410b9ef2042a0cbc0011af5048e1168bc2800b3804000c46f04f622240028001032d000e30d862500050436086812280070a5c00141cf88923e0a07fc51d01fd07361719202839328d400c414182820be20d6d075003106a6664801883433b4c00c416d8c660062090c2df0dc1043609080810219053e0848081022505062298018800f001c70b4135800e3732091c00718e904860038cb8823f001c6f24113800e39d2088c0071ce5) (ReplayFast.packedGroup 6 0x3e408b900918ca061c1368974808f002403f8423008e01bc063808a809332f402a8041800a374201ec00b1b8100260028dd1013a01fc04b845100820024024803d0c820aa40008cbe80930274237805900923944056404984f6027201ec451084e21aa004c0a11cb2063403f8097084e02742378167007a24747de8eab0f1e015c0048cb10f4e0bbc0248ef10119028604e81d50142000474540a1812e307403f409d813a02a204bc03d1f76025c712405584f60152020c097014e004c02080ab0082025c0b38f791bcd010603f9031008202c403280a11f7a37f2020c01300fe00f40538df3183a0102058c01302ce380c7bc8e5e814309cc1584097812e027601e8fba812f025c1f2800b1cba000472f4097813a24743c58ecd2006028404b891d0f1e06cc03f8e591be61594320904d025e104c11c8cb08143027448e878b1d9a09ec814409d923a1e2c76683e5001602740c681fc813b025c48e878b1d9a0f94005807f1d3a028404e8df709622be2050c3e5001629c4734409d8c8204bc660409784da09dc48e878b1d9a2be41f2800b1cd101fe009808700fe0014031407f923a1e2c766846f04f6047202ac46f1ca231f2002c0050026021c13d8055000a01fa02ac07908de093463e4005800a02840574005815e01e479f809700f21e643c680051bfe01ec02a8e9101020272002c097000a01540008e90800b03dc00240af80263a4a055c0d91bc502a60098e68814301e402c8c151dcd025e2138e3700f2104c05380c907ca002c749846f012e09cc6ff4097807a31f43cb87990f1a203415987a280f301e4088407f8026021a03cc01d197901760098cc080ab19048cd404f84de188448287df0eea3b7c1508ee50b0e07b2009c00b0026010e7b28110805b2dac00f401b96520d9c5d140138026002c81881108027004c04d800b0222014c59f801b1b9e006c00581110026014c6b5803d17a9006e744800b0222004c00d816b00a6010c6ce802d1ae9010e01e8fbd0012201200dcdd10222004c0058451084e18ec24485552316014c00d8d951976061c08d81d70179006e0058451084e18ec244918b00a611b40c68eab191a3ef402b80651962102c26e80551335004e6e8800b0222014c009801b009e010c06a815f04ba35f2021c15b1919006e0298b3e8027002c088816b00a6004c021804f003632ec06a8d948037017400d80d51b390176661802d193d013e0938fb0808734246748d11005b028448a87bc8027002c0b58053084e462c65680131a11006e8d7879d0f820634236855b014204b405d4013831a11b466b8d1118ee156c08d80ba801700b400580430221002e027802d00ba002c2108573035a3a42005c013041a002c009802d009e017405384210ae606b40ee8dfd03ee006c6f0405d802601740fc807880bb0064027802d0026026c005805d003e00a202ecaaf0219013e016804f00ba010c084405d8026013c02e8dbb1c6a063423685f71d55017602e8cab009f004c01681110086013a02ec02d06ee002a027c36f1ba100b60168e29002600b4027816d1c8a0174851863b1bd50176084802d9cb6013c01680130c760892016c04f02da186c00985ed00ba053c00f8a810106044c234803f07b2027c41b8773005a1e2c33c858904e2205486d8fef092a3a9c0c5885b12a21fcc356885080bb0174009404f9c6e396c027801300fe104c0d0407f8b923022027ce37009e004c03f809701520ea473340a99cb6026c05490c30f163b3440a80ab202602bc10390db0a620762057c41703223312054cca1082e36a41154097802610bc5408b89006200a404180e703b501fe027807f003a007a03fc01300fe025c0978dc72066398204bc097218602ac3c540979d123e946e8407f809e004c01881132146020a027c013014e013c03f8e29009e025c0548573091e11042488413014e004c03f8caf17ca2612054c14f0025025e009804f003a053a03fc0810192104c8cd9100809f004c027807f012e042404e878b015638a204ec9851955025e03f804f025e042203fc01300fe396c05380c9082e32f203fc013009e04bc0f5405d807e3eec031404f802601740278e251b7e38fc009818d0bee0842027c0a7009e032202ec00b103e0442027d0c30f163b3402790d512bd013e65d8c991f4a32c200dc13b026e008c09582cb02e202742b9801d0842103460c8a9102ee006c0f287ef048d004e00981111da2002a009ce37002601fc00980391a16025c0588455014e002c0548175042602bc748805900ba37440278e1880bb01746f083d30dd2374418e834b189d02be31b86fd015e0552058c1130152097400380590106013c03140af8ede267c22480de815304448218cbc80871594054403984a6342a009c03904c200e400c845302da004c05381a7002a33dc670801908a605b42e48187116a0b6c0e785a11a2611b48d7879b10322fe46804039802600e46ed81931bb100e6685801304a600e40218e1b1d360164702804f830e07ba021c2530086387415b8e08808711b406940399a16094c01c845502ea002a01cc25d007201e2009c013003205b4027825304c6103c057801902da103c131819f1976172400c8453012e0b6c332826304a600542e4801908a60b6c288816d039e0d2c0218421039502be64d8c93056e3252027c01318f2))) (q (q (ReplayFast.packedGroup 6 0x4a405a8ddf067a039a000c07b04c2013412e8059000e2a9c070800b0022029c04d8001159e422401184f1082613fc27e80f30252082c05a8ddf067a014a070c25d0ae201fc5678dd10c363a4c3f08e18800f028c63386e90f661b9c00a868b008200f4037800701c1039e80b8b64803303447108b87170a1c6400c4059824e2a9a029ca57170a2df42ea8ea2803f00440d2400d80a6003400f8d0b065601640d889e0803f007c12e8e18803f342c006c0531b2e40c402c81891d110006006801f0001007600e80008033003400c40e1801a0eb4000402797920002012c0250001002601380088017003400540df804e084a06dc02702a9036601380da81af071c00040d5a2e60002069c3af00010346006834a819f009c0da40cd801a16aa052c00d0149032600688fa818b009c17e40bd9ed6000205dc02705f502e68758000816f150400040b5801a3832059c107000102c65ad8000815f406c00040ad82960002055c02705e902a68338000814f00348b240a3804e0b7a050c0b70001027600688ac81370034323407380e60002038c0710001026601382da812f009c06b409585120002045c0b30001021e00683cc810700341e94081801a0f5203fc00d1bfd01d6006826480df0034123406980d20002036ca39000101ae05a800080cf3bec000406583460002031c00d069601865828b7500fa2d0a02cc4511cde3742009c0270025012600683d3067a07d2020c001001a083c7e881f3075900fe000800d007d00f600080730ffd00e61c1838700821872016c00d05c60b9c1ea4011804e0004080802d1471003601c800d02ca1f32006c00100b2003401c806b0102044402481cd1eca15cc03084a5197a00dc051878b1c8e11ac2de8f39007a3b2c00891ec80b3003401c806b010204447b280051c7d00f60c1888a801b044401380010072026c2528cbd00ba018c02c8451007a2654213800d00a6469406d8229167e05e45938b2f1d2617e458a82ad00ae041c27a8f59075d016612a805d00b1018e81880010222308425980599cb638dc01c80591d2101860cc80008093000431d8285192e41bc7ef8071078a012202ec00100da04c2020c5cf0081016e0b9800080b30004252875f1979015e58e80671625015627e8128809303ec15c404389fa037201ac45513ba0014093403196122c1414f8afe805712cc000402990e20714257402781320002012c1a30e02478200ccb7b22ca2c8a006c5711329001600083990222476c2b6800d00320674014802b000900360ce856f004a009c875901b222624e40f3803122d204e4014800d04a205fa018c4ed19a500a68ed819d21d6006414640278086009c01280190976134c24d819d0ade00d437d870102c6165433384410172182c2db82e31a69009e01284c5033a15bc00c8fa7008603fc2698029006a1bec864859508b223cc2098031010e47c440b8da9004d010e1cc804304c20152021cfa7207a01d401284c500320e640848029004e020c043803108ce105c1b28142804b0e6481e856f033a1544380801922ae476a00cc043004a006402b4025809210fc81e8025002e3e9c0ce8af50ada123c24591db0352186c76c84ed08263f7c0f48c330b0e38dc65e8e9100762862024d03d002e008c0ce804900b215b45628acf1fbe05140f181e90fb20ef457040498ad206742a684df009201660a08057a05e015602d8108809306745628ffc808f19fc37040418b6a185a01fc2eb00e20eb200ec70b0346007201ec45120d500b61c8817a803f066c77d401d872228e2009c68902410046008843702a1003e011801701d9001e0118a00800b06745ee856d22a2476c8758ed9051a21d427680e08007114c24740019aae04440008297003e007400980cf005a003c02c8e931dce3a242de8235000a05343cd85650b421bac28888190006152c0038e5a801f003c65e402d8222007c74490311c6d003e088800f003e410c744400180020d64685401f803e003c291825d1bfe09b40ab401f84a6003a00ec351001f0004685400b8aca191c56740098a3e1af416d4007898a4212002c05904e6451a001c4210811000602380130016021c001800b08de09ec002800704822074018806300ca0574004800105b20422003c02d04a2001c80a803f02110016005800501a1002e0018005103e365a004c03f07b9000e0048277000500260048003007e0f940058e69216a382a004c377000609dc1f2800b0011000e0028003001e007c00e804100a62b7417784b5007a35dc02e80f90b2e065a020cdeb007b0184007401f800a007c01e80e9023e010407e403d800a0c9c068400f8026021c0098005001e00f4229801300060aa4721403d8026000c01e8e431bde392c80490a31c5900f60098005001f014c6d340038a460014009800f003e00f402480fd018a04d474389f3085604f422b80570126000c0914049801e0014068803d001e0c9c020c15d06ee042a01ec00f000a0254193811e801f003c02a80531bcd003e00e800f0092007402980610079003e020800f00a6004c71d400f84e642dc3cc87b50fa2171c125800f08e501766b380531b5501560028d74809300146b74047997a02bc81d922e808300146cb40018002044a004cda7000b0014024800500ba010402c81331239001600980470082002403f91d1000a) (ReplayFast.packedGroup 6 0x1154031908922520f1c00780e301d6004c0d085db0f5a026401f850b093e136a009c0c30015003e088800b08aa122c3899129002200140269089011a272c041804b01de140427980f2801704440028713001601a40078013009a0054059850109f6038424881b9019603d400b80d2802b0014088800b0e2601a40078013009a0054246849108a613cc00e807f0e2646040ff8020802b0014005871300d2003c009804d002a038427987ad000a008e026801d80a203ca00ac1b90196429a009c00502221c4c2b281af01c2334c0dc80cb0a96138427780f0801f1c4c088800b00d2001401a800f0aca0364669807501be004c00a84ef00ca153200ac0df001a3f3c050870b037e0b2c0288040802701fc0118060801f00340268011002a114c05080951f9e1c340db84f309c2124449481bf0c1202b4033400b8222001438980130006002c0268011002a114c05080951f9e1c3403a86630596017485380a701221214304850d0f5601b2005c013000a0444389856501b201d400580a7017a00b41ab8fcf001e14342a4806a8017001438981110026036403a85650922000c75d800b003a152428680e50a09007605c80cd00d9000e0738565003a000a009c111000a1c4c0228047011203742b281b901961784242804d0026014407a404786be020a022c111000a00d4389810301de02f4041802d00b23f3c03b8388806b05bc0224005800a011c01a80e902220034389807100f6004400a80950e1a023c331826b00ae024424180b5090a43e202bc08d014e032403c8059061e015c21084811c2501ee0388047006a0234074871301de029c0b0407780fa027c5874071808e00d404680e90e2601a4042807102f20272038c08500f61c4c0748069000a011c01a808d002a028404a82ed02f201c403b806700d608240fd80ba810b00d404680e9167d01ee0748035011a2cfc185871301d201a40028047006a02340bc8076804302bc01040778e260da4475809c80d30c4403c4005808e00d404680e902221c4c2b28005167e02145918079062201da023c035011a03a4088871306be0d9c0238565167e2c6c59187270e722cbc59580d90135011e01a836706be0234074871301ce011c0348b3f02a501a6389811101ce01a424284830112037c02b80b3062e01ea02bcb3f00ad01a6088806902de01ac0588b3f031e1b0c06f8092808f028c38980e9006a0d7c07380430bc2011c1b3818f011a2cfa021c1110086123a01ac0e902221c4c04180350006272c374856508a6039c021c043091900d6088871301ee03e422a8035002103e607b871301d2020c088816903020214008845300e902160888565010903de38980e9010603b40b48181013903b613080c281d3044406bc03b019f003471b402180422d3414f8b84815f00843988717170d000e4e580030dd10126389807f0092035a00fc07f003e008e1d280d6803f186c04880af02221c4c5c287170e5e2e1c5bd801f0a861204035806d0046005c0678317062a018200ec36306ce02bc06c86b5003a1b8405087070d121a1c17680f106261dc204ac393012a01b2073d17d07be01b2070c0e1170e2e1438c8b7a81c303845d587331735038638d8727173102765978b1b0e362cb2046c2630185011604e80450119037e18a803d011d0316008801f8012007c383848f018a18242a3806c81b3114c004801f03510016002817880372e0400d8733172903061fe85bf0fa5027e195807906220d5c1af8b0b16020d045864081843a01ba03cc0bd0101016605e8058807706c403c809f04c200ea04fce910ba6027c0608d0a817f3ecc749409f80f226140028e890f160f642e085731fce31bc7498e5b016a45aa01dcd0b00fe035c06c80e108a6174c01d8573017e06a47348e9d013e119441b87e510e21e2c33c822f102a3ffc88a40d981c2037c06c40e188a6478a06fc4530c36463a06cc5c713d2174c01d83d9013e051c13788370fca1e4c3c586790eea092c0f8858d109e036474f839f04be386a06cc46b024a21e47cd40d181a2345a06bc0051ba1035611681150fa903462e980c31a1500f601e806e81870304088403980720e1406a40c181821154000808e8183115406180051d2200344ee825d02b2386471b83d91cb63a242328ce2811f01a4055816f19ba023c03540b7843e0c5403740b58152181c01340ab80d2019a047c08f18c6023203dc07b029101be03d806e811b023465e408f811e32f2049c0931979027609e8cbc808b011465e406980d232f2003c007091d01260d8804880730b9c01c40098012036204dc73d14c90236034808c811f01a40474063816e044202cc30d0101015620b91f1102e1e348618d0b00a71154000404d8046030406940098012007200fc53b0a8602ac03640198cf2017c232911507fa1fcc2be85150fa50056866918700d9002e1658368800f015424640018002002c06b8aa7002a029c03d8261009a097402c800701be056400f8dd1003203440ca8b8716ca2e1438c9016803f000400580d7154e005405380a100f60984026825d00b2001c06f801f03fe02740d2401f80b200042b2800b090e2a9c00a80a700f60984026825d000e037c03180530a02007a031c0a701c6014e0318dd080172a9c0008015014e01ec130804d04ba016400380df159e42242b284fd0022)) (q (ReplayFast.packedGroup 5 0x3a54002863d1d22001c0078035000a18dc03f839d002226143c980511c323a4c165804e8023001c00780050c7a06c4068805300690016007807f00220a7c2b88397000a1a943b6813f000e0e7456780c7002600540e08b0b002e00645d64017860e3d7458040158026003c09f8007073a031c00a8bb9060e3d745da4013800e0e7400780c7038600541838b971eba2d7a008c00f000a04fc00385711612070c5ca4005801e00d403f83970ae22b3c00381b10022004c00b801d0ed602dc002806f00e60bac10d805b0a46006c00f8021038606f44f58c168043001c0d889eb176e07045d7401f89de140c2a5843f0911006e003839b073a0e8c063829d003e07040e18021053a001c1cd839d0746031c0ff820300460af400d80971761008e00087e30fd224b442986f50de618842f986530c9e1634623402197ce025c5d9401f8002311461f81ff0be6078461e401d801e004c00b801100fe15c439e800f018e00740038acf003100760ff8007073a007414e801b1eba310c0e08be28037006c003401d800e00747ae8c4b03822fb200ec007184e0704630401b987a07045ec4017810200d2009c011001e01fc1cb8571000e005c3b58013072200540e081c30036007c045801d0061007e00381bb072e077a00ec09704423f3a00dc39711b5004e003807f0ae22b3c1cb8013038200bc00cc367036205f200bc07f000e15c41cb80168023003c01a807f002202041cb85710eda001c00bc015038644442818030802b2d1c14f8b948027004c14f829d186d004e620829918750046055803d072e00cc03f400f801215c40038009011e03b403f80cf0362002c59f8e911a16365c3d18a710f26396c4398027084202a401585a1042e099c05f8e888017114c31e848e8013000474a400781d23742002c2e705c201ba001c3d9102a00dc20b8a71003239e2000c11101ae0444389800108a6031400180050bc2010a002c0030e2604440008453018a002c003848701c1000e389800104be020a000c001001600143898003014e02f4041802d225a01a40468fcf01e213c40888713001203142418ab50355002655a8bba80070004088800b000a1c4c00480030dd20d9c0288105009a159404484f70a0603c2004c0050016000400784f70a06008c00581110e26001401a80c3001e13f407080c5090613dc000850301e2056403a801f0035000600587130f5a00240009181001f0444389809101de120c06240018e260004004c35701050006088800108a61c4c3d6800f06c60244077816d0011003e08884530e2605f44c680490022063a000c11108a6001400080348017001408887130016) (q (ReplayFast.packedGroup 4 0x1c4c28e5b00121e4c3c587910f2a004c00e8017120a21cc3e085a11d12003c2c585890032008c6e883d90ba6029474987b70b7a11ac092877f0bf6144c2998525000a0002007c07f0016001c00480031cb6004c5e280191d25001e0768d0a80070034001800b0ba6008c20b8011018600246858e89130a29c441b87930f1e1dcc6cb86790ffa06cc00384af05760b2c16481190b8a38640078fd7002a10fc00f86c900363a4c04380248023008c6e840038016174c061800d082e002c011846500be3744685898514e220dc3c5878f0ee619e440a880f0b120304001400b9d220024008800a804b074c088400b80160442011c03b022100860478110803f0154088401d804e044200dc0250221006610b8110802f00ac0884001800246b2002c005241100560028344801b003471b401388420442008c5710221003e6e88111011e003c6858111000200447f58e94802304440068cd90f1e203c3c584130842004471b8cd90f1e203c0d9911f07a2129c2c3800102223a5472d8e890c6e29c46cb802901b60b2401c80868023003440a8e371cb6447c1e88a7100be000c23286790b120302007cd0b022200140478cd90f261f7c03f86591d2500360068110800b00140884007a1861e3c40781b3006e105c25788711cf203543f240058002) (ReplayFast.packedGroup 0 0x840058003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30804 : (runProg 6 (evenMask 217) (s30804,get4 s30804 0) p30804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h86 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s30804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z921 82) 86),Z4454,(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,⟨Z1791,Z5144,Z1791,Z1791⟩,⟨Z2831,(R (R Z7675 u46 46) u110 110),Z2831,Z2831⟩⟩,⟨⟨(R Z164 u8 8),Z3841,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,Z4598,Z1182,Z1182⟩,⟨Z2048,Z6738,Z2048,Z2048⟩,⟨(R u121 Z2974 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4066,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R (R Z4738 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3247⟩,⟨⟨(R Z723 u110 110),Z4212,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1580 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),(R (R Z7251 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z4494,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1849 108),Z5180,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2863,(R (R Z7729 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3880,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4632,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u121 Z2106 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u108 Z3090 108),(R (R Z7849 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4098,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z4760 u8 8) u72 72),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7049 u52 52) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3271⟩,⟨⟨Z768,Z4250,Z768,Z768⟩,⟨Z1622,(R (R Z4898 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2594,Z7285,Z2594,Z2594⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1027 82),Z4530,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1892 101),Z5568,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2901,Z7760,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3996 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u25 25),Z4666,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2163,(R (R Z6872 u46 46) u110 110),Z2163,Z2163⟩,(R u121 Z3144 121)⟩,⟨⟨Z608,Z4138,Z608,Z608⟩,⟨(R Z1524 u22 22),(R (R Z4787 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2415,Z7135,Z2415,Z2415⟩,Z3293⟩,⟨⟨Z793,Z4312,Z793,Z793⟩,⟨Z1647,Z5065,Z1647,Z1647⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7451,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3791,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 (R u82 Z1140 82) 86),Z4564,(R u86 (R u82 Z1140 82) 86),(R u86 (R u82 Z1140 82) 86)⟩,⟨(R u37 Z1961 37),Z5847,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z496,(R (R Z4028 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1379 91),Z4706,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u13 Z676 13),Z4170,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1542,(R (R Z4834 u8 8) u72 72),Z1542,Z1542⟩,⟨(R Z2460 u44 44),(R (R Z7167 u52 52) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3310⟩,⟨⟨(R Z824 u72 72),Z4410,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5111,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u86 Z2794 86),(R (R Z7639 u52 52) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z926 82) 86),Z4462,(R u86 (R u82 Z926 82) 86),(R u86 (R u82 Z926 82) 86)⟩,⟨(R Z1812 u103 103),Z5161,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2841,(R (R Z7682 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1194,Z4606,Z1194,Z1194⟩,⟨(R Z2058 u103 103),Z6754,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4074,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),(R (R Z7022 u46 46) u110 110),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u13 Z728 13),Z4222,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u91 Z1590 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z7257,Z2547,Z2547⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z982 91),Z4506,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1857,Z5188,Z1857,Z1857⟩,⟨Z2873,(R (R Z7737 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3885,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u86 Z1231 86),Z4640,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2126,Z6840,Z2126,Z2126⟩,Z3105⟩,⟨⟨(R Z591 u44 44),Z4106,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z4764 u8 8) u72 72),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2388,(R (R Z7078 u52 52) u116 116),Z2388,Z2388⟩,Z3275⟩,⟨⟨(R Z773 u77 77),Z4266,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1628,(R (R Z4902 u8 8) u72 72),Z1628,Z1628⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7289 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4540,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1901 101),Z5604,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2908 u116 116),(R (R Z7765 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z463,(R (R Z4004 u8 8) u72 72),Z463,Z463⟩,⟨(R u82 Z1347 82),Z4676,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6879 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3158⟩,⟨⟨Z612,Z4146,Z612,Z612⟩,⟨(R u86 Z1528 86),(R (R Z4795 u8 8) u72 72),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2427,(R (R Z7141 u52 52) u116 116),Z2427,Z2427⟩,Z3298⟩,⟨⟨(R Z801 u8 8),Z4382,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1651,Z5071,Z1651,Z1651⟩,⟨(R u101 Z2729 101),(R (R Z7462 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1149 21),Z4574,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1971 37),Z5871,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2946,(R (R Z7792 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R Z4036 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1388 91),Z4714,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),(R (R Z6976 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3210 u110 110)⟩,⟨⟨Z683,Z4180,Z683,Z683⟩,⟨Z1549,(R (R Z4842 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u108 Z2468 108),Z7194,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3314⟩,⟨⟨(R Z828 u72 72),Z4426,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1734 u38 38),Z5115,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u86 Z2799 86),Z7647,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z4470,Z936,Z936⟩,⟨(R Z1817 u103 103),Z5169,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2853 u103 103),(R (R Z7699 u46 46) u110 110),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨(R Z1198 u85 85),Z4614,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z6760 u52 52) u116 116),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u121 Z2982 121),(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4082,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,(R (R Z7026 u46 46) u110 110),Z2276,Z2276⟩,(R Z3263 u123 123)⟩,⟨⟨(R u13 Z739 13),Z4230,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u91 Z1597 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z7267,Z2573,Z2573⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z4514,Z1006,Z1006⟩,⟨(R u37 Z1878 37),Z5192,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2887,Z7745,Z2887,Z2887⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3978 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u86 Z1238 86),Z4648,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2141 u44 44),(R (R Z6850 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z596,Z4114,Z596,Z596⟩,⟨Z1506,(R (R Z4768 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2395,(R (R Z7114 u52 52) u116 116),Z2395,Z2395⟩,Z3279⟩,⟨⟨Z777,Z4286,Z777,Z777⟩,⟨Z1632,Z4966,Z1632,Z1632⟩,⟨(R (R Z2641 u116 116) u123 123),Z7431,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3439⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3776,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 (R u82 Z1132 82) 86),Z4548,(R u86 (R u82 Z1132 82) 86),(R u86 (R u82 Z1132 82) 86)⟩,⟨(R u101 Z1932 101),Z5677,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2917 57),(R (R Z7772 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z478,(R (R Z4012 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1356 u89 89),Z4684,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2198 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3179 u46 46)⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4154,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u86 Z1534 86),(R (R Z4814 u8 8) u72 72),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2433 u103 103),(R (R Z7148 u52 52) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3302⟩,⟨⟨Z807,Z4392,Z807,Z807⟩,⟨Z1655,Z5077,Z1655,Z1655⟩,⟨(R u101 Z2740 101),(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z4582,Z1154,Z1154⟩,⟨Z2011,Z6721,Z2011,Z2011⟩,⟨(R u57 Z2950 57),(R (R Z7803 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,(R (R Z4044 u8 8) u72 72),Z508,Z508⟩,⟨(R u27 Z1395 27),Z4722,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z6992,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z709,Z4188,Z709,Z709⟩,⟨(R u27 Z1559 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2478 108),Z7228,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3319⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4436,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1761,Z5125,Z1761,Z1761⟩,⟨Z2808,Z7652,Z2808,Z2808⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4482,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,Z5175,Z1825,Z1825⟩,⟨(R Z2858 u103 103),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1206,Z4622,Z1206,Z1206⟩,⟨(R u57 Z2076 57),(R (R Z6787 u46 46) u110 110),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7842 u46 46) u110 110),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,⟨Z1446,(R (R Z4756 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u37 (R u13 Z2294 13) 37),(R (R Z7032 u52 52) u116 116),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,Z3267⟩,⟨⟨Z757,Z4240,Z757,Z757⟩,⟨Z1610,(R (R Z4887 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u82 Z2585 82),(R (R Z7280 u46 46) u110 110),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1016 82),Z4522,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1885 37),Z5354,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2894,(R (R Z7756 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3986 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1252 u72 72),Z4658,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2152,Z6860,Z2152,Z2152⟩,(R u121 Z3137 121)⟩,⟨⟨Z603,Z4122,Z603,Z603⟩,⟨Z1513,(R (R Z4780 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2406,Z7129,Z2406,Z2406⟩,Z3283⟩,⟨⟨Z784,Z4300,Z784,Z784⟩,⟨Z1641,Z5039,Z1641,Z1641⟩,⟨(R Z2646 u123 123),Z7445,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1136 86),Z4556,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1938 101),Z5749,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7782 u46 46) u110 110),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z488,(R (R Z4020 u8 8) u72 72),Z488,Z488⟩,⟨(R u27 Z1371 27),Z4694,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,Z6912,Z2207,Z2207⟩,Z3186⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨Z1538,(R (R Z4826 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2444,(R (R Z7160 u46 46) u110 110),Z2444,Z2444⟩,Z3306⟩,⟨⟨Z815,Z4402,Z815,Z815⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5102,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7479 u52 52) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1163 21),Z4590,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6727 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),(R (R Z7807 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,⟨(R u27 Z1399 27),Z4730,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3239⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4202,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R u27 Z1566 27),(R (R Z4851 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u110 110),(R (R Z7234 u52 52) u116 116),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3333⟩,⟨⟨(R u82 Z913 82),Z4444,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1773,Z5134,Z1773,Z1773⟩,⟨Z2824,(R (R Z7661 u46 46) u110 110),Z2824,Z2824⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z922 82) 86),Z4456,(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨Z1799,Z5146,Z1799,Z1799⟩,⟨Z2834,(R (R Z7676 u46 46) u110 110),Z2834,Z2834⟩⟩,⟨⟨(R Z166 u8 8),Z3854,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1183,Z4600,Z1183,Z1183⟩,⟨Z2049,(R (R Z6742 u46 46) u110 110),Z2049,Z2049⟩,⟨(R u121 Z2975 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4068,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R (R Z4739 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),(R (R Z7010 u46 46) u110 110),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3251⟩,⟨⟨Z724,Z4214,Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z7252,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4500,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,Z5181,Z1851,Z1851⟩,⟨Z2867,Z7733,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3881,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4634,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u121 Z2109 121),(R (R Z6833 u46 46) u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u108 Z3094 108),(R (R Z7850 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4100,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4761 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2382,Z7072,Z2382,Z2382⟩,Z3272⟩,⟨⟨Z770,Z4252,Z770,Z770⟩,⟨Z1623,(R (R Z4899 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2606,Z7286,Z2606,Z2606⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1029 82),Z4532,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1893 101),Z5569,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2905,Z7761,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3998 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1331 u18 18) u25 25),Z4668,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2168 u110 110),(R (R Z6873 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z609 108),Z4140,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1525 u22 22),(R (R Z4788 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2418,Z7137,Z2418,Z2418⟩,Z3294⟩,⟨⟨Z796,Z4370,Z796,Z796⟩,⟨Z1648,Z5066,Z1648,Z1648⟩,⟨(R u37 Z2712 37),(R (R Z7455 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1141 86),Z4568,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1962 37),Z5848,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),Z7788,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,(R (R Z4030 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1380 91),Z4708,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z6943,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u13 Z677 13),Z4174,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u86 Z1544 86),(R (R Z4836 u8 8) u72 72),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z7168 u52 52) u116 116),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3311⟩,⟨⟨(R Z825 u72 72),Z4414,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5112,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u86 Z2795 86),Z7643,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 (R u82 Z927 82) 86),Z4464,(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨(R Z1813 u103 103),Z5162,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2845,(R (R Z7683 u52 52) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R Z188 u72 72),Z3861,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),Z4608,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6755,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2979 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4076,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z732,Z4224,Z732,Z732⟩,⟨(R u91 Z1591 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R (R Z7259 u46 46) u110 110),Z2558,Z2558⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z4508,Z985,Z985⟩,⟨(R u108 Z1859 108),Z5189,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2874,Z7738,Z2874,Z2874⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3886,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z4642,Z1232,Z1232⟩,⟨Z2137,(R (R Z6842 u46 46) u110 110),Z2137,Z2137⟩,(R u57 Z3106 57)⟩,⟨⟨Z592,Z4108,Z592,Z592⟩,⟨Z1500,(R (R Z4765 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2389,Z7108,Z2389,Z2389⟩,Z3276⟩,⟨⟨(R Z774 u77 77),Z4270,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1629,(R (R Z4903 u8 8) u72 72),Z1629,Z1629⟩,⟨(R (R Z2619 u52 52) u59 59),Z7424,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4542,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1902 101),Z5634,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2910 u116 116),Z7766,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z471,(R (R Z4006 u8 8) u72 72),Z471,Z471⟩,⟨(R u82 Z1350 82),Z4678,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6880 u52 52) u116 116),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3162⟩,⟨⟨(R u13 Z621 13),Z4148,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1529,(R (R Z4796 u8 8) u72 72),Z1529,Z1529⟩,⟨(R Z2429 u103 103),Z7142,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3299⟩,⟨⟨(R Z802 u8 8),Z4386,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1652,Z5072,Z1652,Z1652⟩,⟨(R u101 Z2732 101),(R (R Z7464 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1150 21),Z4576,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1972 37),Z5872,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2947 57),(R (R Z7793 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,(R (R Z4038 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1390 91),Z4716,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2257 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3211⟩,⟨⟨Z685,Z4182,Z685,Z685⟩,⟨Z1553,(R (R Z4844 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2469,(R (R Z7196 u46 46) u110 110),Z2469,Z2469⟩,Z3315⟩,⟨⟨(R Z829 u72 72),Z4430,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1735 u38 38),Z5116,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2800,(R (R Z7648 u52 52) u116 116),Z2800,Z2800⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z938 27),Z4474,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1818,Z5171,Z1818,Z1818⟩,⟨(R Z2855 u103 103),(R (R Z7701 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z192 u72 72),Z3866,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1199,Z4616,Z1199,Z1199⟩,⟨Z2064,Z6781,Z2064,Z2064⟩,⟨Z2998,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,⟨(R u91 Z1428 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2287 37),(R (R Z7027 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3264⟩,⟨⟨Z744,Z4232,Z744,Z744⟩,⟨(R u91 Z1598 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),(R (R Z7268 u52 52) u116 116),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4516,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u37 Z1879 37),Z5199,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2888,Z7746,Z2888,Z2888⟩⟩,⟨⟨Z343,(R (R Z3980 u8 8) u72 72),Z343,Z343⟩,⟨(R u86 Z1240 86),Z4652,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6852 u52 52) u116 116),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z598 108),Z4116,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1507,(R (R Z4772 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2398,(R (R Z7122 u46 46) u110 110),Z2398,Z2398⟩,Z3280⟩,⟨⟨Z778,Z4292,Z778,Z778⟩,⟨Z1635,Z4978,Z1635,Z1635⟩,⟨(R (R Z2642 u116 116) u123 123),Z7432,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u82 Z1133 82) 86),Z4550,(R u86 (R u82 Z1133 82) 86),(R u86 (R u82 Z1133 82) 86)⟩,⟨(R u101 Z1934 101),Z5734,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2923 57),Z7773,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z480,(R (R Z4014 u8 8) u72 72),Z480,Z480⟩,⟨(R u27 Z1363 27),Z4688,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),Z6906,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3180⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4156,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u86 Z1535 86),(R (R Z4815 u8 8) u72 72),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2434 u103 103),Z7150,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3303⟩,⟨⟨Z809,Z4394,Z809,Z809⟩,⟨Z1656,Z5079,Z1656,Z1656⟩,⟨Z2753,(R (R Z7476 u46 46) u110 110),Z2753,Z2753⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z4584,Z1158,Z1158⟩,⟨Z2017,Z6722,Z2017,Z2017⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,(R (R Z4046 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1396 27),Z4724,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6993,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3234 u59 59)⟩,⟨⟨Z711,Z4190,Z711,Z711⟩,⟨(R u27 Z1560 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2479 108),Z7230,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3322⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4438,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1762,Z5127,Z1762,Z1762⟩,⟨Z2811,(R (R Z7654 u46 46) u110 110),Z2811,Z2811⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4484,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1831,Z5176,Z1831,Z1831⟩,⟨Z2859,(R (R Z7723 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1208,Z4624,Z1208,Z1208⟩,⟨(R u121 Z2093 121),Z6788,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7843 u52 52) u116 116),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z576,Z4092,Z576,Z576⟩,⟨(R u21 Z1449 21),(R (R Z4757 u8 8) u72 72),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 (R u13 Z2296 13) 37),(R (R Z7033 u52 52) u116 116),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,Z3268⟩,⟨⟨Z758,Z4242,Z758,Z758⟩,⟨Z1614,(R (R Z4888 u8 8) u72 72),Z1614,Z1614⟩,⟨(R u82 Z2586 82),(R (R Z7281 u46 46) u110 110),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1018 82),Z4524,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5399,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2895,(R (R Z7757 u46 46) u110 110),Z2895,Z2895⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3988 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z4660,Z1307,Z1307⟩,⟨(R u108 Z2157 108),(R (R Z6869 u46 46) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z604 108),Z4124,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1516,(R (R Z4781 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2411,(R (R Z7131 u46 46) u110 110),Z2411,Z2411⟩,Z3284⟩,⟨⟨Z787,Z4306,Z787,Z787⟩,⟨Z1642,Z5061,Z1642,Z1642⟩,⟨Z2700,(R (R Z7447 u46 46) u110 110),Z2700,Z2700⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3786,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1137 86),Z4558,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1941 101),Z5750,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z491,(R (R Z4022 u8 8) u72 72),Z491,Z491⟩,⟨(R u27 Z1372 27),Z4696,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2222 u123 123),(R (R Z6913 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3188⟩,⟨⟨(R u13 Z672 13),Z4164,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1539,(R (R Z4827 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2445,(R (R Z7161 u46 46) u110 110),Z2445,Z2445⟩,Z3307⟩,⟨⟨Z816,Z4404,Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5104,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u86 Z2783 86),(R (R Z7483 u52 52) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u21 Z1164 21),Z4592,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6729,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),(R (R Z7808 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4054,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1400 27),Z4732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),Z6998,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3240⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4204,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R u27 Z1570 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,Z7235,Z2488,Z2488⟩,Z3337⟩,⟨⟨(R u86 (R u82 Z914 82) 86),Z4446,(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,⟨Z1786,Z5135,Z1786,Z1786⟩,⟨Z2827,(R (R Z7663 u52 52) u116 116),Z2827,Z2827⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z924 82),Z4458,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1801,Z5158,Z1801,Z1801⟩,⟨Z2837,(R (R Z7678 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R Z167 u8 8),Z3858,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1184,Z4602,Z1184,Z1184⟩,⟨Z2051,(R (R Z6744 u52 52) u116 116),Z2051,Z2051⟩,⟨(R u121 Z2976 121),Z7815,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4070,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3252⟩,⟨⟨(R u13 Z725 13),Z4218,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R u91 Z1585 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z7253 u52 52) u116 116),Z2537,Z2537⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4502,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1853 108),Z5182,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2868,(R (R Z7735 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨(R Z295 u72 72),Z3882,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4636,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2112,(R (R Z6835 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u108 Z3097 108),(R (R Z7851 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4102,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z4762 u8 8) u72 72),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2385,Z7073,Z2385,Z2385⟩,Z3273⟩,⟨⟨(R Z771 u77 77),Z4258,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1626,(R (R Z4900 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2613,(R (R Z7287 u52 52) u116 116),Z2613,Z2613⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z4534,Z1032,Z1032⟩,⟨(R u101 Z1898 101),Z5571,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2906 u116 116),(R (R Z7763 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4000 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u82 Z1344 82),Z4670,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2170,(R (R Z6874 u52 52) u116 116),Z2170,Z2170⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z610 108),Z4142,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1526 u22 22),(R (R Z4789 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2420,(R (R Z7139 u46 46) u110 110),Z2420,Z2420⟩,Z3295⟩,⟨⟨(R Z798 u8 8),Z4372,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1649,Z5067,Z1649,Z1649⟩,⟨(R u37 Z2714 37),Z7456,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4570,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u37 Z1969 37),Z5869,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),Z7789,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z498,(R (R Z4032 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1381 91),Z4710,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2254 108),Z6944,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u13 Z679 13),Z4176,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1545,(R (R Z4838 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u108 Z2466 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3312⟩,⟨⟨Z826,Z4420,Z826,Z826⟩,⟨Z1712,Z5113,Z1712,Z1712⟩,⟨(R u86 Z2797 86),Z7644,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 (R u82 Z928 82) 86),Z4466,(R u86 (R u82 Z928 82) 86),(R u86 (R u82 Z928 82) 86)⟩,⟨(R Z1814 u103 103),Z5164,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2847,(R (R Z7684 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R Z189 u72 72),Z3862,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),Z4610,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2060 u72 72) u103 103),(R (R Z6758 u46 46) u110 110),(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u121 Z2980 121),(R (R Z7835 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4078,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),(R (R Z7024 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3260 u123 123)⟩,⟨⟨Z733,Z4226,Z733,Z733⟩,⟨(R u91 Z1592 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z7261 u52 52) u116 116),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z4510,Z989,Z989⟩,⟨(R u108 Z1862 108),Z5190,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2875,Z7739,Z2875,Z2875⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3974 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1234,Z4644,Z1234,Z1234⟩,⟨(R (R Z2139 u44 44) u46 46),Z6843,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,(R u57 Z3111 57)⟩,⟨⟨Z593,Z4110,Z593,Z593⟩,⟨Z1501,(R (R Z4766 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2392,(R (R Z7112 u46 46) u110 110),Z2392,Z2392⟩,Z3277⟩,⟨⟨Z775,Z4276,Z775,Z775⟩,⟨Z1630,Z4905,Z1630,Z1630⟩,⟨Z2632,(R (R Z7428 u46 46) u110 110),Z2632,Z2632⟩,Z3434⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3763,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4544,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1903 101),Z5659,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2911 u116 116),(R (R Z7770 u46 46) u110 110),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z472,(R (R Z4008 u8 8) u72 72),Z472,Z472⟩,⟨Z1352,Z4680,Z1352,Z1352⟩,⟨(R (R Z2195 u44 44) u59 59),Z6892,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3171⟩,⟨⟨(R u13 Z628 13),Z4150,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1530,(R (R Z4797 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2430 u103 103),Z7143,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3300⟩,⟨⟨Z804,Z4388,Z804,Z804⟩,⟨Z1653,Z5074,Z1653,Z1653⟩,⟨(R u101 Z2734 101),Z7466,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),Z4578,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1973 37),Z6714,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2948 57),Z7794,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,(R (R Z4040 u8 8) u72 72),Z506,Z506⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4718,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2258 108),(R (R Z6986 u46 46) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3219⟩,⟨⟨Z688,Z4184,Z688,Z688⟩,⟨(R u27 Z1554 27),(R (R Z4845 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2470,Z7197,Z2470,Z2470⟩,Z3316⟩,⟨⟨Z830,Z4432,Z830,Z830⟩,⟨Z1759,Z5123,Z1759,Z1759⟩,⟨Z2806,Z7649,Z2806,Z2806⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),Z4476,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z5172,Z1819,Z1819⟩,⟨(R Z2856 u103 103),Z7702,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z193 u72 72),Z3868,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),Z4618,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),Z6782,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3052,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4086,Z565,Z565⟩,⟨(R u91 Z1429 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),Z7028,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3265⟩,⟨⟨Z749,Z4234,Z749,Z749⟩,⟨Z1603,(R (R Z4885 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u82 Z2577 82),(R (R Z7278 u46 46) u110 110),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4518,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u37 Z1880 37),Z5282,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2889,(R (R Z7754 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u86 Z1242 86),Z4654,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 Z2145 108),(R (R Z6857 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z600 108),Z4118,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1510,(R (R Z4773 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2401,(R (R Z7124 u52 52) u116 116),Z2401,Z2401⟩,Z3281⟩,⟨⟨Z780,Z4294,Z780,Z780⟩,⟨Z1636,Z4984,Z1636,Z1636⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7438 u46 46) u110 110),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3443⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3782,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z1134 82) 86),Z4552,(R u86 (R u82 Z1134 82) 86),(R u86 (R u82 Z1134 82) 86)⟩,⟨(R u101 Z1935 101),Z5747,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2924 57),Z7774,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z481,(R (R Z4016 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1364 27),Z4690,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2203 108),Z6908,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4158,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1536,(R (R Z4822 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2435,(R (R Z7158 u46 46) u110 110),Z2435,Z2435⟩,Z3304⟩,⟨⟨Z810,Z4396,Z810,Z810⟩,⟨Z1657,Z5081,Z1657,Z1657⟩,⟨Z2764,(R (R Z7477 u46 46) u110 110),Z2764,Z2764⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),Z4586,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z6723,Z2028,Z2028⟩,⟨(R u57 Z2952 57),(R (R Z7805 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z510,(R (R Z4048 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1397 27),Z4726,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),(R (R Z6995 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3236 u59 59)⟩,⟨⟨Z714,Z4198,Z714,Z714⟩,⟨(R u27 Z1564 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2480 108),(R (R Z7232 u46 46) u110 110),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3326⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4440,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1763,Z5131,Z1763,Z1763⟩,⟨Z2813,(R (R Z7656 u52 52) u116 116),Z2813,Z2813⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4486,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),Z5177,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2861,(R (R Z7727 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3876,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1210,Z4628,Z1210,Z1210⟩,⟨(R u121 Z2096 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7844 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z4758 u8 8) u72 72),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u101 Z2313 101),Z7038,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3269⟩,⟨⟨Z759,Z4244,Z759,Z759⟩,⟨Z1620,(R (R Z4892 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u82 Z2587 82),(R (R Z7282 u46 46) u110 110),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,Z4526,Z1021,Z1021⟩,⟨(R u101 Z1890 101),Z5514,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2899,(R (R Z7758 u46 46) u110 110),Z2899,Z2899⟩⟩,⟨⟨Z406,(R (R Z3994 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1328 u18 18) u25 25),Z4662,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u108 Z2158 108),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z606 108),Z4126,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1519,(R (R Z4782 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2412,(R (R Z7133 u52 52) u116 116),Z2412,Z2412⟩,Z3291⟩,⟨⟨Z789,Z4308,Z789,Z789⟩,⟨Z1644,Z5062,Z1644,Z1644⟩,⟨(R u37 Z2703 37),Z7448,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3787,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1138 82) 86),Z4560,(R u86 (R u82 Z1138 82) 86),(R u86 (R u82 Z1138 82) 86)⟩,⟨(R u37 Z1959 37),Z5751,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),(R (R Z7784 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z492,(R (R Z4024 u8 8) u72 72),Z492,Z492⟩,⟨(R u27 Z1374 27),Z4702,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),Z6935,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3195⟩,⟨⟨(R u13 Z673 13),Z4166,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u86 Z1540 86),(R (R Z4828 u8 8) u72 72),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2455,(R (R Z7162 u46 46) u110 110),Z2455,Z2455⟩,Z3308⟩,⟨⟨Z819,Z4406,Z819,Z819⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5106,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2790,(R (R Z7484 u52 52) u116 116),Z2790,Z2790⟩,Z3546⟩⟩,⟨⟨⟨Z161,Z3839,Z161,Z161⟩,⟨Z1167,Z4594,Z1167,Z1167⟩,⟨(R (R Z2035 u8 8) u38 38),Z6731,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),Z7810,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4056,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),Z6999,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3245⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4208,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u27 Z1571 27),(R (R Z4853 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),(R (R Z7242 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩,⟨⟨(R u86 (R u82 Z916 82) 86),Z4448,(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,⟨Z1787,Z5136,Z1787,Z1787⟩,⟨Z2829,(R (R Z7673 u46 46) u110 110),Z2829,Z2829⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z925 82),Z4460,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1811,Z5159,Z1811,Z1811⟩,⟨Z2839,Z7679,Z2839,Z2839⟩⟩,⟨⟨Z176,Z3859,Z176,Z176⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨Z2054,Z6749,Z2054,Z2054⟩,⟨(R u121 Z2977 121),Z7817,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4072,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z7014,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3257⟩,⟨⟨(R u13 Z726 13),Z4220,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u91 Z1586 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z7255,Z2541,Z2541⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4504,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1855 108),Z5187,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2869,Z7736,Z2869,Z2869⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u86 Z1229 86),Z4638,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2117,Z6839,Z2117,Z2117⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z4763 u8 8) u72 72),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨Z2386,(R (R Z7076 u46 46) u110 110),Z2386,Z2386⟩,Z3274⟩,⟨⟨(R Z772 u77 77),Z4262,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1627,(R (R Z4901 u8 8) u72 72),Z1627,Z1627⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7288 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3415⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3758,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1040 u116 116),Z4538,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1899 101),Z5572,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2907 u116 116),(R (R Z7764 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z459,(R (R Z4002 u8 8) u72 72),Z459,Z459⟩,⟨Z1345,Z4672,Z1345,Z1345⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z6878 u52 52) u116 116),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,Z3155⟩,⟨⟨(R u108 Z611 108),Z4144,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1527,(R (R Z4792 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2424,Z7140,Z2424,Z2424⟩,Z3297⟩,⟨⟨(R Z799 u8 8),Z4378,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1650,Z5070,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7457 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z4572,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5870,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7791 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z499,(R (R Z4034 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1387 91),Z4712,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2255 108),Z6972,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z682,Z4178,Z682,Z682⟩,⟨(R u86 Z1546 86),(R (R Z4840 u8 8) u72 72),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u108 Z2467 108),Z7190,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3313⟩,⟨⟨(R Z827 u72 72),Z4422,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1726,Z5114,Z1726,Z1726⟩,⟨(R u86 Z2798 86),(R (R Z7646 u46 46) u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z933 82),Z4468,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1815,Z5165,Z1815,Z1815⟩,⟨Z2850,(R (R Z7693 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z190 u72 72),Z3863,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),Z4612,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2061 u72 72) u103 103),Z6759,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u121 Z2981 121),(R (R Z7836 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4080,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),(R (R Z7025 u46 46) u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u13 Z738 13),Z4228,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u91 Z1596 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2567 u18 18) u52 52),(R (R Z7266 u46 46) u110 110),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z4512,Z995,Z995⟩,⟨(R Z1867 u116 116),Z5191,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2879,(R (R Z7744 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3976 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1236,Z4646,Z1236,Z1236⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6844 u52 52) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z595 108),Z4112,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1504,(R (R Z4767 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2394,Z7113,Z2394,Z2394⟩,Z3278⟩,⟨⟨(R Z776 u77 77),Z4280,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1631,Z4917,Z1631,Z1631⟩,⟨Z2639,(R (R Z7430 u52 52) u116 116),Z2639,Z2639⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4546,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5661,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2915 57),Z7771,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z475,(R (R Z4010 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1353 82),Z4682,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2197 108),(R (R Z6895 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3173⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4152,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1533,(R (R Z4798 u8 8) u72 72),Z1533,Z1533⟩,⟨(R Z2432 u103 103),(R (R Z7146 u46 46) u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3301⟩,⟨⟨Z806,Z4390,Z806,Z806⟩,⟨Z1654,Z5076,Z1654,Z1654⟩,⟨(R u101 Z2738 101),(R (R Z7474 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),Z4580,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1974 37),Z6716,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2949 57),Z7795,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,(R (R Z4042 u8 8) u72 72),Z507,Z507⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3232 u59 59)⟩,⟨⟨Z708,Z4186,Z708,Z708⟩,⟨(R u27 Z1558 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R (R Z7198 u52 52) u116 116),Z2471,Z2471⟩,Z3317⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4434,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1760,Z5124,Z1760,Z1760⟩,⟨Z2807,Z7650,Z2807,Z2807⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4478,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,Z5174,Z1822,Z1822⟩,⟨(R Z2857 u103 103),(R (R Z7708 u52 52) u116 116),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3873,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1201,Z4620,Z1201,Z1201⟩,⟨(R u57 Z2070 57),Z6785,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7840 u46 46) u110 110),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,⟨(R u91 Z1430 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R (R Z7031 u52 52) u116 116),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3266⟩,⟨⟨Z755,Z4238,Z755,Z755⟩,⟨Z1606,(R (R Z4886 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2584,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z2584,Z2584⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u52 52),Z4520,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1882 37),Z5333,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2893,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3984 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1245,Z4656,Z1245,Z1245⟩,⟨(R u108 Z2147 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z602,Z4120,Z602,Z602⟩,⟨Z1512,(R (R Z4777 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2404,Z7128,Z2404,Z2404⟩,Z3282⟩,⟨⟨Z783,Z4298,Z783,Z783⟩,⟨Z1640,Z5038,Z1640,Z1640⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7440 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨(R u86 Z1135 86),Z4554,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1937 101),Z5748,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2926 57),Z7775,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z486,(R (R Z4018 u8 8) u72 72),Z486,Z486⟩,⟨(R u27 Z1365 27),Z4692,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2205 108),(R (R Z6911 u46 46) u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4160,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u86 Z1537 86),(R (R Z4824 u8 8) u72 72),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2443,(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),Z2443,Z2443⟩,Z3305⟩,⟨⟨Z813,Z4400,Z813,Z813⟩,⟨Z1658,Z5084,Z1658,Z1658⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7478 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1162 21),Z4588,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2032 u38 38),(R (R Z6725 u46 46) u110 110),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7806 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,Z4050,Z511,Z511⟩,⟨(R u27 Z1398 27),Z4728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6996,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z718 u77 77),Z4200,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u27 Z1565 27),(R (R Z4850 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2481,Z7233,Z2481,Z2481⟩,Z3331⟩,⟨⟨(R u86 (R u82 Z910 82) 86),Z4442,(R u86 (R u82 Z910 82) 86),(R u86 (R u82 Z910 82) 86)⟩,⟨Z1765,Z5132,Z1765,Z1765⟩,⟨Z2815,Z7658,Z2815,Z2815⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4490,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1848,Z5179,Z1848,Z1848⟩,⟨Z2862,(R (R Z7728 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3879,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1219,Z4630,Z1219,Z1219⟩,⟨(R u121 Z2102 121),(R (R Z6823 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7845 u52 52) u116 116),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z582,Z4096,Z582,Z582⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z4759 u8 8) u72 72),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u101 Z2316 101),(R (R Z7047 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3270⟩,⟨⟨Z760,Z4246,Z760,Z760⟩,⟨Z1621,(R (R Z4896 u8 8) u72 72),Z1621,Z1621⟩,⟨(R Z2588 u116 116),(R (R Z7283 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1026 82),Z4528,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1891 101),Z5567,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2900,(R (R Z7759 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z3995 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R (R Z1329 u18 18) u25 25),Z4664,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u108 Z2159 108),(R (R Z6871 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z607 108),Z4134,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1521 u22 22),(R (R Z4785 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2414,Z7134,Z2414,Z2414⟩,Z3292⟩,⟨⟨Z790,Z4310,Z790,Z790⟩,⟨Z1646,Z5064,Z1646,Z1646⟩,⟨(R u37 Z2708 37),(R (R Z7449 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1139 82) 86),Z4562,(R u86 (R u82 Z1139 82) 86),(R u86 (R u82 Z1139 82) 86)⟩,⟨(R u37 Z1960 37),Z5752,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),(R (R Z7785 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z495,(R (R Z4026 u8 8) u72 72),Z495,Z495⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4704,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2251 108),(R (R Z6940 u46 46) u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3197⟩,⟨⟨(R u13 Z674 13),Z4168,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u86 Z1541 86),(R (R Z4831 u8 8) u72 72),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z7163 u52 52) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3309⟩,⟨⟨Z822,Z4408,Z822,Z822⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5108,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u86 Z2792 86),(R (R Z7485 u52 52) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3550⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3840,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1180,Z4596,Z1180,Z1180⟩,⟨(R (R Z2037 u8 8) u38 38),Z6733,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4058,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),(R (R Z7003 u46 46) u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3246⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4210,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u27 Z1572 27),(R (R Z4854 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2499 57),Z7249,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3341⟩,⟨⟨(R u86 (R u82 Z920 82) 86),Z4450,(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨Z1788,Z5137,Z1788,Z1788⟩,⟨Z2830,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z2830,Z2830⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30804 ok30804)
