import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s36122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8781713125362212110384) (lf 57349)) (node (lf 7315365937) (lf 810734804009386014) (lf 7315365937) (lf 7315365937)) (node (lf 5436465223) (lf 1117024662405972040) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399416012) (lf 6936606350433440595976) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 9445804931310846591046) (lf 7379454317793297612932)) (node (lf 1515699) (lf 1135032460087623780) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 1071955126732570632) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 8707854069482969071624) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253527) (lf 878304192522305566) (lf 1253527) (lf 1253527)) (node (lf 139101174472891) (lf 9150548916650155622428) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 12013142052) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 8191345237617185357836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297089473536049180) (lf 1144021520621748288) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1613893) (lf 1080980470479093806) (lf 1613893) (lf 1613893)) (node (lf 64328208785445) (lf 1112497972765573188) (lf 64328208785445) (lf 64328208785445)) (node (lf 141303956250849) (lf 999902477677985828) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597587) (lf 3227975) (lf 999902477678149692) (lf 1597587)) (node (lf 1071961176731410598) (lf 1008901983707070510) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 9298185957018279116896) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 8191047997842755108872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745353863) (lf 3383707) (lf 8781713150650979549278) (lf 11745353863)) (node (lf 3825639465) (lf 1080987066072563736) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 98415686582284) (lf 16711753881) (lf 16711753881)) (node (lf 2040055) (lf 8707556834106585333772) (lf 2040055) (lf 2040055))) (node (node (lf 837756402579759250) (lf 963877533915988008) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341807) (lf 8264925058224903012382) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862871) (lf 846773490995847216) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 1062934181702828058) (lf 2089087) (lf 2089087))) (node (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 1144046258828066868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 108857020432435) (lf 131407143297191) (lf 131407143297191)) (node (lf 3358983) (lf 1153030364848504868) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1105927) (lf 3490133) (lf 8191246189211708604484) (lf 1105927)) (node (lf 132504104607889) (lf 131953878761530) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804051) (lf 1135043461646352504) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 792708306576998408) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269907) (lf 117660831580246) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 1153057303689166860) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 792710505600253964) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361549) (lf 878307492533633076) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 70925010329681) (lf 1062947930162167856) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 9445579727140221845530) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3825541157) (lf 1144037459110920259) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1135039059975962682) (lf 5436416069) (lf 5436416069)) (node (lf 1621361843396968520) (lf 1153057307581481030) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3408153) (lf 7305757426680649449520) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8781713136357328388164) (lf 1122313)) (node (lf 11363464596172608782372) (lf 1144024266179592264) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641372183) (lf 792708309194244104) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8117450172732132589576) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519223940) (lf 131954482806808) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723839311931) (lf 1080966175619760156) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 999883785980239898) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 8117450174931155845132) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12819095707) (lf 1026927929907249210) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 8486529186987256873000) (lf 141300197695665) (lf 141300197695665)) (node (lf 106993846205060452603936802) (lf 1112510066856788028) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304359002361) (lf 8707854079378573721626) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 876603) (lf 1144052856904466556) (lf 876603) (lf 876603)) (node (lf 1925325) (lf 8412670170690432434248) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 1112511168515915868) (lf 16846282987) (lf 16846282987)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 882808886426894396) (lf 286727)) (node (lf 7315169293) (lf 1116979578671136798) (lf 7315169293) (lf 7315169293)) (node (lf 7449731143) (lf 8412724220483030745172) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 8117197971152999383048) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 147336437276676) (lf 3449251) (lf 1153042459476590672) (lf 147336437276676)) (node (lf 2023609) (lf 1144040758854008934) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 1112473779751305228) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 8781650052977196253192) (lf 16980549861) (lf 16980549861))) (node (node (lf 1515673) (lf 1008913529518686238) (lf 1515673) (lf 1515673)) (node (lf 106115557138589) (lf 9150593952646429409308) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298154428528259072156) (lf 120958292295716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653501) (lf 8707863078881247084556) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 811043) (lf 1026930679290298440) (lf 811043) (lf 811043)) (node (lf 11953940559313576148996) (lf 1144046258425413678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134156258156770) (lf 990899682174271556) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506747171700960) (lf 891820483057057828) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8191345264005464424508) (lf 872488965)) (node (lf 35737416622121) (lf 864790094165835828) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1144046261780856928) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017742) (lf 846751500763168776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113261375783046) (lf 3309953) (lf 113261375783046) (lf 113261375783046)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 1117010369560772760) (lf 999876089398845452) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039929) (lf 846753699786424332) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952621714) (lf 131954482937896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341871) (lf 1080969474288910366) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 882803945067020336) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747966) (lf 792718202181648410) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503532199) (lf 1026938375871692886) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 8486403096093294919738) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 990900781685899334) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211529) (lf 130849266335780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 990899676335702084) (lf 4764917767)) (node (lf 1080969475564880016) (lf 1026926277821235264) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832804051) (lf 16576307236) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 8781442887394336833544) (lf 958547) (lf 958547))) (node (node (lf 10537345171) (lf 126456924602470) (lf 10537345171) (lf 10537345171)) (node (lf 4228341787) (lf 9371702679952213475356) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 792718200235491354) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 8781442889593360089100) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1008913530995081268) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862567473) (lf 8486403086197690269736) (lf 70922862567473) (lf 70922862567473)) (node (lf 6510321745) (lf 1153018270221000752) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 8707745992987516633114) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 3825541129) (lf 1117018065000661092) (lf 3825541129) (lf 3825541129)) (node (lf 13490512069) (lf 9298059838636526469184) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 122052099571763) (lf 1925227) (lf 1925227)) (node (lf 3244315) (lf 8707709976285125509168) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 999907975236288582) (lf 79791760605869319544422404)) (node (lf 11363716799950764785700) (lf 1135023663994601556) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12618104422856248573974) (lf 891787497708085256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056518695862450) (lf 9445615746041636225032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 878288799225069596) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 7822320292945868685340) (lf 4094124061) (lf 4094124061)) (node (lf 12839492374438441811996) (lf 1071955127940530202) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 9445615748240659480588) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581552459926) (lf 1135014320964337722) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 9150620980841263448104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772475619) (lf 1062952873400696883) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969585) (lf 882802288551657508) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 401421) (lf 1035911486843437080) (lf 401421) (lf 401421)) (node (lf 1794243) (lf 9371909869724328706120) (lf 1794243) (lf 1794243)) (node (lf 8389501035) (lf 1071977669606621276) (lf 8389501035) (lf 8389501035)) (node (lf 3440943) (lf 990888681219424304) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 8781532987974186729532) (lf 1106053)) (node (lf 4228259887) (lf 837761899331797032) (lf 4228259887) (lf 4228259887)) (node (lf 1695943) (lf 1080990368634028116) (lf 1695943) (lf 1695943)) (node (lf 13503516619794991923246) (lf 9445363544462503018504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112159850864772) (lf 3219847) (lf 1071986461069115472) (lf 112159850864772)) (node (lf 1564839) (lf 1080949682676662296) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 135799081566220) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 693631310845132812) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404224882845128286226) (lf 1135014319085289502) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1135012671898730676) (lf 9298185919634883772444) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332690001951) (lf 129749620252708) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 9445795892225754628108) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3557105701) (lf 1135017070347386952) (lf 3557105701) (lf 3557105701)) (node (lf 7822338331541218279556) (lf 1080966177230372916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134156258156740) (lf 1062957276212330564) (lf 134156258156740) (lf 134156258156740)) (node (lf 9482770504547611443392) (lf 1062957271447273508) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 8707863105269526151228) (lf 4630618117)) (node (lf 97318524493969) (lf 1035926880006225972) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 1080990369707769956) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 990866690986508296) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 107213659177000) (lf 11879456909) (lf 11879456909)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 1062926485121556492) (lf 6241869907) (lf 6241869907)) (node (lf 17249018101) (lf 990868890009763852) (lf 17249018101) (lf 17249018101))) (node (node (lf 6241361947) (lf 878307492130979886) (lf 6241361947) (lf 6241361947)) (node (lf 12953575583) (lf 1080987066475216926) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194654) (lf 891811144321777712) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 8781442897289941483546) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 1080987068354265146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040425) (lf 1062958370958917683) (lf 6913040425) (lf 6913040425)) (node (lf 3178765) (lf 1071977664975962148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3195229) (lf 1153029265336959044) (lf 10134560903)) (node (lf 483379) (lf 1135012668878323776) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 693629112828510216) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 846751502105542664) (lf 2023669) (lf 2023669))) (node (node (lf 14295474329) (lf 139651064135806) (lf 14295474329) (lf 14295474329)) (node (lf 855787295844221082) (lf 1080959578549895196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 882803943590625306) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 846753701128798220) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832607389) (lf 1116999922052169780) (lf 14832607389) (lf 14832607389)) (node (lf 8657575985) (lf 8265096200508301541416) (lf 8657575985) (lf 8657575985)) (node (lf 141302345490653) (lf 891816085010481203) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 8117459189826991996954) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 828759099802173576) (lf 1117019164512288870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 110514207752328) (lf 9298167925027583557696) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255299691) (lf 129750358917200) (lf 8255299691) (lf 8255299691)) (node (lf 3178785) (lf 882802289357127728) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110512261111941) (lf 3260783) (lf 8191345269503022563398) (lf 110512261111941)) (node (lf 1098981675520925874) (lf 1026943870007279712) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038151) (lf 98415418146824) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 8781541966586139164680) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 963877533110681628) (lf 10671546503) (lf 10671546503)) (node (lf 4362575901) (lf 9150485866255372320796) (lf 4362575901) (lf 4362575901)) (node (lf 139103053766813) (lf 103358119960612) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 8707754992490189996044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509813785) (lf 963877535526600768) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1135039058768003112) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1071960072789655603) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 999895880608120868) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 892965) (lf 837755302262030364) (lf 892965) (lf 892965)) (node (lf 14832738501) (lf 8486529204579442917448) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 1153057309057876060) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 1153018270220681264) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 8707755018878469062716) (lf 1204359)) (node (lf 12819243183) (lf 1026913083681701928) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 9298276022413756923988) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 7231817306008113594376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745239175) (lf 3441021) (lf 8781650099156684619868) (lf 11745239175)) (node (lf 2023591) (lf 9150395792063801491480) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 882803942651101196) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 7305604284502109274124) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501148690) (lf 878304193193394216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362592315) (lf 1135039057962696732) (lf 4362592315) (lf 4362592315)) (node (lf 105784551419033653416149022) (lf 130849266098212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345000124) (lf 891797393312612378) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8412616116499787612212) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1071964475467087940) (lf 7449927751) (lf 7449927751)) (node (lf 3227907) (lf 990900775847247908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 9445795918614033694780) (lf 13221568645)) (node (lf 132503030849681) (lf 864793392700719162) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531274456545771588) (lf 1117024664285020260) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 141303419363505) (lf 1152996279987765256) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 107214867136570) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 7822176177757792567324) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 1071955127001006092) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 1152998479011020812) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 1116999921649516590) (lf 4093878285) (lf 4093878285)) (node (lf 17114325179) (lf 1144046257351671838) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 990888681219186736) (lf 1843297) (lf 1843297)) (node (lf 140204578824415) (lf 846761397710192666) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3288670247) (lf 131956428505155) (lf 3288670247) (lf 3288670247)) (node (lf 40136939708425) (lf 9298185936127558189114) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121000009) (lf 1071965570347876403) (lf 8121000009) (lf 8121000009)) (node (lf 3293453) (lf 1153043558988234788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3211615) (lf 9445723865418042146884) (lf 1368199)) (node (lf 1532083) (lf 1035937875122503752) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 98415417786376) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 8781496930589865377800) (lf 2007219) (lf 2007219))) (node (node (lf 810733705035399300) (lf 954870333587488792) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1126004372998078618) (lf 1080962877084827676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294557) (lf 84667764465690) (lf 51133398294557) (lf 51133398294557)) (node (lf 9372081034554964132026) (lf 8781496932788888633356) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6375596059) (lf 900827140340645946) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 1080981569588084776) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 103362079621180) (lf 1859683) (lf 1859683)) (node (lf 70926620958785) (lf 1062934181703188506) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 828759099802173576) (lf 138554572824700) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1486246157188972610) (lf 1135039060378615872) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16040960235) (lf 135805658841168) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 8781532981377116962864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3391859) (lf 8781650087062056714310) (lf 110512261243017)) (node (lf 417831) (lf 1135030261064368224) (lf 417831) (lf 417831)) (node (lf 9076798001593970114710) (lf 990866692798906376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 1062924286098538504) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 1080980469271134236) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053717709) (lf 135802839924772) (lf 139103053717709) (lf 139103053717709)) (node (lf 141304224768189) (lf 999876089399083020) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6510092317) (lf 131954280783936) (lf 6510092317) (lf 6510092317)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1153024867290767420) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751809) (lf 882808885621522468) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 4094042149) (lf 1026906486611935260) (lf 4094042149) (lf 4094042149)) (node (lf 14832738445) (lf 9371972920119112007752) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 1071986465699643500) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408183) (lf 9445723854422925869104) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 9445795912016963928112) (lf 155653)) (node (lf 7315267597) (lf 963857191340261406) (lf 7315267597) (lf 7315267597)) (node (lf 6376005711) (lf 1135039060915486792) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 7231754255613330292744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7379454317793767399558) (lf 3375481) (lf 999920069864292432) (lf 7379454317793767399558)) (node (lf 1564857) (lf 1144039659342381156) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 1112519958971924488) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8781641045777941495816) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665309) (lf 9371909845535072895004) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265136760400524181660) (lf 7986610212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719069) (lf 8707854071681992327180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1297089473536049176) (lf 954873085252239432) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 55531042054213) (lf 1080987067548958766) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 107764152664132) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303956250817) (lf 1062952873400696868) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597603) (lf 3293511) (lf 1062952873400860732) (lf 1597603)) (node (lf 1450033) (lf 1035923581471342638) (lf 1450033) (lf 1450033)) (node (lf 184724396580936) (lf 1080990369439334496) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485287) (lf 8707556831907562078216) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13892968607) (lf 3408255) (lf 9445804944504986124382) (lf 13892968607)) (node (lf 3825639449) (lf 1144046256949018648) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 135799081926668) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2089207) (lf 8781343810401557757964) (lf 2089207) (lf 2089207))) (node (node (lf 981871590655615122) (lf 1008913530189774888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341791) (lf 7379508364282998194206) (lf 4228341791) (lf 4228341791)) (node (lf 123710025162911) (lf 846775148047990832) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 6936768489915630878746) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 127008023060679) (lf 8265006138411358617658) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 108863664291910) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3383707) (lf 120952453726244) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 864788446912512144) (lf 1116994971833925690) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916741) (lf 1144050660901109880) (lf 14295916741) (lf 14295916741)) (node (lf 140753663541424) (lf 8117360100739585015816) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1728659) (lf 123154966773827) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 1080956280014962716) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 84665818185754) (lf 14832853203) (lf 14832853203)) (node (lf 8523833451) (lf 8117360102938608271372) (lf 8523833451) (lf 8523833451))) (node (node (lf 12684861595) (lf 900827139937992756) (lf 12684861595) (lf 12684861595)) (node (lf 4362592305) (lf 7379562412976084877352) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 1112519961656279088) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 7305793443383040573466) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751766537) (lf 1144037463741677664) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 1144046259230720058) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621351947657871400) (lf 120952453726259) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3490073) (lf 846773492338098224) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 9445795923012080205892) (lf 40134926082057)) (node (lf 93091568025198314593337380) (lf 1008922874427998292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 1112485874110955528) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056371) (lf 8191237149027105013768) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519273092) (lf 1116999920173121560) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 68725718556701) (lf 999897533902471194) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492541) (lf 8191237151226128269324) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579355) (lf 1035935129162006586) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118384) (lf 1080989266169593896) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 999902477677985843) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002353) (lf 8781641055673546145818) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1342130966965370914) (lf 810731505474502680) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695939) (lf 1080980472223924296) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 1062970470351863900) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244331) (lf 8707755012281399296048) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3440961) (lf 8117450201319434911804) (lf 548871)) (node (lf 7315365901) (lf 1134993977180651550) (lf 7315365901) (lf 7315365901)) (node (lf 7449862223) (lf 1080987070099095636) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 8190984947447971807240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479126669) (lf 3506553) (lf 1062971565098647632) (lf 112710479126669)) (node (lf 1564851) (lf 136355549151352) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 76969236791308) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 8781713103371979554824) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472885) (lf 9371954881531346681884) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976408625308) (lf 135804450734116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224522429) (lf 8781650055176219508748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15235080355) (lf 1035937878545055816) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565910645915652) (lf 7084387492795500675124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 129757741859012) (lf 999906881429028932) (lf 129757741859012) (lf 129757741859012)) (node (lf 9482770506747171700928) (lf 107757508788260) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 8707854098070271393852) (lf 2483101701)) (node (lf 4362477609) (lf 900818891184865332) (lf 4362477609) (lf 4362477609)) (node (lf 14698602707) (lf 9298276029010826690656) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 882780298319003656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113261375897744) (lf 107212585435160) (lf 113261375897744) (lf 113261375897744)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 999897532962947084) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8658034805) (lf 882782497342259212) (lf 8658034805) (lf 8658034805))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8486403080700132130846) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 882802291974373424) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 8117360110635189665818) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11745419427) (lf 1035945575126450262) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 1080973874214535226) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 1112510067527876678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227913) (lf 140746078945316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 999906875724660804) (lf 4765048839)) (node (lf 1080969475564830864) (lf 1035933477075992640) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14832804037) (lf 135805658841139) (lf 14832804037) (lf 14832804037)) (node (lf 1007699) (lf 9445525674049088651272) (lf 1007699) (lf 1007699))) (node (node (lf 12147957907) (lf 16107724944) (lf 12147957907) (lf 12147957907)) (node (lf 8254873627) (lf 6641611578635998052380) (lf 8254873627) (lf 8254873627)) (node (lf 16846151899) (lf 806241100657721370) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 9445525676248111906828) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 1026927929504596020) (lf 121508719730843) (lf 121508719730843)) (node (lf 8657575997) (lf 1080973873006575656) (lf 8657575997) (lf 8657575997)) (node (lf 8657838173) (lf 1153057306105086000) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 8781532969282489057306) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 89462576903014139050622984) (lf 1135032463510175844) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 9371846814931498893376) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 135804584968272) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 8781496952580097933360) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205152083657170950) (lf 3195245) (lf 1062958370958999622) (lf 9740205152083657170950)) (node (lf 12685090997) (lf 1008923973939626070) (lf 12685090997) (lf 12685090997)) (node (lf 103367511432038389123694614) (lf 891811141637423112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 878300893853155356) (lf 10671562903) (lf 10671562903)) (node (lf 8389107771) (lf 8265042150715703230492) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218715) (lf 1112519960179884058) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 891789697402585100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2080612377) (lf 1144021520219095098) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231119024) (lf 9298194933431208296488) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 1062952878165819452) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969569) (lf 891809487940616228) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 892977) (lf 1116976280136253464) (lf 892977) (lf 892977)) (node (lf 1925315) (lf 1080987069293789256) (lf 1925315) (lf 1925315)) (node (lf 8389501029) (lf 1112519964609069148) (lf 8389501029) (lf 8389501029)) (node (lf 3309873) (lf 999895880608383024) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 9445615774628938547260) (lf 1204357)) (node (lf 7449485359) (lf 900812294115098664) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1117024663211278420) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 693629111821877256) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112160656195725) (lf 3375485) (lf 1153051255569743952) (lf 112160656195725)) (node (lf 1564823) (lf 9150296712871999160344) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 806241099718197260) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 6493947545257412608012) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404368998033204142098) (lf 1144021518340046878) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1135012671898730652) (lf 1080990364875931676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 69825498701855) (lf 129754385448996) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 792718200034066458) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6778331173) (lf 1144024264971190339) (lf 6778331173) (lf 6778331173)) (node (lf 8412634141899923931268) (lf 9297996781644673400884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1062957272185798724) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 1071964470836232228) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 8781650081564498575420) (lf 4630814725)) (node (lf 132503030849705) (lf 131953476108340) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 9150621013826612281444) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 999873890375467016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11879456905) (lf 107214061830190) (lf 11879456905) (lf 11879456905)) (node (lf 12416622761) (lf 6420223628153316507676) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 1062947927746248716) (lf 8255152219) (lf 8255152219)) (node (lf 16712114361) (lf 999876089398722572) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025421) (lf 900827139535339566) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114341567) (lf 9371954882630858309662) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161129118) (lf 891809491229130800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985919) (lf 9445525683944693301274) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15503515783) (lf 1144031966183538774) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 8121016393) (lf 1062958375723958342) (lf 8121016393) (lf 8121016393)) (node (lf 3195149) (lf 1153042459476590628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 8191345268403510935620) (lf 11208302727)) (node (lf 417827) (lf 1144019868133081152) (lf 417827) (lf 417827)) (node (lf 1745093) (lf 806229004821676040) (lf 1745093) (lf 1745093)) (node (lf 2056437) (lf 8117414143935113560072) (lf 2056437) (lf 2056437))) (node (node (lf 12147957893) (lf 878287699444989976) (lf 12147957893) (lf 12147957893)) (node (lf 1126004373065261234) (lf 9150368772665060474908) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 891797393312735258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8117414146134136815628) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730829) (lf 1135014320561684532) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 8486457129393218813992) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821471) (lf 891816092325429308) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 8707755000186771390490) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 101166882300070) (lf 1135033563021803622) (lf 101166882300070) (lf 101166882300070)) (node (lf 745551) (lf 9371954901322555981888) (lf 745551) (lf 745551)) (node (lf 909419) (lf 135805524607056) (lf 909419) (lf 909419)) (node (lf 3211553) (lf 8117450194722365145136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 8707854103567829532742) (lf 92919001391241)) (node (lf 466995) (lf 1035951069262037088) (lf 466995) (lf 466995)) (node (lf 14967038103) (lf 135798813491208) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 9445624753240890982408) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 9298059818845317169180) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218709) (lf 103366105989156) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 8781541968785162420236) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6510092319) (lf 1008913531800387648) (lf 6510092319) (lf 6510092319)) (node (lf 581699) (lf 1144046258022760488) (lf 581699) (lf 581699)) (node (lf 6778806341) (lf 1071960077420576828) (lf 6778806341) (lf 6778806341)) (node (lf 141304358772929) (lf 1062946276330831908) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 499725) (lf 900805697045331996) (lf 499725) (lf 499725)) (node (lf 15906480325) (lf 1080989268317077576) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639781) (lf 1062971569863491678) (lf 139104127639781) (lf 139104127639781)) (node (lf 3506485) (lf 8191345257408394657840) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 8781541995173441486908) (lf 1335431)) (node (lf 16040468655) (lf 131952670801960) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 1080987070233313366) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058063) (lf 7305604282303086018568) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11745353873) (lf 3506557) (lf 9445732885811436437596) (lf 11745353873)) (node (lf 9076653869361316282518) (lf 1080973871932833816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950537) (lf 1112496869495832588) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 693631313797922828) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 878307491728326696) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592303) (lf 1144046257217454108) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664186910) (lf 130853897093156) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872513899808129212) (lf 84667764342810) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9371846808334429126708) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 1112519962998456388) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 999907975236206628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 3342673) (lf 9445804925813288452156) (lf 1155205)) (node (lf 106114751733905) (lf 900822189719748666) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287651155091538) (lf 1144046262049292388) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 141303419347121) (lf 6936768480020026228744) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1812127763) (lf 107215269789760) (lf 1812127763) (lf 1812127763)) (node (lf 12953526425) (lf 7895963154052764991516) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 1071933685114978316) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 6936768482219049484300) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 1135014320159031342) (lf 6241361933) (lf 6241361933)) (node (lf 12819226783) (lf 9372080983420424912926) (lf 12819226783) (lf 12819226783)) (node (lf 53332690051153) (lf 990890336124108848) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106334) (lf 8117414153830718210074) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2751782921) (lf 131956429316192) (lf 2751782921) (lf 2751782921)) (node (lf 5436416071) (lf 1080990366889197626) (lf 5436416071) (lf 5436416071)) (node (lf 8120999977) (lf 1071965574978715718) (lf 8120999977) (lf 8120999977)) (node (lf 3326221) (lf 1071986461069115428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3277151) (lf 8707863109667572662340) (lf 1630343)) (node (lf 1466531) (lf 131954818285640) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 135798813130760) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 9445579717244617195528) (lf 2023651) (lf 2023651))) (node (node (lf 954848893111255172) (lf 1008913529116033048) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1548349) (lf 7379535384781250838556) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 135800021450778) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 9445579719443640451084) (lf 2072701) (lf 2072701))) (node (node (lf 6375858207) (lf 954870335869190202) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171377) (lf 8412724196293774934056) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 135802303152188) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421270592) (lf 1071941381092147226) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 101166882300040) (lf 139654084452478) (lf 101166882300040) (lf 101166882300040)) (node (lf 1695949) (lf 1144046259633373248) (lf 1695949) (lf 1695949)) (node (lf 15906726115) (lf 140746078945331) (lf 15906726115) (lf 15906726115)) (node (lf 3309861) (lf 9445615768031868780592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 6198790635083801870468) (lf 3424627) (lf 9445732873716808532038) (lf 6198790635083801870468)) (node (lf 417815) (lf 1144037460319125600) (lf 417815) (lf 417815)) (node (lf 15101255893) (lf 999873890375589896) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 1071931485487497224) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410057) (lf 1135014318951071772) (lf 3825410057) (lf 3825410057)) (node (lf 8389107741) (lf 9150539909450900865052) (lf 8389107741) (lf 8389107741)) (node (lf 121510330736797) (lf 108863664209956) (lf 121510330736797) (lf 121510330736797)) (node (lf 139105067180253) (lf 1062926485121794060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6510092313) (lf 131954483134528) (lf 6510092313) (lf 6510092313)) (node (lf 1630403) (lf 1080969475362652206) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1153057306910392380) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686305) (lf 891816085010481188) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3288637453) (lf 131951865495580) (lf 3288637453) (lf 3288637453)) (node (lf 15906480269) (lf 1080990367828721736) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 5682227753418909384712) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3424567) (lf 8707863098672456384560) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 9445804919216218685488) (lf 548869)) (node (lf 4093943821) (lf 1008893187614048286) (lf 4093943821) (lf 4093943821)) (node (lf 7449747535) (lf 1144046260170244168) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366860) (lf 7305541231908302716936) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7379454317793767399556) (lf 3408249) (lf 1062970465587003472) (lf 7379454317793767399556)) (node (lf 1515687) (lf 1117019161089736806) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 693631311851765772) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 9445723832432693313544) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 900827138461597726) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 8412724189696705167388) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344028) (lf 16576544804) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 8781641047976964751372) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1297089473536032792) (lf 963880284506996808) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11953940565910847266882) (lf 9150593962542034059310) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134706081079493) (lf 135802840023108) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956119745) (lf 1071960072789655588) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 1071960072789819452) (lf 873787397950718084)) (node (lf 3288719401) (lf 1116988374764159022) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 1117024664016584800) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 8781343808202534502408) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 95668115996806) (lf 3441023) (lf 95668115996806) (lf 95668115996806)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 1008923978503880856) (lf 990890333708189708) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023655) (lf 9445426597056309575692) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952629915) (lf 1026927928699289640) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 8264979101420431556638) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862815) (lf 846773494955343920) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726655) (lf 7231916395095520575514) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 127007083520135) (lf 1080969476167958586) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108016365720846502) (lf 135802974240838) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424519) (lf 122052099571748) (lf 3424519) (lf 3424519)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8781541999571487998020) (lf 2617319431)) (node (lf 1080969475564880040) (lf 1135009370343440442) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1745107) (lf 1144052859924365436) (lf 1745107) (lf 1745107)) (node (lf 140753663525040) (lf 8191147077034557440008) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403111059) (lf 123158389719136) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846135515) (lf 98416625745946) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 8191147079233580695564) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345243) (lf 954870335466537012) (lf 14832345243) (lf 14832345243)) (node (lf 8657575999) (lf 8265042157312772997160) (lf 8657575999) (lf 8657575999)) (node (lf 8657838175) (lf 1153018270220443696) (lf 8657838175) (lf 8657838175)) (node (lf 2105473) (lf 8117450182627737239578) (lf 2105473) (lf 2105473))) (node (node (lf 3825606697) (lf 1035953271707844708) (lf 3825606697) (lf 3825606697)) (node (lf 4899512329) (lf 8412616123096857378880) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843396739112) (lf 120958292295760) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3162395) (lf 8117414165925346115632) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9445804930211334963268) (lf 9740205143286557491204)) (node (lf 11363716799950966136882) (lf 1026937272937513044) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248672278) (lf 846775145363636232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 8707745983091911983112) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 1080969474154692636) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839366271999406669852) (lf 1062947928685772826) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 8707745985290935238668) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14966579351) (lf 131954483085370) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 9150611973642008690728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772459235) (lf 999902483382517820) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 9445723842328297963546) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 401445) (lf 1008889889079164952) (lf 401445) (lf 401445)) (node (lf 1794255) (lf 9298113886230101524552) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 1112518865097424988) (lf 1941613) (lf 1941613)) (node (lf 3309867) (lf 8781541988576371720240) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 8191237177614407335996) (lf 548883)) (node (lf 1433647) (lf 1144001176435408926) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9150593983432754987092) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 8707493781512778776584) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85771571798148) (lf 3539321) (lf 1071978764487606352) (lf 85771571798148)) (node (lf 1466535) (lf 138554572406908) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 98415686221836) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 9445795890026731372552) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 131954482855966) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 8486529180390187106332) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 122057803939876) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 9445732841830971326476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 124256760676515) (lf 131954818703432) (lf 124256760676515) (lf 124256760676515)) (node (lf 125908377215173) (lf 7896044232040197341236) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370116) (lf 1112511166905303108) (lf 134155788370116) (lf 134155788370116)) (node (lf 9482770506747171569856) (lf 990899676335603748) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8781641074365243818044) (lf 4630585349)) (node (lf 1369129474381430824) (lf 954862086713409588) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569875) (lf 9372063005305799114848) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 891787497707962376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113261375897734) (lf 107212853870620) (lf 113261375897734) (lf 113261375897734)) (node (lf 8120639529) (lf 1080950782456741916) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 999876091076919308) (lf 1794139) (lf 1794139)) (node (lf 8658034745) (lf 891789696731217932) (lf 8658034745) (lf 8658034745))) (node (node (lf 1946378253) (lf 1135014319756378152) (lf 1946378253) (lf 1946378253)) (node (lf 12953575611) (lf 1080973872335487006) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194702) (lf 1112496871911751728) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457101795695841518534718) (lf 8191147086930162090010) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515811) (lf 131955758227542) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 9371846811632964010042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016421) (lf 999907980940656710) (lf 8121016421) (lf 8121016421)) (node (lf 3260681) (lf 999920069864292388) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9666409167489918369799) (lf 3539287) (lf 1062957271447371844) (lf 9666409167489918369799)) (node (lf 1466419) (lf 131954281414720) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 806221308240166920) (lf 16443482325) (lf 16443482325)) (node (lf 679987) (lf 7231970428395444469768) (lf 679987) (lf 679987))) (node (node (lf 10537345157) (lf 136352529252472) (lf 10537345157) (lf 10537345157)) (node (lf 94905178124558541550665754) (lf 7379481341585722294300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 846761396367941658) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 7231970430594467725324) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861581) (lf 1035935128759353396) (lf 12684861581) (lf 12684861581)) (node (lf 4362543153) (lf 9150485872852442087464) (lf 4362543153) (lf 4362543153)) (node (lf 8657838161) (lf 882808893070671932) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808609) (lf 9445615755937240875034) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 97318121824393) (lf 1144039662764933220) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 1080980471687053376) (lf 13490512009) (lf 13490512009)) (node (lf 893035) (lf 129749620490291) (lf 893035) (lf 893035)) (node (lf 3326235) (lf 9445579739234849751088) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083657170948) (lf 3309933) (lf 1071965570347958342) (lf 9740205152083657170948)) (node (lf 16443187381) (lf 1117010364996714582) (lf 16443187381) (lf 16443187381)) (node (lf 14967038163) (lf 1112497968739041288) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 8117459179931387346952) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 878307490923020316) (lf 14429659287) (lf 14429659287)) (node (lf 4362575925) (lf 8412616103305648078876) (lf 4362575925) (lf 4362575925)) (node (lf 123709890977949) (lf 98418102239268) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 8117459182130410602508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362330141) (lf 900827140743299136) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620096901296) (lf 9371981909726180720680) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15772442787) (lf 1062952874139287612) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969537) (lf 96762392346660) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 499749) (lf 756690508969213980) (lf 499749) (lf 499749)) (node (lf 1925339) (lf 9298167929425630068808) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 1153042459476590643) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375413) (lf 1062946276331094064) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 891816085681651772) (lf 1335429)) (node (lf 11142328850567662002214) (lf 963862688898400296) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1827023) (lf 1135039061720793172) (lf 1827023) (lf 1827023)) (node (lf 13503584176538181550126) (lf 6493947543058389352456) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112160656171140) (lf 3391869) (lf 1153052355081388112) (lf 112160656171140)) (node (lf 2023615) (lf 6641611576436974796824) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 1112485874379390988) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 6936669403027247153164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426501156891) (lf 878297596123529256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1135011022429913244) (lf 9150620974244193681436) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 69825364418591) (lf 129750358917156) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 846761396367818778) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894308389) (lf 1144024269602144328) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927779) (lf 1112518863486812228) (lf 7449927779) (lf 7449927779)) (node (lf 3162371) (lf 1153029265336860708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9445732868219250393148) (lf 9463472261)) (node (lf 106114751783057) (lf 1116991673299042356) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327672045637) (lf 9298194966416557129828) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363565) (lf 1062924286098178056) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97316510998665) (lf 107214464483380) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 1062926485860220940) (lf 6241869851) (lf 6241869851)) (node (lf 17249018041) (lf 1062926485121433612) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069837) (lf 1008913530592428078) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 1117024659587399710) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918370892693662) (lf 1112497971423395888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 7231970438291049119770) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486285992611741450374) (lf 1026943873429831776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 9298167921729048674362) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121016361) (lf 1062958371697426502) (lf 8121016361) (lf 8121016361)) (node (lf 3244301) (lf 1062971565098647588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 8707854102468317904964) (lf 13355786375)) (node (lf 417811) (lf 1008916277358231624) (lf 417811) (lf 417811)) (node (lf 2007253) (lf 1112473779482869768) (lf 2007253) (lf 2007253)) (node (lf 2007267) (lf 8191201120230085984264) (lf 2007267) (lf 2007267))) (node (node (lf 14295670937) (lf 878294296514854936) (lf 14295670937) (lf 14295670937)) (node (lf 9224227824150620029082) (lf 7084360458003596869660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 891811142845382682) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8191201122429109239820) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873420) (lf 1144021519816441908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691421873) (lf 1080980470076440616) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821469) (lf 103359462211635) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 990876586591518746) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 96768366002312) (lf 1144040762276560998) (lf 96768366002312) (lf 96768366002312)) (node (lf 876623) (lf 1080989267780206656) (lf 876623) (lf 876623)) (node (lf 876643) (lf 130849266335795) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 8191237171017337569328) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 9445723866517553774662) (lf 110511187435657)) (node (lf 466967) (lf 131956428898400) (lf 466967) (lf 466967)) (node (lf 14430036119) (lf 990866690986631176) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 990866690986868744) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 1026927927893983260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 123709890928797) (lf 135802302988324) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 9445624755439914237964) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4362313753) (lf 1026927930309902400) (lf 4362313753) (lf 4362313753)) (node (lf 680003) (lf 6862999539014284247086) (lf 680003) (lf 680003)) (node (lf 55531981545509) (lf 1153024867290284083) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224751857) (lf 1071953475719790628) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 892989) (lf 954848892573876252) (lf 892989) (lf 892989)) (node (lf 13758931085) (lf 9150611991234194735176) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091621) (lf 1071978764487606323) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 9445624781828193304636) (lf 1597575)) (node (lf 16040452263) (lf 1116985076229275688) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 9150621006130030886998) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058031) (lf 693629114774667272) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13892837521) (lf 3539325) (lf 8781713149551467921500) (lf 13892837521)) (node (lf 1515577) (lf 9371846792941266337816) (lf 1515577) (lf 1515577)) (node (lf 15101141145) (lf 891811141905858572) (lf 15101141145) (lf 15101141145)) (node (lf 974951) (lf 8117261023746805940236) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 900827139132686376) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592287) (lf 9298275991627431346204) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664121374) (lf 135805658841124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9335178535360133824700) (lf 990876586591158298) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 1080987067951611956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1153029268759904324) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 1062958370958917668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 891820483728162884) (lf 13221601413)) (node (lf 132504104607913) (lf 1008908580776837178) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531287650685304900) (lf 1117024664419237990) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753663541484) (lf 7231916385199915925512) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10109185075051814371347) (lf 109964250185800) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16711688377) (lf 8264898035527627112476) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 1112519959240359948) (lf 6107586587) (lf 6107586587)) (node (lf 8389615723) (lf 7231916387398939181068) (lf 8389615723) (lf 8389615723))) (node (node (lf 6241624093) (lf 1144021519413788718) (lf 6241624093) (lf 6241624093)) (node (lf 17114325167) (lf 7379535391378320605224) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329693) (lf 999895880608145456) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106302) (lf 8707709964190497603610) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 26940786647049) (lf 1117015865977405536) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 9298194943326812946490) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778593321) (lf 1112519963132674118) (lf 6778593321) (lf 6778593321)) (node (lf 3522835) (lf 1153051255569743908) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355901063) (lf 3293535) (lf 8781650085962545086532) (lf 13355901063)) (node (lf 1466515) (lf 1117002668415320136) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 792708304630841352) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7305793433487435923464) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519273106) (lf 1026927927625547800) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35738222026805) (lf 8264979100320919928860) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057749) (lf 990876586591281178) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607261) (lf 7305793435686459179020) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10551960982613777399830) (lf 963877535123947578) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 1080987067146305576) (lf 141300197728441) (lf 141300197728441)) (node (lf 7181475939) (lf 990895278289027123) (lf 7181475939) (lf 7181475939)) (node (lf 14167680482238152835136) (lf 1153006175592775706) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 483375) (lf 1135043458626453624) (lf 483375) (lf 483375)) (node (lf 1679555) (lf 9372081002112122585152) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 999920075568562268) (lf 16846266603) (lf 16846266603)) (node (lf 3408169) (lf 891809488611885104) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7379382255801213173892) (lf 3506547) (lf 8781713137456840015942) (lf 7379382255801213173892)) (node (lf 516119) (lf 131956697333860) (lf 516119) (lf 516119)) (node (lf 14430150857) (lf 999897532694511624) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 1152996279988125704) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038683667218440) (lf 1144021518205829148) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187765) (lf 8265105201110486532124) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053717661) (lf 135802974158884) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 1071933684510752780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1297089471254331416) (lf 1116999922857476160) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1728707) (lf 1080973873409228846) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 891820483057057843) (lf 6778560549) (lf 6778560549)) (node (lf 141304224686273) (lf 103359462211620) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7315267621) (lf 1116978479159509020) (lf 7315267621) (lf 7315267621)) (node (lf 1062970472097415308) (lf 9150620998433449492552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135039063399416036) (lf 630578717038575624) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 8781650074967428808752) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 7305793462074738245692) (lf 155655)) (node (lf 7315365925) (lf 1026907586123563038) (lf 7315365925) (lf 7315365925)) (node (lf 6375989319) (lf 9372081006510169096264) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 630578719991365640) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3424633) (lf 1071977664975962192) (lf 1155085)) (node (lf 1515671) (lf 1135033559599251558) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 806229005090111500) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 8707863076682223829000) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253513) (lf 954870333990141982) (lf 1253513) (lf 1253513)) (node (lf 139100906021021) (lf 1080987066340999196) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 120952453488676) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224653533) (lf 9445723834631716569100) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 1008916280780783688) (lf 303139) (lf 303139)) (node (lf 11953868501719538221060) (lf 1135039059170656302) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099008066820260036) (lf 990899676335603763) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141303419248833) (lf 1153024867290284068) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1153024867290447932) (lf 1089541)) (node (lf 4362477615) (lf 837768496401563700) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1135039062526099552) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 792708304429416456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113260302041222) (lf 3506559) (lf 113260302041222) (lf 113260302041222)) (node (lf 4362543145) (lf 6641539521041959993372) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227672) (lf 1112510063635562508) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023639) (lf 792710503452672012) (lf 2023639) (lf 2023639))) (node (node (lf 981886983818403986) (lf 1035935127954047016) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228243487) (lf 9371783745845017919518) (lf 4228243487) (lf 4228243487)) (node (lf 122610245099679) (lf 1112492473865175088) (lf 122610245099679) (lf 122610245099679)) (node (lf 69827243663455) (lf 7305703371390492999706) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 127008023044231) (lf 9298023806540972556346) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108012517094375590) (lf 990900775847247923) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178761) (lf 129749620490276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 9445624786226239815748) (lf 4764803079)) (node (lf 1080961229026295952) (lf 1008911879311720512) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 121510330785989) (lf 135799081689100) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 8707655911099364409352) (lf 1007733) (lf 1007733))) (node (node (lf 14161240211) (lf 125357412974692) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 9297915703657241051164) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 135800021090330) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8707655913298387664908) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186381) (lf 963877534721294388) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575921) (lf 8412616109902717845544) (lf 4362575921) (lf 4362575921)) (node (lf 70925010313297) (lf 1153019922709741616) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 8191237158922709663770) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3288670217) (lf 131956697751652) (lf 3288670217) (lf 3288670217)) (node (lf 5436416009) (lf 1080973874617188416) (lf 5436416009) (lf 5436416009)) (node (lf 1621361843262521384) (lf 135804450734160) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3195163) (lf 8191201142220318539824) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152082650513412) (lf 3228009) (lf 990900775847329862) (lf 9740205152082650513412)) (node (lf 11363716797751741530148) (lf 1035944472192270420) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419007622332438) (lf 882803942382665736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 8781532959386884407304) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 9371810766343270563868) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492374438441861148) (lf 1071941381091909658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 8781532961585907662860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966841503) (lf 1116999922454822970) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151800) (lf 1080990365681238056) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 1112511166368432188) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002305) (lf 846773490995822628) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 499761) (lf 1026904287588679704) (lf 499761) (lf 499761)) (node (lf 1925327) (lf 9371900862525073948744) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 1071977664975962163) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359023) (lf 9445624775231123537968) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 8707746011679214305340) (lf 9518817198302440767492)) (node (lf 3288719399) (lf 783718703803252776) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9298185950421209350228) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538450182222) (lf 8781280757807751200776) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 918820095555379332) (lf 3187075) (lf 1153043558988234832) (lf 918820095555379332)) (node (lf 1466519) (lf 139654084034686) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 76973800194060) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 9445804897225986129928) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1116999920575774750) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 9150611967044938924060) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 135804584968228) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 8781713105571002810380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528088969251) (lf 1117002671837872200) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167502018) (lf 8264979113515059462196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260036) (lf 1062957271447273523) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506746634698944) (lf 999906875724562468) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 9445723861019995635772) (lf 2483134469)) (node (lf 106114751783081) (lf 1008905282241953844) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 9372081019704308629600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762365821102) (lf 74772159692808) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731940489) (lf 107212988088350) (lf 9731940489) (lf 9731940489)) (node (lf 8120639513) (lf 9150296715071022415900) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 1112511163147206668) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515448) (lf 76971182948364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4093878299) (lf 1144021519011135528) (lf 4093878299) (lf 4093878299)) (node (lf 12953575599) (lf 9371846796239801221150) (lf 12953575599) (lf 12953575599)) (node (lf 8265145767599913156766) (lf 891809487940640816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 8707655920994969059354) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 1080980471284400186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040457) (lf 1112511167039520838) (lf 6913040457) (lf 6913040457)) (node (lf 3326217) (lf 1062970465587003428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3178845) (lf 1071964470836330564) (lf 1122439)) (node (lf 434227) (lf 1116998270368809024) (lf 434227) (lf 434227)) (node (lf 1810645) (lf 1112466082901360648) (lf 1810645) (lf 1810645)) (node (lf 111830139851395718072385586) (lf 7305757404690416893960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147990681) (lf 138551552508028) (lf 12147990681) (lf 12147990681)) (node (lf 138001394393243) (lf 8264925057125391384604) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 846775146571595802) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 7305757406889440149516) (lf 17114816747) (lf 17114816747))) (node (node (lf 14832345229) (lf 131954483036212) (lf 14832345229) (lf 14832345229)) (node (lf 8657575993) (lf 9371846801737359360040) (lf 8657575993) (lf 8657575993)) (node (lf 15101321437) (lf 1112496872717058108) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 891797393983979546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 101716705222793) (lf 131956831969382) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490495625) (lf 1080987068756918336) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 129754385449040) (lf 7449960547) (lf 7449960547)) (node (lf 3440927) (lf 7305793455477668479024) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 1153030364848586822) (lf 92919001325703)) (node (lf 16443220149) (lf 1144031962760986710) (lf 16443220149) (lf 16443220149)) (node (lf 14430134471) (lf 74772159815688) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 8707754990291166740488) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 900827138327379996) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 1080973872201269276) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 135801497583652) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672121417788) (lf 8191246158425383026700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362330137) (lf 954870336271843392) (lf 4362330137) (lf 4362330137)) (node (lf 1597507) (lf 1117024660258488360) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 1112518862949941308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358904033) (lf 990888681219162148) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 303117) (lf 810733704497758236) (lf 303117) (lf 303117)) (node (lf 1053962173398220994) (lf 9371954905720602493000) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507057873125) (lf 1153042462899437660) (lf 132507057873125) (lf 132507057873125)) (node (lf 3391797) (lf 1071953475720052784) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8191246184813662093372) (lf 1597573)) (node (lf 11879702695) (lf 1008898685172187176) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 1144046260975550548) (lf 1958095) (lf 1958095)) (node (lf 140203907735787) (lf 6936669400828223897608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671497351) (lf 3416479) (lf 8707863122861712195676) (lf 10671497351)) (node (lf 1368215) (lf 6862999526919656341528) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 1112492471449255948) (lf 14295834777) (lf 14295834777)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426366930962) (lf 878300894658461736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1135012671898681500) (lf 1117024659453181980) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 105785658228184424664186958) (lf 135805524607012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 882790193923653658) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6778429477) (lf 963886881576763476) (lf 6778429477) (lf 6778429477)) (node (lf 8412670172895966150788) (lf 9298023803242437673012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024071) (lf 1071964470836232243) (lf 6913024071) (lf 6913024071)) (node (lf 3195139) (lf 108857020432420) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3260753) (lf 8781713131959281877052) (lf 1122437)) (node (lf 132504104607919) (lf 1144013271063314484) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 9371981942711529554020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107185) (lf 1071931485487136776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96766755176584) (lf 102264245608506) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 6376087635) (lf 1112518859728715788) (lf 6376087635) (lf 6376087635)) (node (lf 1153058410315284664) (lf 1071933684510392332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569883) (lf 131954482987054) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325087) (lf 1135039058096914462) (lf 12819325087) (lf 12819325087)) (node (lf 9371950412022486253726) (lf 96762392371248) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 7305757414586021543962) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1384489) (lf 1035951072684589152) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 8486529196882861523002) (lf 4899528773) (lf 4899528773)) (node (lf 6912811049) (lf 1112518863621029958) (lf 6912811049) (lf 6912811049)) (node (lf 3260685) (lf 1071978764487606308) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3162463) (lf 8781641078763290329156) (lf 1237127)) (node (lf 1482931) (lf 1026930675867746376) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 74770213535752) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 8707709954294892953608) (lf 2007251) (lf 2007251))) (node (node (lf 14295670941) (lf 900827138058944536) (lf 14295670941) (lf 14295670941)) (node (lf 1126003273486450842) (lf 8264952078723155656732) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605909) (lf 1112497969947000858) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 8707709956493916209164) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 9298113868637915480104) (lf 141300197744829) (lf 141300197744829)) (node (lf 140752589668572) (lf 103366106153020) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889394241) (lf 999883785980477466) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 101166412513416) (lf 136355549569144) (lf 101166412513416) (lf 101166412513416)) (node (lf 876635) (lf 1117024661869101120) (lf 876635) (lf 876635)) (node (lf 1007723) (lf 130853897093200) (lf 1007723) (lf 1007723)) (node (lf 3326241) (lf 8707746005082144538672) (lf 3326241) (lf 3326241)))) (node (node (node (lf 110512261177481) (lf 3359091) (lf 8707863110767084290118) (lf 110512261177481)) (node (lf 516147) (lf 1117015862554853472) (lf 516147) (lf 516147)) (node (lf 122609976631495) (lf 990890333439754248) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 999873890375827464) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 131954482839580) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8412670146501176623132) (lf 8389107765) (lf 8389107765)) (node (lf 139103322218653) (lf 107764152565796) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 990868890010124300) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6509797401) (lf 1035935129564659776) (lf 6509797401) (lf 6509797401)) (node (lf 811075) (lf 7084360467899201519662) (lf 811075) (lf 811075)) (node (lf 7315693637) (lf 1153024870713393212) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 1153018270220419108) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 892941) (lf 1008892088102420508) (lf 892941) (lf 892941)) (node (lf 15906611405) (lf 9298185943824139583560) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 1071978769118249054) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 990895278289190972) (lf 1335443)) (node (lf 16040583343) (lf 810743600102408238) (lf 16040583343) (lf 16040583343)) (node (lf 184723389923400) (lf 1144046261109768278) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203907735759) (lf 8117261021547782684680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892968593) (lf 3359103) (lf 9445795936206219739228) (lf 13892968593)) (node (lf 4362543157) (lf 8486457120597125791768) (lf 4362543157) (lf 4362543157)) (node (lf 16711950489) (lf 1112497969007476748) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 8191048000041778364428) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 954870334661230632) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523358271) (lf 1080956280149180446) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424395685918) (lf 140754065293348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872510601273245884) (lf 999883785980117018) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6912548903) (lf 131955624009812) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 9298167918430513791028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1153057307447263300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 1071965570347876388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3391829) (lf 8117459212916736180292) (lf 1613957)) (node (lf 132503030800529) (lf 1026922979286351930) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531287651155091524) (lf 1135039062928752742) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 132507124990128) (lf 7305703361494888349704) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237139) (lf 116561319952468) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 8412471988117571960860) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 1153019920293822476) (lf 8255135771) (lf 8255135771)) (node (lf 8389615707) (lf 7305703363693911605260) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 878304193998700596) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325151) (lf 1080966176425066536) (lf 17114325151) (lf 17114325151)) (node (lf 6510338141) (lf 999897535378866224) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099733975230) (lf 8781496940485470027802) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288670245) (lf 1135030264486920288) (lf 3288670245) (lf 3288670245)) (node (lf 4899528713) (lf 1117024661466447930) (lf 4899528713) (lf 4899528713)) (node (lf 8120770601) (lf 1153030368271532102) (lf 8120770601) (lf 8120770601)) (node (lf 3375385) (lf 7231970450385677025328) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 9445732872617296904260) (lf 13356032135)) (node (lf 1482805) (lf 1135017066924834888) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 806241099449761800) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056419) (lf 882780299124572168) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250788484) (lf 1035935126880305176) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4362575931) (lf 8412553052910864777244) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 990890334647713818) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558109) (lf 882782498147827724) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10671579287) (lf 1008913531397734458) (lf 10671579287) (lf 10671579287)) (node (lf 141300197728433) (lf 9298167911833444024360) (lf 141300197728433) (lf 141300197728433)) (node (lf 7181492323) (lf 990895284127760444) (lf 7181492323) (lf 7181492323)) (node (lf 14167680481138641207360) (lf 8191345245313766752282) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 876591) (lf 1144050657881211000) (lf 876591) (lf 876591)) (node (lf 1794253) (lf 8265096218100487585864) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 999920071542030428) (lf 16040943843) (lf 16040943843)) (node (lf 3506473) (lf 8117459201921619902512) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7379454313395251101828) (lf 3539315) (lf 9445795924111591833670) (lf 7379454313395251101828)) (node (lf 93696104730989123072213014) (lf 1117018061578109028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 1062947927477813256) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 8191345235418162102280) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893321) (lf 878297595452440606) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187741) (lf 1080981568782778396) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053652125) (lf 5369126948) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067049149) (lf 1152998479011381260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625756967207314882584) (lf 1135014321366990912) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1859779) (lf 9371846805035894243374) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 891820490371940420) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224555201) (lf 990895278289027108) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 4094042125) (lf 1134992877669023772) (lf 4094042125) (lf 4094042125)) (node (lf 1695823) (lf 9371981927318366765128) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 6493884492663606050824) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3522871) (lf 9445732861622180626480) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e23e5c8730f9513e622781510a09106676e820b20850eb620c83ad080a14e41ef83db09f20fc41fc8ee70e6a11c429644f9875a11c41d6853907be0f741ed852d0e6a13e41e4805b075513e6202918088330eb420c840507a614e427c47058072020237cc6f90e0a19a23f3c0550796439227cc3df07ba0f6c238852f0a5a055c39a805b02c643bc1e683c91cce3d2c014812d01121ec43d9888f11221f143d48113000e019c0e18f92875b0eb427c470388a6036a27fc3dd09f7097412d8024875b10042018419080a15241f883f50a720f741ed90991bc2377483883c900b60eac1d6846f08ea167c2d084fb09fe42cc38186390c3202dc08387e708a612aa3f3c3e107be1dd435a86b1053619a419b86d88e070fc46ee8de12132377c1fa874507c20f6c3178b7d0e5e1cdc334829b0cd61ac4228829d180212ac357810b05760afc44180b71cfe2f1c5a588a104460c6c0dd87e7042913fe10d809b043e187405b829b165a042c0b88a9a89f702a430e8a5a89f3460c2008403080a4174820918707f213e41ed805b015a086c82d84fb1dc513e6201918707f23b8c202905d2306416c27c863909f7080c7ea44f987b6100c200904100b646140549187080a41741f0862d0c5e167c2d0872f0e6e016c6c58d8d0a7213e41ee83db075611bc23a866905361c0c358844d0f260aec25544f987f23b8c6c58d8d0a720f7c1ee83cd074602dc27d84ff02d2462c38184f90cd2031c21744ff8a7203ac0af8f47025a2a440bd8ae50eda113c25344fb87be0f7427d84ff231603ac07784a7085e1ac4334518b85360d6435a8792a30b100c8c383f91dc610148c8905ca307100c1f983f7230a464c8c683f3083214e41f083df07b6460c8c586350e6a296c299809b0c5d464e1fb83f30a92153482c518d87ee0fcc201918d2309464610d918f83d23f523f5c85f0fd546361fb83f308020f841ed9183231618d439a86290746152481f518b880210142389044a3131cd43c45187880646162a49052a3070fdc1f984050a720f7c1ed852d0e6a46062a49056a2c300c48b0517f87f602528bec03f07e211641c8517b8a92108a436c85f10d914d61fa80948a6314d41f285308c3f0f9c1f6852e8c2f187c30b83eea2271a8c19c91128e7f1a8c39f517980720f3c1ca41d985820762168c25905a120be41783d8a2ef204c41951758f76201c41d42d1866e0b423d5c8810f5521ae448886a901320248a0517386661dc41b55171890e14da8b7c28506d545b609d8f2a859b094408782cca2d70944166489f9142227a8b4c29306d5204e4488812a2cf1ec40445165a17a1ec28b0d1610111458e2278502a2c30e1c8afc7bb100e206a8aec857111e20c2406c80d101e22728adc10700f91fc644487f09003228440047f58d8e1fd489f51598352169a138c6890572095c1858270a2af03a42128466a2ab1a8c290873f052611e2886c6a12219454e0e9829106d54546238852ea29f1104334514d8d1217d438a514b8cc21c628a4c6a1058244328a3c33d0c5944b6344912ca28b0ae4199823d06c91ade35082c10d6d450e35086b68feb18dc38a4265849e2134132879f8f3e1fd28a0c24f04c944fe35186c70e7544f6442913b912e20fa445c88b01f944e629b8556a22b1a9488a5137884a10ea89ac2590da60b62899c80b110f222444351318d121c62445c79d111544be3638716a25b17d438b512b8fde2212894c44f01c1449e3d988910fa5449632f8714a2471a3438c51218f3e203288fc07b07a144763508683222a0a1435b511b8d421a1c15b86b6a233225c3e04877892a037a3d1c7a310ee193a88bc8450f7d44562b185a6901320243f7c8970fdd444e369873e8fef1e8c3fb827ea223124406f510f893e037a85fc27f217e1efa886c6810d6d442e36386688f8703d414d479d8f3a1f0a884c2590d461b4c334510784ae09c2882c1070101440e0f781f11d8d44067b981f71d4d21164508844a1ff1b1c39e50fd83ee38d238fc4c702451c6e38f86530e3543ee12c86cd05ad164612c82d08b171a940d6856b0b490db62c586550b210da61b6828306d143e6141829103ad43de5eb8c410e96310a87ac0c1024543ce3478586a1e30afc0ec43618076023a1acc36106b20a6a877c471075543b686d857710d320642e1879b8f3621a240ac881102943ae15c81d921d30a441b244698d3e11a2873c3f90076053c04750b1807a42c23fdc21504fe1fa444487faa1cb0dec1d650e3807a0fd404841db835216a20eac1d5050a076a870c1b10ac6169286fc0a7015201fc03e80f306760afc85b50dd877e432286dc3710aee00b41c450d990e6214a86bc3710afe00cc1c450d5835a06ac31650d38056070c03347e58f361f92868c5d907dd433e40c87db90be1f6a866c4c90cd11f8644887e0a19713341f750c9808e019a863c2bb06d54316232864f108e430e44b8878903b223c40e50c184fe1fb485fc8a10fed033619f86c7019942f644787c4a177137433b86ec8ecb109423240cd8d4614943b2873e819303240668024a173104c31850b78d4a06a414d50b586721b4c16a50b3882e02b2858c3f5072542be0d885aaa15b30f42d88b6ea15716bc60050a98352169260ec69d0d3e30725bcc31906362de2853c05d0761429614f82dd06a52a6614f82a91531) (ReplayFast.packedGroup 6 0xf141c4523180620ee48f38193071148be1c48599102220741d0522d8072114c90d522b8d161c62914c81d0f4d489e01d80e0a44b1cd4296522381de03c4012522183e23df290fc5790b85432e20990caa43b1a3c2c4521b879e0e4290cc0550049485e23883a8a42b17343fc521388620e42908c3f5007a023a907c21905a54836208805b041a02b2905c4b5022947c601f8396a3d71a0c8e9c5630b1146de43a8610a33b42f425a919d0225469685e84b5022e467600687a4a2af16641d048238c2221d4411511980520222877c3f1007e46da876c21b0155437e20783aa901b203437650ab8822016c05650a58182036a548c53311531b4c19c82d2914307340e7829a912f104402d80a690d30dc44344895809e437a448c3c51521223e20091f0911310048f54085880202123fac7630fe922061e290ec8e6f105c39b487f8d3e455a43ec1e5220521ee20690ee870f0dc41c3438b86e20e2a1c2c37107090e261b8838888d71a7c23544638d3e118a232c69f08c91d9634f87648d5f1a6435744678d3e119a395c69b0e551cb634d872c8e531a6c394439d86e60e721d0c373074121e62d690aa84d3093c1344261849e0982131c24f04c5099e1278266873f0dcc1cf486786324292431c2592339218640791a4904b10548e9480f8802446205ec80f017920164078804900f2224412479791121e5a3e6c8070f991fe644887f8801f224400747d991221f62425c86110952106430884090bf225c43c4857912e2252026c8a10099158642f8560905b217c454479991021e62415c88110cd208644088208f4b223c3d24795911e1e52414c88f10ad193e43f864e904f21f4327482590f6193a2b0c8630ac10f6641583d88ffb20a41ec47f9904e0f623dec82d07b11e9641283d884ff1ff413f47a18ff209fa05ec7bd017901363d0804c8f2f1e94026400f8f2e003a3ccc799001d1e563ca800ea3cb00e41c9517986f245e28acc6a522b143fe35190fea28b1dc48a250e18d4a43820edc6a503b5436e1e290da87630dec1d843a986f60ea2853c37b214d1cee351873a95330aac54c42d984b20b6216bc25905ad1d0e35187428e7b1a8c39e442f86fa10ba1c8c37907211d0635187408b4f1a942d350af8d4a42ba2d5c6a50b55168e35285a2a1531a9485445a58d4a16922d4c6a50b510ebe1bd83ae87570dec1d5456f86fe15ba1c7c379071d0e5e1bc8396872b0de41ca439386f20e4a0c6c25b031911e635384789537105c8f2465d8cba2a6a8bec37922f948263ba9148983b1a6460e50b186f242c2903c4310a0521ce309851d10e2216e439885aa40b204c3d45203881e0fba8eec4c523b948061bd83c922f9464e1f89192a2a310348a851ff87b60f9428151fd842e0a6a43ac85f10e946de1bc91b6a3f71c8c30951f9843618b28fbc03907e20de422583cf0721014e0288053053547d62cc85c0a3e70ed401891ef083d47c601491f08f5f201c3d751f1810a47be41991ed8f6602228f5c3bb083d02161de841e8107020c0088084a3d31ba427351e7808e1062861c27f0c9e430c3fc51e580b2087405451e3857603628f0c15f0535477e0a080d8a3bb130c3344b7d96fa19a28d2d1a5080e102484651b9827246e23ffc27f101e1ffa8edc2c714791f1e44887c6a3a713340b191d29d2b476474a81311da54766096813b1e751ece44887b2a3af0df41f750b584b242d28eac97313021d344be485390a621cc40b51d38246474600c80a6a39f473c78081371d3d473e099813f1ebd4736368873e8f8b00a43e251cb809e00dc03d47378e6e087c31742d584b20cdc16a51c9827204bc09e8e9ca38f152c27351c584b20b528e1c3b300f9470612f80dea37f0a1411051bd884e19a28c2d1850802079c0f59022a2c7153c8b1487990f2193a8ddc03b0282030407051b9825e3a6a8dbc459072d46d62728de190a220ca22bc1631bc101b6218850880d701b4000806a888f115c22391a8a367112c28051b18f6e1f540c24849911221228d7c1a504410b4e12c82d2a35b013c05780a8a357013c01a80af00fd1f5e40387d6a35317842ef8668a3230f1c8c851a7868e06028d2d11920da102c8345119880a100c83c483fa23220fa8d1c02107dd468607b80daa33f1cd4317519d8d9a0b4a8cdc3ef23330dfc334519785760d8a8cac53d09cd1eee40387baa327112c28147d590e61f52428c89110a146460e38066a31b1304299518b815a461e02780b6a30b079c0f59018a307013c05780a6a30304f4273509b878e108a832c0c10e3d378606084cd0245377e2189160965b1a9c351852c95370a3433385a4952300b42be81c310d321a41c447c581121ec43d9888f11221f143d48113000e019a1d6ca91165a0eb402d83dd07b62a6a1d6cb2d07e215241d684031b17153484d4b2d8a9a2cb25bec44d0d66129a596c54915220eb4201840507a614e41ef83dd07b641646ce8d9f20ca417c1fc805b1dd211c4877852f0a5a0ec41e6815702ca059c0b187390b3e1684734829b1e9a00a409680890f62113c084888f094e1f1435981130cd202e42174a9b879243ba548c549075a1004548854d208d2a461d6840107e2153483a44198052019a1d6d183075a10642a483f107ea100483981f71dd910661d69183080214e41ef8549207e0fe420c90070e16)) (q (ReplayFast.packedGroup 6 0x7bc71450cfa19e011c014888f111204ac09688350f5649ec03280f72327036c0608f14a19f07bc7bd50a78e0e1402811c821106940862ec86370436105c54d925d0bfd407e200841f106a1eac93d8ea8a01310542974fc383e23aa27bec4b50ff13ce62d890dc9da300d4057808e9ca3433c1c4451b9da2146c1fd92212045356e40983869ab31764317451b9da2146c0958d57807602526aac3e5013a43d229ac03d0a691f3624e91928a3748848118ed10076146c8bf47c9a36e1ef23d6c03b0162023228dced10076355c3e6851b25d2394228dced1029e407c0a08f391efa40243e683991ab6408401d8d551ab2429c811930101623f0c1e2802d25c610d421984b502b214fc0e387ad00d6019c07c80fb000e011495287c9217a1f1c40a87d1109e21641c4818109ce15cc1a187ff109a193c23386bb0a351eb625a87a90f5a1f1c40988510faa04541c484e703020b2c2b983512559429e76892f71da205047be90090f9a104402d8d5b112e02a419d816901e64c148534f7d9da200ec1fa92c90f9b3b4401d87cd20460fec7be8e51204b02bc04850158d9a47127bec7cd20463df48129014a60f0fec8e1c03b012120be07b80de8f9b3b449858e51015e013c0a7901f1efa356c8109015080e0dcc0a08f3902b214fc25a803b0b9a20bc3e681130006041c8e19306a6173b440a7901f1efa356c810901502823ce429f802d07724c1e2038373096a17343d28811109e0e242f584e69efb402476890e301623f0c0f28f7ca537114c06f4d5ba5363b44057803b1ab6408c980c3fb01214bd608391ca9ab7356c6ab929b1da24bac20a918302ca4b0c97a52db87ea48b294dced102824c041bd805b029e407c79c84b51ca24a6c804841508e20ec4982902300760fec96d887b076600b404880b11f864c1c40c881110361fac85e87af00ce01ac003811302ae05bc056820d04594c1e728802d24663df2982d0db102242f476892f700b60dec768814f203e050479c84b50076225c0548157022602e401281eb0b16086c7e1432186421fea980d29b2012394480a92212046409676883fb029e407c1b881411e7212d498293070f52214498490250bb217fc301863526014c262049260a60f3b441fd803b0772011c01692db00cd4c1676883fb0772011c016803b0ae20e2440d92db26071ebc03353018db6471c81352ffa3fa4bf60b280a6a5f3158c334529b9da20fd41bc84150076355c6ad8453072e4be4811858525f60fbc94d9272a5f7132c26492d0a5f33b4497b90e31da14bde05892f583d63f0a3fec8210ff94bce40990daa5df11d41d551a1805a0e1c8d08064896312cc258802d07720e7c03280e725dd4bc62f484e6a34310c48d052ad8f464ab2977c38707120e7c1d084350ab643128c4c6392311458e260814f22c5484e27283b324254b2622992c8a5db460c19d91aca5d710540b39182a5d302bc973c3cd11294b8e9718386912b104402a90e5112a0eaa972c05506f60f3443d52e390a648da970c29704414b7e23885a507614b7626083ef0c471304238854f0762188c29652db9da2071c7e192d98162024219cc6d306721cf296bc41502c6460a96ac0b501214b4e26884cf25a3160c2c28668a1db02c487652cfa1b20f623d3c7a7103a455a966c0af11294b2e22592c987920e42963c1ad0ad60632961c04f016647f445092c2a58b153c28052c3820a472a768ced103de3df2946c10b25194b0626083f70a9e140c283844d0882466e37d927323354afe3448588a57b102c3d251fd814e47f405452bb923a16ec4c752b9843a087c14d4449889249ca95bc54f0a054ad60b28167053547f619d91fca46f14fc91b52b3828a030409352b187de049c36a82d2a55f1ecc88c52ad91261baa955c0890f6a1eac93d52a9838601aa953c28302d14a960ac84bb02254a8e20b80a6a543015c02c829aa3c305848f044bf818249f487a44bd897a12fc94fc43b253b21044134847a4e60fba232c42508ca10ec89d8846a537030c941529987e648b294bc8a90a6d4a5601f929387e64a46229839080a70414029528f8212040414d520386f6480a882c037220942960a290a4a50b0304942528d81fe0a6a945c05f05354a260609287806e4a16227810701b54a0e236842ea5030fdc386845b0a1149fe2ec90caa4fb1424093833710c5038e0718668a4f7070c86e515fa2be0222164c2c90596430a901c5d9240549e606c869301b549de1599106a4eb10242cc839ca2bf457c1c452738bba49c62ed8668a4bf0fdc92f526f81b2036c3499106a4db477433485dd07dd49ae2ee9262a4d3176420b9262a4cf16e456252658ff22162931c37907e60fba930c5d30ff1497e2ff86030e0e190a917c409245d497688a862c88330f1420c4703807e1c0a92dc46f01c7030c21740dd81c6004c06e44198052070c919920508310e361f985830b0a0e348ee85090be60fba92cc4cf0cd1475e38686fb23ba475c334525781121ed43d58064a4ab055c929c417230549461db924ca49f1c1c2fd524d8afa0e22925c7930f221b1c3a1524986721b4c3a152478ac616928abc40922ad49161ed83e70bfd490e2298396a483176431b85fea47f1f2c1ec523d8bba176c91dc44308a219a291cc4b5022d48de25784e4a46b1eec044522f8afa0edc91752338afa) (q (ReplayFast.packedGroup 6 0xd3c732861b1dca1fec9a290428ff70ef404291c123cd186e01d8091011a0f6c1fc80a901564154020805b02ae410c1de8085106620d43e387ab00ce000c0a081131e910d3e119823f069e01549a1434f86da3e44826823d046608fc1118d931b1e410c1dd840114ce181c31c90630a9a108c41c88310f3620741a785930c360e8402080a8869f0d3c52c8a57032e16b4515911b14b90d3e0db807913ce17142e3859d069e446c24d8197145d0d3e53b8a25149e27ac241831b069e29b407387fa93cf1ab44f485ad14e229244f387550e9e05bc5408a83019a281a4f4c39d0742288c52589e901ce012c18d87fa94cf413482183bb20c218f40ed85991446292c52c831b00f227a40bd82a914e6126c3bd876f091e2a145438a8914ce0bcc5a65443808e0efc3d390dca88307a4772543f858e04dc08b543d8286115aa1dc0bf01fe037aa07c5d3281d21ce05380a902ae08344395439882220e441888751052147428b815708ba02b41d8820d0b261852a1bc7210c2950d629d9433880610821d6c41f075a108a3d4c4010f514c861ef9320a86300e41ca542f84a20c8c3ff542d882e016c2cf90e4a85700b4a14c833106220d4409881d0f563ce41c45427880a10828d1c4d1059e468a9c5c3c127164eba089c4b50262044a90dc03507ea486a8f4c13d0a7e12bc8f45425805a0f0c1c352eda35a4bb49b9542380620e1aa10c3f707da17c4284541f808e0e82903c12b240d5076860931ca46b04ec42ac4e7246a2152a0dc0c7085d21ee1bd83c910f550668b28088a82f0dec43d53298e1217f2324c4c1087f0fdc9944439887e192421c541581d21d92a09c4dd0cee10fa945c2a50d5d017602e928aa8230fd41c8540f8e46183aa06c54d0845502e73283c720995026260840d0a59501e01e8396a61f4c3c03254058afa457aa01c01f002a037aa00c075016d4ffe1208368a7fb0cc49f153fb8faa4fe641b841ca7ef058416953f59066108a9f9c33102d20a1c1b353ef90664fba9f8c21921fd4fbe1e0841ca7db09049c3455b8ab6430a9f5c12d26b94fa68e0806aa7cf016c20883aaa7cb03a423253e385760d9a9f0c9fd13f216ec4f651a3a346049a9efc035011d4f761e4838ea7b70f0c20e53d9a256099a9ebc3f1072d4f563da881527a700cc91953d180720e5a9e7c40123e54f361e0841ea79707fc80153c993e627d41c189f8a78f054406e53c58ce21aba9e1c52527830cfc3a053bf87f2054c04a512984ae097489453bda7463b1a9ddc1f303da3ad29dcc51108c94ede8bb841ca76b0f0c0168064a7330f041e38c66a44f095c12e9226a72f4e5c9cc8e5ea7671c2c28253b18f9620da9d7c577275b0f041c453ab8c6a4cfa9d4c3c122bf00c48af53a78b3e0ec2448c37111214e9610582091ecd4e8e9d18fc9040a3dca9d1c1ff03f63e0a9d0c1f91d694e7e0778024a73b1e7c327539b8a1e1d925a3c579168d4e661e283bf20794e5e1e083bb078e39729c5d177083d4e1e9c59386a72b071c0df8e34a72716d45894bbb8b6a2eea9c8c401083d4e3e35286a30c514e3602e90e4a7174e2c5b785bd18714e2e2df85b916c54e261c8858ea70f2d2c5f985bb18014e1623c83a309554e0e1bd805b10f54e062e584050f49147e0ab845d0a3d4dfe09a84b502254df625784030ff1142e8ba935c8a0b14141ef850aa6f70cec110537988e248929bbc0f101d601f29bac03126214dce03e807f034a4a3296ac03525a94dc6391851ca6df00e41e5889490a70e1c42984e4a6db05840af92c2a6d70fec1b05369a2ea10829b3c3b524b94d96082826b01b14d8e023839ea6c345dc1c3535f826a4d760188088a6b7105c05452d587f64b52302c417235917f62fe83e10c094d6630e9357836216929aac1a503a54d4e26681248d97009427d81ab05351b2636486cb07dd4d462c68589269f00fc1e492928e530ca4394534d876a10729a5c6c522d54d2633b84e30dd94d1e1848366a68b016c9a1c41101514d0635d8728a63b19dc15482ef22812ff63b1833d0c4243fa5f8c6190e81185e30b873c969b19c43a7931d0d5d0b5608d82d496932fc45a68b490b5a2d1a5f8cbfd0b7616d45f84bfd97fa16c45fa533f8bb2180299ec6c70e7d46562579194a677130420983eea673455c0008088a66f18dc20b862ca66b101420f522186e64882999c53b083542e639a90b8a663011c8ab932fa0460212996c13b23de4972995c33f0e854ca62aa90a6a64f172436d8600a64b10bc939532387ce187e30f852d067e1cf2258c047095e12c23d4c047005a0dc43d4881f106601941cf841d01f2150c0bb808922c21ed423288150cf60e22990c3ed0bfd4c7e1f68502a63b44cc1a9531b8076053c04a5319888211349395317828243d298ad31322ea4972989c029262304ec044530fa3821072912c413244949c630285ff0d9249c2985c7990f69407e1d983d1203e4c2c97b8e3aa617146c98592f71f814c368ce8830a61700f4200930b005649ec3d5883524ba0254871814f01623f12985d2f71ecd4c1625a92e8a5ef02c487152e98f4a20c292ec549083948868ab85cb0ff94716015927b111247063d7883aa19f1cd42984f399e720e8280fc3d1007e0f441d9851b219e3b3c7008ea90056407a007c7d9001e066405c91c0a19f114c28d90cf236f) (ReplayFast.packedGroup 6 0x4d9601b9364a68f0ac49a3533784364cda928c03324a115861bb8560817b095405e543b806e50eaa3cc31f28f151b6192946ca74f103c9d3534b864a4d2a941c4c9250543b620b90eca59300fc964531b87f24c6aa40c30b2901504601e9410a80f0fd4a0354b787ce1802a5ac3f71b8501b601887e30fca20543dc838b26ba04ac03647e18fc2078aa59c5390a0d52be018837104aa094c3ca915b102204ac036838aa95b15c496254639b420f04a11d35f083d4fbe1fb9462a7bf07fc69c53b7876e455a9b8d2c519b14d7e8bb8388a5130514944530b8e2635da962c3c1071245dc99a52ad87824cd226bc4d70bd94a4e25785188bc71b542f152918ba614ec1b8937d27dd45768ae851ca50b14f49b852558d22161a903c13526be45948f2c25504a248e28adc25504a600c4985935ca28f451c31450a986f641960608a49004940ee2b190a8a073070c0cc50358f624dd2817c547084134660f78d18a04f508c903935ca03b0dc48b05013807e4a427e6c14520c93e1e1e591e49e8313149684edb88020ef4a0f4e5b87ee1c4c6bb81691af713049624d77898e052c2844d75880a4edc92847a7829a4f7a2f3d0270bce3b6c6bb8fcd1aea0ecc3d38e5b0782404c01c9293040640e26bbcd7507661e9c72d8d7701660eec1e0901d202600e444a4d798b3221a26bacd79205e35d441985e71db604ec3d98089005e3e1a6bcc7a71cb600dc6ba88330f661e9c72d94ad0bce3b6c3d38e5b00620224095812d250a3d026bacd751f9a4ab43d386311cb535d62f381e91db5179e813915b0f4e396c2f384012069179ea5985e721ce40ba2f3d4b5106620c440987c710a2456c3d38e5b0a9252bc6bd8f41096a04c427284e70cee20748ad83b30f4e396c6ba8d7906e210cc2f383cd07124074000800322ae044c92a903aa96b456c1d9841ea2b752cc3d38e5b006a013c8ad54b38f4e02bc72d54ada3ee404a81ac3cd203935ee3d38e5b006a35ec6bb80af009e4b5c81a94ad230646b49b983b302824f7c1fc851b205e150c20184af0f4e396c057921120260dc49ef83fb2072146c2e68a86a96320cc20d54af879e404aa56c7a71cb600d405792d7206a0f6c2088417011e146c80e903b02920dcc81784af286a4c2441954aba42a20ca3e4c40b0f914cce0658024a5bb100c99952ada66a40ea919c0c102c6133429b8129015a0cf436986270e791e9e3d38edb03de3e1a8ccc4af09cd458e1be91988f4f409c919902f07f252ac919902f07f21e9c80992ad27b620cc4099425086249f47a092dd22c549f61fc814f0182131c93e9316a5bb1e9c80992ad27b648cc4198813284a0f0c01683890cf620c441483711aea35e425d81590ff21464361c51d0aba1094361929ea55b48cc81783f907fe100c2008405206a407481d805b06f64b72919c5490f4e404c1e184231066204c91951a1808246822f3c4e70f4a179c2ae86bd255948ce3d39013005a48cc7c354a7816229b2a51c14108ad1e9ea5387a72072528c05881eb1f9952ae2a19163a2c640d2a54c3c714b5529e87194a2a94b016c43d54a38f4e40e40fb8edaa9430dcc25784070f49527e292873ea9370efc91047a7a69e40743d3949aa48700fc921549b94463e1a3d3d34f203a011ca4d851b0f5620d420083f30f4e40ec2ec925d205e0de499d9035293b150c211549ba69e0efc80e53f989ca100c86c93f8a93300e41e58390a5970fc49655497807a112ca085495818204a2981d3031035524e25792bca9230efc8ab4631809e02cc536462b8c620f9c315412181820482a47c58d07e61622a46c74122260ccc189548b8d821bb233ec67d22813a568e48e94a9131444a0a548789be44daa42c8870d5d444624f9110a907126406c5481856251fe3469106a51719cc9454f119e2251f60f88eb8a8f70cf43a054798e9651de35d872aa8eb19e48a0547390ae2212a38c50928df15c4218838aa8db1b14395546b8c6e4cfaa34c57122bd519e1988366856f0adc3439106a8cb18ec38486008b230cd42c854638e261802a30c8c500494dce19d9372a8bf00dc8ad545d8d061adaa2dc0af21cd1c463888668a8b304b4044545780b60092a2ac5a10535514e0a08360a8a30f1c20f544f8a921082a26c3eb0c65512e0b080c1256151262aa86448c37011c1de861aa88f104402d88970756055c22e85188c37186c042540b87f2458a974c0b7268928762d68a1c869f3e441a781e51fad1eb6201842110661ecc3e3808900064a921a7c7ad209a4ba43d683b3069e36446ca841100b60eac23a940b0166020c08591fca873016c41c943910ea0f5c3075217881a485aa22c4712811502ea0587aca5d30eec82151e7843602c49a247ada5d2403c8f38a831dca41343d68141029e3d2482a84b522f61524419883110a2139c37290630c724184202943f858e174c8d2535b81ee06123d6ca830f5a3b929a1c4b5287d37866f084e6a5d32a0c772927b829a1eb2914c509091e141a8f3ca831dca04ac3d64d9387d600926c7d04320c22a2610d9344950f4ba420d4a8383de3e42536c21b26b5299e77281f3201d292e008808c9493006c2c590e493d721d44f54a23805649ea503c409283d27ae2e9860e90471024411941e93d3015487249e78ac6168a034d22900d1186e8e08066869f08cc11f81b7209a)))) (q (q (ReplayFast.packedGroup 6 0x26410a8cf11a322a546f6857121562a5ea5f87e918de070c67f4a9580da085468c8cf1013200c404b8ad905aa17f42b8937102c62a54122835f0fca0fdc0a584c71b4d2a5604c8215012e2b64018806d1a3233c416a85fd0ae24dc40b1809d070206dc11d903b0c9a1a440a1858d062649243f48565076243949f787e509061e3a3f4c031297e31bca218da08fcb00c468380890f6620cc63d94c085ab346401887131a0e375210ac09906e2176499b821505aa42cc00c804100b2016c8ad9115025604b409c93210246333216ac2150bb2105c04c862f266e09441278381012e0cfc3f2824505aa158c2c686530d221fa216ac251049e17f416a948117211f9619f806d04a2093c11d81a903ae0acc15f87e50bfa4cfc2b1948f0ca61fa61698b908fcb0cfc128824f10c603345c58a9702f62e3a10ac5d9266e02641b893ef042a42cc020805900b6456c88a93211ac508562ec93ef082e0264317938f266e0cfc10a824506b60d7c3f2846b0e7e17f499f86530cbe523a3f2c157049a058c0b294550fc908562ec8417013218bc19f933700da08ec0d481d7050e0acc10a816908d61936188811b062d11ae384933c842b088c303827704f202642ec933703522a5410a87e9109201b40eb82b302ae4fbc20b862f0c9a09ec128824f0a1a058c2958c510fca2e341cc846a952b01b40eb82bf056608ec128824f16ee2dd454a8c5102ea046c56540998062083404f821b0132026c6788d191bda15c48708df58ba64b143f14ded80624c842fe87131ac6375604487b310664ab4a604db98562519a678c1f303de33c26d3c0310a0e142429c84310716205441a8d19284e5302683c13b19bb07bc68347e584aa09440188d7101121ec43d990bd1066044466e8cd926ce334a0f1c25104a600c404487b90fca078a6b1cd631ae131ee2028c7b07864f6c98a854d1bd931ee63d943518e931a6202837122b631a41e18047262a369a634c40523e631a26b1c12b21e935462be92c495b309541288031025a02243d887b3217a20cc08892a502ae02b420a8df5255a372216ac24f0bfe17f41ed83f70d9a52040568d5105aa2b62628c06d036e358c2b88c509ac7093c2ff85fd07ee35c46b14d51827204ec6ae4c5787864c52628cc5118ae33fa628c253049e00c4628819919b21f6c09687b90111315e62b8cc3078604b48af4c5184a6093c01881991aa21f6c1e187b928b231426b8c13b025a33726a8c253049e35426b1c307060a2b626a8ce510331312e20591fa9893013c4508071273d287e344858c8fc7094412981e30fc620541c483b3076e43946d047f583de31223f0c0ff239501b63fa806d0c76287c3f08411082a2904956883910ea07cc2f38d511ac61664a0747e180da287c31d80b3009e1fd43f08251049e029c054833b046629043de86fb225a218c51fca3f144e284488d85bb148529060f9851a943f18c43fa8a1e80db18c405987e107ee00c403683ff07ce104420a85ff0c0215c437d87070e7629046258ddb1b921c8c5474c4b806228c4a314a41989636e2036c7e10fea02cc0278251014e02a419d820d00da218c520406d87ee094412986010bfa17241f6857100da078a50fc1f31ae11fd63fa863b0c6e1f8438983f7006202cc50f83ff07ca0f9c20884150c0615c4a318c4b1462376c6e483b70e46457c09585070a1252342478a60946300c45184c4b9baa28c644483b526bd287e059804f0fc21c4c0548a3129821ef610683f704a2094c1b88405143e180c2b885d303c61f9403684ad0f79287e10683f70782287a518c7f50c6e346250fc25104a617241f681e30fc61f9440a87b91072409c29c84228feb1f8438983f70c0217f41f6857100da52bc020871307ee18042e483e704a2094c05980a9041a078a3f0c7f5143e1f8431b863b240e013c0598c4b07fe0f8c20884151462530c66c8ddb1b42372406080370a7a16642ab80250b1629caa61d2ad1bcf20cc3d99374946337546b88db9027e47ca3f0ca1f240e1fd43f08031070218c462583e307ce10442ff86010ae21a245189371009e00dc06080251467159c2c64a319baa35c46dc83b5027e457a50fca330feb1f846f394c30c6e481c0188c4b07fe0f9c20894c90fea180c2b89463076e4db23fac415082202cc31b824f0e1e1fd42e98a31009e00dc50f4a3199c2334ca50883119cd287e1f283e30286030487a8025024e028c2c583051462287c3068a36a99337546dc813b23e5531e1c494c5a2ee4b72a61c63118960f9c2ff85711a3252fca60c1ef19fd52fe01892c49bcf00c43188de71b864b142be8d068fc30f6c3f08c4b146552d636d85fc946707cc6ae47e187b628cc31b87e11897481c12882531895339e9568cd88fc30f6c1288253296a379c02780b30ba60f0499a80a9106608343f04a3399ce28cc2fe54bda2ea513aa5dc3010616289a519c251049e02cc51983051481339e1ed825104a600c42b88ce7240e312e02780b3189602a42e9820d03c61f943dc9374a9730f049b6c13b22bd339ea5a92c50c62379a625c0b3009e029c318824d18964db4673543f816602a2919c415246504de09b943e969b0aac5a652cd806a4b32a46d13f2919521e33f9486a81f102ca07536788024d9a998c3c7266148be019922ea5bf103496f4623881a188a9d2c2032749) (ReplayFast.packedGroup 6 0x33c21d7cc710d4a1a9c1d9804f075e38861e083b71b49376e20a816323a204a26d1c3c11c41025e25a809698e3376c1e08ca126d231c41dc8da306f6016c01d84faa6d3013c01a84fb06f64c5e1db8da2a5ff14dc2438532a5fb084c309471f8aaa141204bc13109c9023e00c83f902921c7c04b808ea5db134498b52cfa59e47a293ec44f24f94b3610f816721654af61a8854503014ace25a944f270220c2936d30d289d48a62638508a40f056425d8518a3f703040a080da824b05242638124a3b311ec284515b899a5252896c89726f64d1287cc2130c2137d60a585049bb7376c20883c1076e3f740f5906a9bb7376c1d983c11c4237d4728c3b7078a39aa710c3b71dd537d602780af006a4bb26edc3b300b60eac8728df50782388496683c503e2376a710c1f11df537d61d983c1078a37d402d90e507564b347574df59bb607ac7204ded828204826edc3c11cf1375609c818082bb131c0ae4dc9898e4aca6e1c54b069606026d3c3e507b648a26d0c3310491362e027943e9ae3021c8e491d89ac752540aa405780ae4bf26aec1ef1a0134f60f78faa9a7312d409a84e69a6f07cc72c4d1986f60f4445e4d0787be0fb43004cff80b247f2678c6a50d4e016c1d84ce787ee17f4a10860299c304ac09c91d908ae40a266ec1ef03e63e1266cc4b5095e3882624c4050806426244ac405080239c2239c7130bf90596292852b094d040602b816508e602fc08080f48fc3225405993450432085c44b841106f6013c01b87e1239613ec08292c3042a1a941d8489581664d1410c8897082218c402781cf112a01c487283ab0cba03cc85b4895839e02cc9a28219042e225c208837b0c62013c27d8895042a0ec4352858b1891334e1fb926c999b04ec91b4cc987ee17ec1f6850099870f6ca5b4c7b880a106a637c40926c531a62008c51808e50aa5c6c63b082a086c2ec919e96eb4d7ca4e4ad988062b5e25d87a495ab08fc51fc23301511fd61e28e768fd312bc2e992bc8fcb011c9db47e3896a12bc7ab47cf8166041c8e581cf0717105402780b325fd045625d8159022909ee27384e907a60e0c20e427384ae096418a424d84ba096409341e38a86362a08fc0a702be47f2088c541083903161e0925c80db134492c404d83c60314026806d04e61c4c1fb857100da00c4088811f0fc600c404481fb025a330a08fc5710e260fdc018814b098e35dc28384310a720e2c40a88350782108a088c37104f63324096811122b6457c0ac804107660ed43e78d3c818b013403680c5049a047c2b894b88fc71ed440a93ac809b01340f147cfa82e34ba3dfc1631f991ef62a194328f331014a274797870e1a4e8bb8422809b013406283f70e26180c0a8844f28410b5638983f704f7113c6bb40c580da0314139427987be0fb4301427383d234da062c371018a481c1398d7126ea456c3d9804110664d9ca1a917b19a6338413bc3b3282d09ce03681e902864dd422b87b31a7a09564199434818b01b406242538a86100c9b4404d809a078a126cd37048707fc28d41e380da07a40f98d2082bb3f340a2944a823f4f7c6ae404d8bfa1c2438986db009a376c6e1920726ea04ec66c87b70286436422b91951b91013636d806d023e4dd409d8549009a1edc1e1931521b20f4c273404da40e09ec139827904ee0dc49ba813b0a921edc3d9915b0faa436441984e726ce12bc3cb804d0f9e1efc0ae80fd02f9047e38980c583d234e2036c06d19e102669b4808880db0264036811f03c618ec31b80c5048643e49a287e90ae21fd4126828500b21a4c56b424da1f2094412781d7049a0acc51340c580da026431b811f03c64d143f4857106aa0d6c5ba8b91018a016405441e3823e026431d863700da08cc10b8219046e094c2b885f521c200c41068d190fd2174c02d841103c61f8c3de8d0684a709441278a3f049b346412a825300620dc412682d5014e0064020879885ab093c1f28b910e260c141838d6313dd09363fa824d02ae04445c682d502be1f9414d411184aa0944018812d283204423f2c26b0c99047e04c863b0c6e01b411c82410fca15c42f785f7023d0c4e20a80ac823f34643f48c5106f610448558ad907de2e3408f83128fcb2b5414a87e495ab2b5414487e59a32314456c86930fc9314612a825300620dc400c8041012e1e663cc915b106a04ac096813b19ce1c7c66e4ad595aa2b5e062805915b21f965c68313015a0f940a18124862734645c682d502c60c4c0a587e495ab031414c80590d272b641278d19171a1a4c62880ad07ca10545c88713060e155c6b18ad715aa05cc5534c51971a0b543264693849a0c141818b91015a058c08f87e507ee14243018a950d2649ca5c8c3db07ce180a062c24d1a321fd414d8057018a2b640958b8d02be052c8558c692981031602b8ad9171a057c06280ad07ca048a5c6c1ef19852b2e1968862952f1a4488340f18ca6197c2c640a180b6225c10a83b0813333c4126809901e201b456585710142225c3f4ca971a3102865658571049a0264078806d01424d1412381b70fd23462050c0a10146093404c80f1159643841068571006237d468c4b7781de10ba5bac251049e52ea565c0990bfa093416a80f18436105c2ec933714da091c12480ab01e20ae41aa90b6952b110428442158d4e03cc14d409980da)) (q (ReplayFast.packedGroup 6 0x33ac14d5531886204ac8b0552f8b9617b2a96c6a30c5554ae35086a30f214d869b0841e96ef03cc5bb55298212115425555278a02453e226914eaa4b016c1d55523825a056495e51c78dc2471a417d50b02b220ba2b0c4c70296141a0c4c1890ac112fe0a284c7097d48a60a29228aa4333c46d5551fa2ee31eaa8ed1752231546e09691eea34300648d051998a7e46626fac70b1be907660d281d8aa33054428253b382a24eca25ec4b50979545e18c90c296b302fc5ac5515865a0c044315513880e2b5aa88c1c72885506609694192a15543e1a88184a19f154c867550d876e41b2a85c12d254953f6344858ea9eb1014a7a4117822e53f40fb81ef1ee55426158829aaa0f122c1d8550588064282a81c3cd009e4412a80c031271553fe22e84a2a9fb07a408b47c989761f22a7dc05b08224394896d345036244b2a7cc26b01b953de2058ad6a9eb172c30854f388ba055c94953058ba64c12a78c02d297d53be2e98a8690cb21942e154b1a9a652c2a72c40329c953b62028e88a9d71fa441854e9a42a207aa73c5990b853ce6023802d1e715396a5592dca9a70dc490a54b98ece43fa800c32f06c9045e08b900129714de605f8024a6e3055c7e652f3825e2fd43e987c729a543161b8881d09621e92800c1eb1731220621a8433218911160f3851a875f1e1c1b4426186661d02107c445041d045e13083af26f2045c440900129ca10149b894e725e63fdaa73c4050806502c7fe54e59102045c800923326e339249b88e45293a20cc40990d71c4d4dc69b8940b1c854dc620283710a92106c41892e129463852800c117110240049b8923308063dc486b8815106a45ec98d8ff2a5e74bcca71c83322f55386a4e8ff2a97712bc90a5371a002220408b937100b600b4a5d85770712205441a94e100b6105c23883b10b2600b40e18868a9c345ec7b75371a81648cc2008f6b1fbe435c40a883522f548ce016938aa003220408b90011c4e00cc2bf923316ea3912919ce2721ae205441a805b297645ec7215001822e220471f840126e2389a16bc6d505ad220608b92332002391c7b988812669537e39194c182b212ec28e5233822e3dcc20b8e47005a53047f1805b0afa2dd49198ffaa9bb16841d854d5825e534e1638114a97f100c9c54b59818205a2440d4df1065083e0619282822f534c98d811703fa083c02d8411297e52748bd88811f59083ea69931b022e07f4107808522f63e62107d4d3263652fc08bc117293a083c8bd9096841f045c107805b08222d64919c4710762164c4484b59a2f63eba107d17b010a41ca08bc833102653549e988331026509401683890cf610c441a87ab10721e6c3e383711f5e10cc08b8fb51a2a344441a87ab10721fac419937d038e17542eb806b00ce193c42f80fb01f2011410787fe822f3454208805b0732143423881d507624e542c9806b00ce171407b80fb01f2001c02286a9094e154c91986451e422d6425a81310226045c231942f10995356419881327a65372440c1c71102164ca6a54df90264f4aa6ecc691f39536e22e92068c470dec31154c188025302108c1312549077e0ef822c841f083c10854d383d6534aa6cc3510e461d6aa69d4d31d1638d4a689334a9a7105ca69949d1d0e38d4019939527be15f44348e6f0b26535e02d94d588e20ec2a69d4d11c694a76212929d226d5346419881328c5533e26b8384a9870dec208815ca9770dec1fc86238c464cea9bcc261297637fc016887d26f2530c764537984c252ec6ff887d075e533475f94bf293a108c8bd8ec50a72153476184c126f23b2aa66c02d299710049c554c9884a430aa61c405271553060239182a97f4bcc41954bb83d621f643e8eb4a30750ac042482f82fa02e4417426184c2460ca5ccfed03e23db2a5bc1f50a3552563908632a6f712ec9329206a30707ac1308b9983ca3e9a130c3af04c24dec8c18b98a5c312d49c0429385264b823d3c03509fe1e9c679518383d6460ca4a840108063f82a4ac1eb2306516ca4a88331062204c86b8f711ed63dbc2e694a0a95f097412b80dea92b106ca4e943f8a923fca8c1d18308024b5e0f88f6aa30710548c1815725ae107c41987c71026435ca058f131ede4e2c001811297334dec13083af17314616202840120f92e66a1f8035015e46145cc8f72a30b00d440a8835083e45ec2009185277e41caa1fd43f1fc600d405781e728664062a31c03324995166a199036a8ab16ec545543fa87e49447b9544b8f8e044aa1fc0af006a4f7c0f38f8328670534046537b84c24dec77893df1d6903fe01b80ff017e036a9efc88922ee4942108c3430459083e10782110f414edea4e8ec4a75b050c093539f81d60a6a9bdc26103d63afc2008ea726e300cc9c540f581fe02fc07a4bf582b2469a130c04f06f60984057803509f64b9a5ccc1ed011a05347e44261875e09845cc8eb4978b21d487c4b99806615f45ba92e51e1109861d782611d4e435c40a883526e109861c0836d009e0ebc20883cd220a43940d481d305820ae415985770b260a745fa8bc517324dec1a3835104c244ae895928aa6f700cc0df8868a6e352749728ec4a6d30cd411050f98ba643e2906c52b0f1947460ab920ca34f04bc8d34c7182ce087c85543af98e20ebc67891d118e60ee46d251d187860ed46364cf18822) (q (ReplayFast.packedGroup 6 0x41dc8398de728c51c460e7838b006602cc87383ff0f9200cc6b840718c6201c43888eb707fe07c4787471187fe368c3f0807125ea06dc3888eaf1df615dc77580331af11c4697a81cf036e368c3f080710e2207c46488c8d1d5a0e2c2cc85771d6620ae2e1949d105620d2388d2f5039e0ffc6d180711d6a32cc65b838b0e21464e1e083b71f2d379e3f488109b4300d402780b3036e073c04884ff0aee47f4434859919f9362e1e0950c988f43648f447c9a50e425a388d1931e111a5e6448c8705350ffe34b87e107fe362c10692d500e20dc402780b30c624bd40e78eb719223234756811f0716174c2cc8e910f923aca34bc033006e1f841ff8d8b0432085c02780b3014e4b5403883810c62368c97a81b7039e08bc11992c31bce287ca1d84fb0e220e2c6238ca3197a1a5c2a48ca6943f0dfc1ee83eb0c02287c2ff471190c20e0438892451b414b0e6d18033006e1f846c58217009e02cc053807106e24ddca8f92c30ba610142be946310d220444c685990f4a50ec74c955309763bbaaa9cc9f193a0e2aaa8c1ed1d9d377e0198d50944307b428d43ffa5aa01c41c0804f016618c41ff8411082a368c97a8ddf1d6e3abc7598a21293a18ec11988391062029443a882902ae55426efc38125ea06dc96a8da3082a10441ff80710c62288431d8da18066377c77e8eeb0afa35e2510d2f5039a073c02783e3006e13ec0598a210432368405255519d5a3acc75c85990a861c8c30783d70a394b0e6c582190c6232f465c92c2aa3f362c10c8ca319424b0aa1dc4fb01824784012865b0319368e3f080711b454b8e3f4883118f54a1e2a48d74a4df10fc75c4ddfa9a2377a8c9c5430afa00cca8f8388a29710142018f0a9bbf106ca4e854d1e1935c62a18d749abb04b47b1471196b205a40aa828701d649ba34bc69706e231ec419881307120e1ca3185730af6331c67e84bd2611092632b914a817f1a9c2534071849201c410c81f70e221f8497a954b2aaa218cab888a104e202fcaa78ce182a24a1a431c1ef1a251c46aab824980e2086410b87112ae60e0402780b30c620f3401b810725ea073c119822f1bce09244318d5d1442029c0ab821519c2554c3e74ce1aa8a04ec018838110c2464c922853f25c6155c21884a72afe45242fe4863aae601c410c8037020e0e0438892f5039e08cc10b8de7049208bc1e6803106e2013c059863110c61054053816313ca02248b087b50f6610c440a8833295e1f3ca3192ad1a392796096813b2aa1218e43092450aae078c52389e50839092604383711482092467085710bfa4c84431943b02aa35c46ef80dca8770dc406081272a62037a6f3c1cf020e00dc02780b307ee113c6f384bf295e0924510943b014e55640b455358e260fdca9a4ce780621ecc409808907120e1c0958ce6aab3041c01b84c10a9e113c59694af114154d66bb848f0ac14de62cc87c8a48b1c2499480f10e861e3c24d878a9bcf0544aac4a2187c6491466186890b1a196c2b393790535092654b947f0bf903be2aa87070f1d028e1f280a3025101c638881f7009e02cc31880a9268a0f6c1f2807125ea01e4aab954b2ae209c4aa7844f02a21424077870b0c7a0922138cde726cd03be22781510a1252049e34071809e02cc0528157015210541f383db07fe1c44ab9803125ea01c403c8a2103e6146ca9a80ef04e2155c69e95450276152c8c992e3086255fc30186db24124664253957d109d55fe2b8945d0712129c408957d88ba55ee4149292a32707bc7d24a218e2202cc02780a9014a105497a807900e20ffc0188a212a6a03bc13881e30aae08f42108a4713cb2794419817523d92886ab987110166013c054841525ea01e403881cf07ce0f6c1ff80310c62088c8c98ce10ae2180c922920928fe08f431d81e30aae44fc5108a4714ee1e5c5178a7b05da0c6c5a64ce18062457c5ba813b19c1464e227841f10661ecc04481ef2325369e41c88750c1d09c60a887131b4d03be1f280ef0492330c0608301275903be124924519860cc4186827102d203bc06c55358c7654d2abcc44f087d55de19880eb02d155d6027945e8ac31c4c2b0557387661c4602780b328bd1bfe37f8710aae307dca5a554b83ee552a0f1c54903c555be2a59082aaaf07dcaab554982765522ab6c13b025a387aab5cc0117f616d45a55569806208146a88e58aacf04b409c8f3caaaf07ccaab5565888210ba8a8c4c122a1558e09c813b20554ece22793b2aac30e241c38ce78ae210c467351b783e646daa34c3f70bfa341ca34850681c70fdc94085090df6038aaafc3f71b923f3419b847305a6218c2ee85faaabb0fb4284555b8dca13a2a34c12b28d15566389847327de341c2ed92810b19555e0f78f82aaab07bc68b555383de3412182c30501c155460f78f1caa9f07bc7d754b583de3e72349c693071109eea5a827aaa9b152c69c554b83de3e9aaa4c1ef1c6152ce38983f72a8e020c1f6843129661e5aaa3c71307ee180aaa2c1ef1f45007e00f801501b5020e3898ce680a701fc0298082aa870ccc3175193825604b409c9192aa83050c87a52f581664bd2a9fc41502c6029aa9ec1390276394aa84c2572a1154ee40e87b0aa73227c395553786be0912a9ac35f049154ce266855322a14c5e1e093169ce70f141db8e7299d7134c1f74ce999d2) (ReplayFast.packedGroup 6 0x88c6ba858103964cd441988310f6620748ab80012a9202220e5c3990c0e45f422c90ef0ae2279c2cc9335106620e441887b30f3620741ff85c122ae0ab4000804b0092022409581ef09aa0e041b981cb0fba1f7c89d879d087203f49848a9f095a1f322c0c0570b3237442c08e089ba3015c6268c4f1ba238346cc8dd31bf9374602b81f11bf935d600780571c0e07bc71740b380ae02cc1dd9220816735d40078057016637448628e61266a04ec41988310f66207499c50c584e200c46a88e309ba3015c70485990b0315242c0475b8dca0d2c3ad4d75801e015c0598d751b9b380c0f78e2a9aeb0eec1cc83d10812181c6ba81f70062373451891f30ae204ac09c94b32ad238a26e6ce350afa28c26bacdfd24a200cc2cc857d1aea206440885390f3620742e09275089e1aa4a7f40b3a45e003e00780b121c64cc405944ff9a264972059c00f007602c498094330166146c0fa904c801f4cc40074069825a3d12007c0b309fe49140078a4100d2207c31891c71f45207e0a8871304e63662034c6311a09003e27f80b3248a0fcc01f804706e63abc01581872486070c2e880690ae2207c07b8453001d36661f9837902a21c4c8be845921de0e343f2c3e50a1113fe27f81f70c623e9a27fcefb03e23aba059d2e324f602ca05ec03b286502ce99885d3070210241b98d9909fe07dc0598dcd2626013405e87b10f6a340c86244ff87024b8c6cc83b909fe1c4c67387e49b33366475744ffaa9613fc77d4dcd86e63bec6e68dd121ea4c4a971d33125c602c401d93010a3613fc0f68fa6816702cc7d152e3a66229045108eae8fcb207c3f2519b882a13042a78b2d23354b3e1639286a58710548cdc4c107ee113c1078d7b0e1a466a943c4bb247e0452941c3ef0e1a49ca922c0b31f1548be02b80b31c5d48861cc8e51077e397a063c0c72ac947f60b180aca38f1744a9d931288db0f9c2a7846d0c3d43d63d887b5218b20743d287ab102a12c2804c4cd02c640223cac63b0f29368e31d8da29e831c4c6734de7818e4a0a6f2c3b324b9374e0f68e009b47155438383f719924c642fd4da187ee15826cac44b0aaa18ec383843f199231be2618f408f2b1c1c2fe45d1808e52422c0cc7b106620e44188875103a49d422e840906e6174c98487e90c1e12b425a8e0b0e4237ec20a81630a6d15d643a940e816713fc6ca8d99016602c402b93071cf1063e6b18456817b013402383b9006610241b99545262604ec3d887b522be458440e88290f5620542c085750866507c637806500ce1a7486284b10c1203e40c785d111021e54327853f017a056428e4d999b2a02cc02b81ef1c0d365602b86311cbd35e60b1915a89ff07c40fb84ff1d5d35c606093ac9a3712d409891c68fc312d40238409293518c601581c3288513fe058803b286652da274c6e12a5d02ce023922e80d30efc02381c300d2455a051c6e909d1015e05980a300ae33e427f8c9b25aa07c46ca44ff8146015c0f78cf88147015c0278631014613fc0ed8d9889ff13fc05187e1016702cc67ec04f19f91f8602b86310fc2411227fc04f016633f427f4cfb828248423e7d1f71f6113fe1b980a300ae02cc3188f93006e1f3c82e840703de3b9c87392d52866415c8309011095e173496740a38146015c02781db016600dc27f8cc701223262663c1ef19ed076e1bc803909f5028e02b80b30fc233ec96a80a321c63e240f89042814733ec96a80b30f9e015c027945f079e028c7c781f120b5028e02b80b319f64b54027945f079e4bd40ed80a307660db41b98037198e172c04883db235a083411993791e2e15e453e4cc79e92150c66341db83b64132689c137106133ee3f08057009e02cc67d945f079e3b740f78f8899f7013c0598cfb19fb0f3ca2f4cc78ba6331a67dc05719f6013c0598cfd1d2e517c3e783b31dc6174c76f8543198f0dcc6638c7a99fb028c97a4cfb80ae1f3c97a80a319f607bc7c74cfb8ba60dcc43281ef1e2e1ef4663d513106121960f78f8a839f546c3de40a3839a073c01b804f016603048f0811f014a0f8c1f280a30432009487a818d0286197c169482b8a9a1082388c039079e1c423e4d1f71d611e9e9c8902322ad1c46946807c87ff0eeca73438b83e207dc75541db83e23e2a038c1f303de3de202bc0370fc20ffc059863100e2439cab9805703b63eec68e8d1b1f3e3ec42e692f5039e0e2c7db94a1109e47a4a198f8483b701c4ab98057006e0ffc059863103e207b4a2c4057806e1f841ff8381009e18c40ed836d03e2015c3d38d050e211e9e32e8cfb09f615dc3e4471180ae01c40ed81f10166439c3f092f5036e073c1c583710aee3e8c7cb8fa50b321fa4432405780e2076c0f880b321ce1f84027840525ea06dc0e78711082a015ca9f8da100021e9c8fe8cc719fa342c25a92208f4f07d43d347118e2210142e583710aee152420d883310d6204ca6792148e233e647d685770b3220aa0edc0710166439c1ff837125ea073c0ed8d171a263ebc7d3838b0a924b8c7da41db8fc218c41c092f503b6073c1ff836d00e202cc873803706e2013c6b887111ba642141c594631bce422a388c04f07fe1f8401b838106da18c497a81db1ae200cc059807121ce1c446db92871bc935c66d984fb0afa1f262cc89c48e23073c05990e70fc20ffc1b8838b0e22))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc62668dda89f309a42a981651a7609a4331865905160a041b58d4725ca28e4698848f08a634a41da827119260534691871906961b945e441658a9e09a2045c80d0116351c145828106d609a412c82570fe2289c5148a2b06320d2c24e848f0936348c4f18a2d146a13e40b78b4d0aae28040b28a368fe31fc4145828101160dac13480b713de153c5da8d3b1a8e198c32c82571a461c641a586e5172d27be05b85570076053c894480d8fe20f1c62f44f98a9e13e4404c14b17451fc65178269091e28e2045c2690fe220244f780b718be293c24785551a76022c249825704ba00ec8ef408b9a7e0a2c1478257199605a4406813102b20ef41e18aa71a6234a404592c8949f27bc3f880b7101209a4527849d14a300eca574a4f98be095ca088d29078646ec4064a2f945e3d42523c04f03b528e601b8107295d28be12b837b06f2250c69883b51a5127be3f880af192607bc676480d9a7e0a2c1478257199605a40ac8b229013154c13447f184d215542a98d3b04ae0964513826905160a0427c87f12376324c09d89ef02860d8c69182df14511fc612b848f08a628ac69483b5078634c462f856180aa517a27ccd3f05160a3c12b8ccb02d20564500426985160a042b08b8f10120d8c1b582690a92150c27c8d3a8dd719e4a45426985160a041b5874506c60b6c649825904ae28f4517880d14f21b0433c8a510bca1bac44c87f103de09a2406c70b061a34ec09d89f690132e3c6498561173e348c51c880d1a7615244048a79148e293c6a3870914a307dc6a04a4f8cc619643a287150bea29d2523c80d1a7615242b08257145e29c40cb8cec9013095c517829f04b228f432c82811012294443348098cf22022406c561173e28e4691825904ae13545238a3d145e293c360867914a620344334a538cb20a04528c7450eaa450c53b4a4f94f21c2c389864514e9291e691854d0a86351c27ccd3f0e16130427c4a399a46096412b8a391452291c2a685490a86351c69d870b14a21b0433c86ed1132224c443889f251651b45278a530ed229325cfc56104b2095c5cf8a3905c628a286bd2e51a612e7e2b08b8f19262e7c2a48d3b0a8634fc260834b1a8e55e41058d40973f096412b8a3d05ba28ba5c7c5610cc61964145828104b22e7c1b18d2321ce34ec2a48b8f0e3a4dac0a091db19952e7e2b090e70ac2199c32c8d3b0a9205349b592111a8233b42c78d290afe29c22b0cb9f0ac22ed60a6803b244e114c694917f022d15862b08d3b04b6097464980b7009e076c69482711a620dec01b80248ac32e7c2b08153089e489a5d1c4c704992e560a982738e2609ca2b0cba31a7e150c5cf828b051e324c5ca83f70ac2332c0b4812d02b205445554ba3973e1304a058c93016e2e548fb92e507ee1c4c6948d310a02141c1b883b52a612e565ca80b6973f435c2a48d3b0a8634fc260854d1a8e55e486b85491a76150c69f8b95281602da5cad1f7022e34a25c7c25904ae2e545c78bb505ba2e7a5c7c25904ae0b841778b8e972b096412b8b9517460b9c5e850d79a460a2c140836304b2095c86b8b9505c62e8a86bc25904ae0b7c1768b8e9ea3013c01b84fa9b4f036c15a80e096b30fdc938870d0bf925e60968f50816702cc00785e383ee072a1fec3c721a63ab20e5c1f11d5902ce0e5805b16b207dc4bc887b00ae17943038e0306e20f046d383fd1c12178c2a48dfb016631ea4bcc1f716b2016c0e5887b0bca181c6d383fd0bc6016c2088405282e11c41d983b1083e164c419881321ae25e486d8ee0a1af436c74b49798a9225e26d3c05b0822172c202941708e2153c1d983b12812107c2c987211b4d2d660e5860703ee2d6402b91c71c06382c1e0949d1066204c86b8dfca38f10149199064a1eb04b487a4dd3aa0e43924bcc131080a172c8ab92b31ba6055c0b788972156422411a8978a2af04c493645e3a87a058c8ad85e32156197c907506583e23aaa61dc139025a3cd20e5c00f0396015c61d81f71c0d2d6601f805b08220dec5ac4c3b83ee419461d50f5a17a53dc00692a4a0cb00fc02d841106f6172c303920110f60f2477b8ef92a4a102c22e90f520ca3a6a87ac53f02b24dec903800d28962162167c0c1059e4eb261dc1f71875028e09e80a298773b7c1b8805b0822172c2f290db0aee0f1440c881110da1e6ca9786db18763bdc3f48ef908e20ec42c988911d5d30ee02d841106f6181c2278c3b08e2153c1d885050b26162c2e080c90d52129a61dc44f1dbe0dc43038ef929ee3a6c0a28dc90a0a49241b685551dfe18f43918c3a8bc710441bd84cd02c6456c2f183eea113422444b4b5988a60f241ca90e51492491c870802505222d6485550a988220f2402d803f21514316a5e9312a11308e48554dd3a84e20e441d87d710ea05f48e894f49ba315242a18f009aeb1e8c41e843c953f476428345698ad216923efc6910cd11f76844853f211d1e762029232818f11bc063458186b2492a0e5c1f71dd502ce9708830801f02cc01d80b1260250cc873800f0812015c0e583bb0b02395c7408549083620c404681370282388a2c0c3bb08120dcc2c081f51ca516062a4841b10624b840fa8e170fd2528c72a41cb816600ec05893012866003c02b851b03ea39e2059c00f0166072c1dd83b300ae381c94a81f71cf1072e059800f00ae) (ReplayFast.packedGroup 6 0xf1c4f1808586f2015c331865904b2095c12e803f09f601040428c7d189a13e46358d7918a6114c06f80e1051e31dc1f8917d21de13042a781511af64cec24585f3244a1c5a147c05708020dcc92e84b5106620c43fc81f7103a172463f83a10b264cda042c28f06f200fc27d80410cce095c12e845301be03dc042806500563232042c7ab106a0212333c03f04ae0974014845301be038407b812b24ad0a3e1bc803f09f6010412c8c9d1b5a00a46bc8cd5025a44643da87ab00ca03dc417424d8bfa1b6c2734165811e03bc0458165198e32620b2c25902ca372402b824d051e32ac6268c9d001e100465c94cd196628ac5c68821197e20d42a6934c851f135402b866718fa36b41478ce28ccf015c26a81f70cce0fdc1b884c1101a0f0c4318cd5025a44648b087b3086220cc21183f70a72153428087071b7d218e1e184d508021ea43d9881318d2409c29c934c901b015c27c86370bb24fbc0f98c648ccf36cc63f8ce5051f0ed409692af0f51093612c81651b920a2c147824d03ee199c10d90ab02d2130443187f187ee480a333c66703de3432333c05b0cce0a3496f424d82ca32ac646824d03e232ca126c4c100b6199c14683f724064b7a0b2c05702ca09346528cab189a326420a87f100b611c41d88593112232323f8c057189a3274515902326cd093602b824d18ce362498987b31066015c9cc917a849b059402b824d18ee4dd43da881518b24e64a31424d8786093438ed37504d31ecca71424d8786199c14682591bba378c6bc8cdf025a44643d9883304d220341264269971a50346f7416583ee27ba047c0ef0116198c32c825904ae09740588165043643b4536934502ae0044980826914021fc40478df31bba50cc0a091bb0a92359438e80d909261ba453c4a2d880228b2500d30121ce50cc5008ccf1aa635346b58d5f08021734516d36702624c32500c1f519ca378c6d98d91025e0b1c9b393b1241509a604580b101de0594536801124220fd4980825704ba4a6c333865901a209a2417c25704ba4a6a0b2c0b104b6096412e81650fe237dc0078dad06f6016c01d802482cb199c146828b051e28b40ab816902ca203602d92de82cb02c40b2800f19aa174c20290e722ae36a20b2cdbb007602c49809433140103be045828b051e14340b28169101a03bc05890ed112e439c126cde9001e36a2077c80d05160a3c286816900ae096c12e882f01de313412684f9146e0dec02d80270049093609684bb02b2150c20180570436105c8558c6b06e628bc126862f0e42147442c87c70ff2078408a424d8bb20932517c637049b07dc63f40ef897605642a184030a1a198c1458253194a09340778c9d06e6003c65c821b082e28bc39f8a4f0c6e108ca558cb2949f0dcc317862b0bb2164c65994e91db528be12c8555164a077459049ef83e23232077c50d0cc60a2c44b90892156086c11a8743197202cc65989ef01de32fa4f7c7231671094e0968253223120be64381ef19892036145828f0a1a05a4201805704b609745168a2f105e0dec02d8025007e20346438c5318ae3342406c37b04b6097402d8025007e009c02b813102b228dc4068c99078627ba406c37b0a86100c98a83b3101928de0e78c4c945f0a2c147850d02d228b402b8a37145e313251bc373073212bc20183bd25ba4c5441988310ff220742e68a2a905f150c201825718d6327466a9315027644641e187b10f6e35fc85e87d5007e114c4174a2d816200ec8768897260250cc5008db303ea354a500c00f1bf207d46b944f980ae32040078c6a84d316241cb4165811609a40b284f925ba20cc2018057140228b463f8a2f189a28d60589306945f07bc62c4a2d90a212bc02b91e9242a0dc451781f718992806045826902ca13e496e8831103a20cc42884af08064c544f78a01145a47a45178c9d06e64852517c0b1007633eca198d4c945b28ac058814119f64dac6c84a2b993a32cc0078edb197228a62c98a278436105c2ec86370c592806045826902ca13e4201931513de4b74419881304ae509421891bb18a232724f7d2dd1066204c12d825d06f6016c012803f007632349e98c9889f3015c12d825d076613e41de83c313de095c12e8d7f007e114c94a91bb01c236cc64e812b028644646a98c470f6d13e602b84f904b609744f7c37b00b6009401f939893c7015c27c480d84b609749f3805b08ba0094949802723da216227cc3bb18d509a612c8dc8849b015c1e38c4c82cb022c0b28ca5016205041b083df049905960f78d088117059469f808b04d20dec27c8c5f101a13ec013803f19da34a41e1819716e9203602d826889f30dec12d825d006e4862134cd3104d20ef41da8c5f148e34a2134cd3102ca34fc12b825d04d2317c01b84f91a764b7451c8107106610c406c8851025648da27cc44f147109a612c82691a763724665844f09f2324c096888e89f3053c913426982ca34fc201808b04ae4b7498a8833192621443e38bb51a4604f48cc923705ce10c408a91bb1995059604582690a72059469d84f918be20346988401077a4c5492e8c93106620ec42887d7176a528c6918ccb027a12d427284e708620bbc9ad8a50901b016c1bd84fb09f2317c0b28d3b007600fc6498ced1a5204ec1e1940489f3435c27c81651a76013c0ed8d2904e2045c64983fb1da1)) (q (ReplayFast.packedGroup 6 0x350440d88150f5e20d486e8fe706f63fc4956949d200a49fc7ff4d41a8c63dda379c3fb022d08560d282148ddf1bbc32386f297170bdc1758b8a9927440c8804b9385be0bcc1768b9297b32f6487b8c9317b534fe2af95571f8506f601581bd21912f663908bd897a31d3c5e846eb85ce1baa12dc25b25cd287e1bc8a1e9a771acca944d3187823942686c1410a6933461b99308971f0af45c742678cfe099a063c4cf018d291e523936e831318ec99440f58baa0622028c05101e928de0428dce90e7102c43942c984a20b221c6c3790719209620594388ffb0f14a1547a984e21ea23fdc5d30ffa17422afc55f0a351f3636783ee8abf157c76b87cd1cae015c668455f8abe2094077900e8f9b157c412900f01de157c412900f07924e0c05087cd2056100c8628ed68f9b157c4129201201d157e412900f0abe1f3496d8ed68abf406472b83bd104a403c3e68ed707ea00f420087fb24ba20cc3e384530722407c27d80030abe028451b82111e79157e80c83bd0802497441987cd1dae35b46b494a30abe3cf23fdc825201e40643fd902a8f9b40643e68d0d104a403c1e791f70072021c229810722f234c40aa80db01ba00643489277010134c6412900f08a645e408383cf0072100406080df0d223e0c15b9107005e12a4159808908ba44143d88041103a0eec1cf4d0d911e395a3e6c12b104a403c68695672ac61c0c8be84c70f99209641295571dad20964178e57022e0f0c6988cdf104a40dc10d94a7268a010480c840128564d32412cd3b105e395c4128f3d1a620f0c1b884050ba6107441988310ff253dc25a80a10a9e40aa69dc82f1cae045c4128f3d1a62337c69d815707860e0452a90e720560f4402d8a6d206e10142e991569a77225c8769019001e40da698c5430a920284a05902a904b050408b80b1105e395c1e18d31293a20940504d31905e395c08b83c31ade35ac419883510261eaca128431007603048dd94532342036c1ed82b5023d34a697280a09a1b0304ab34d09879a517a3fdc3f10a360e64030917d203e071c3fd931b1dad33ee414944699a307dc0f48fc88143028466880571f8d33b65e2883899cb0f04a6893cc99c700cc1e08cd58afa1a4a308c0352049028628d8e550142339476a80b11f8e33546719017008e1004308902924ba20d43d58f81005606f4033461199c6405c6728ed50c2240c472a851b1ace3594590900d08963e04a0386310b0a160c81991dd24d1338e6728ed519c64c6c8144ce39caa339476a8cd50a3603bc806802d0a921a4c2be8f8099bf02c408b4cd599c63952308c0a103ee3b5405881eb1f8d136604380b68143395405084d9206618441fb83fb20523b5466a81e91f8d335628d8a6d00b6294480b4611a062337c81884d92066146c1fa900d005a045c536805b2996405a26cccd50a3610141fb83fb07e640a476a8c5720190286050900d21c6339476a40a19caa33447e38cd519c60e0468c851b19c633b476a802d06e235946799033080a4ab499892c50ba620cc41c8831202e1e943d9881310ea4d1420884ad22320e1c1068219042e0fbc09584d9086218442b490290b6216b4050942114360b045454cf394da016c8104ced805a146c9808f81002229b46a8903299cb07bc7c04cd599aa40c2671c3c70a35337e0fb8ed499ab07c47c04cd183ca3e02667c401077a4c3a411c5990426208a665c629228e4732663c47b27cd33161a885e6997f18748704cb98bea4afa628c3b918a132ce10593ca9957188419e873c994b1a24892858e993b4e949d14c9983f6080c7d74bd9a1ee2f64649c74f19252f663a38bd899271d546224215867608525e8c7470e9a2f42643c22f05724002640cc7d069e31fe2bc8eaa98fb15dc2be8eb4846708cc9aa4c778ae2551a312c625036215a2167c4d1059d2e7e5cf8d7695af15c4a0346c38cf620c441484bb240e2b5c0ac86c298d7341c2834c678aca1622632cf411065317e0a3882498b3058c2994c4d8992132c1f684130e6a18d49d585ff0c521c0497c4447888e2a9a623c55306d1157e20084b506e61fe4418881d1db6157c1de9363106a1eac40988510a9204c427384e50d7a109433b87a3107a10f40168f3907112f2697d9262976b060417091988627013c189456b835a15ac2d34b9f82a203041828dc8971f1e0c8a142678546099a5a6cb4d03fe07ec7bc4b4d9f7e08147b44b39998618ba592cb1b162e1d345834b23a1a64814a314b21808e10041e19182954f0de41f8933a94e302a419d80a694a70fdc38393aa94a30ef42009314949f152ca874a378076050404a4a2f810a360a515d32f1db52806199832d0db127be02d841121c9278e2c990f884bb113c06e425b84b609741bd945690c717641fb933a905f015c08b480d878e434a333c8850d5d09ce20b90b3230e02aa042c273010a199c0f28c8c8ccf07a40424663806a02bc980427384e600ec8bf8085029a07940f38cf284e702141118273022e36440fe8cf689f3088c08b427384e6053427c461b829a14d227dc1c70c3509ce04284fb0cc63194679802b037a09cc02d861b1aa5198e027827289f7079c04244f988a6489a139c379007a13ea0b2c453282103be1fa92c8811f20c4a13408b82a209ca042c08b01de023c0b2837904b60974042805b051f00fc0124085810a) (q (ReplayFast.packedGroup 6 0x513c7e24427816e146c2138fbf1c760f0c69244279c76146c2138fc11112011c41a87ab101a3d9a213c51b1ab642c4a08868f1c76349c69183c713de4f9c2b1845d084e19a46d4861f1f8a152420192dd106220a490392931e46055c9764d5b876634847df8d258a3638ec016861f1f8a1524349857d1ecd34861fa83c9203d187e6ad8ebb0c3e3efc01e8db30c3e3efc6ad8ebb292e0e646ad8ebb07f2407c6ad86c3815e3aea30fcd5b1d7602bc3d48fc11c76146c6ad8ebb19be10441bd802d07860dc41fc84d51a4e34946918d210c3e0284a4e8b751066204ca1284310d863c8c2638149018e4a0c2844d5b89b247dc6ad4da9a70602826adc51b1ab636a47e04d5b9f7e146c1e08d5a9b674b2c7e04da988023efc1da8da91e4636b609691f29b531efc04380b7014236468fb8fbf293a20cc3d9945b1d764fac9448f229a5310042018d291f811b0e20185430d8652726adc51b06f6045c20883f71ab604b40ae8f229ab74d743d98833266a52746ad4c698a3631a438e8fc498d3146c6348fc106f600b46c893eb1e46045c20883f702b936463da87b3102a20cc9d7949d255a157c6adc0a110c63f2a634c0610f53146c2008e3b077200b402387a91f8a50a49b347a99c76146c01683b91ab63aec3d487b301124fac0958f2308ae0284634949c9ab7135428d802d08020ee41b98d251a42502c93e80a11e46150c5ba949d10661b0c6ad4d73a62604ec8d841a3834600926b7c6cf0e7535b60a880829ad70fdc26087070c92141c218812b2039187e1fd840d06f6153c260861f07de10fc2ed8441089a334a6b4c3710fd1359620b90d09aa702c46a993070abd354e0f88e289aa31c1c2824d4b87c24c7a6a4c4f7061a1c6a6a3cd471ede071c7184d47837e070c72147e18abe15e47bf8f151f0a38a43f08f7a9a8b3de41638f1699d7159c0c646658cca197c269456d80460634332865f0ada33aa667c52502d1315e62b8b630b5a2d9a62bc5bb0b6a30c2423c14d1aad208e148828303a11bce2e988228c130de497d884689cb3fc427283b30de618247ff8d651ad113967f886f318ae3f6c2728ff91967053c29a44e598ae3f6c37985350a92108c3798cb302823ccc0578e4b0c123ffc20a8549096a04ac6678c571fb60fd41bc8d471a9620cc41a88510f561394218940725f63ddc5da83ef21a640142e4800b080a1fe2667d0030de635ac37986091ffe528c7998c571fb604c425a854922f620cc42884e70dd2186c2f34cb38de6315c8718fda98af1bcc6598ff90a9218247ff94a31e6604c425a8c571fce4d9c419885109ce1b6c1b884010ff2172408b83fb199e02bc3018e4b0ae200b43494ccfa60e1bca62bc6f31a82392c08b8c570de532ce379860928163ffa62bcd511eed1bce7f88ecb18ae3fe409d86091ffe1bcc7ed8d6522be15f47bb4c578de63f6c3048fff1a8e352c9618116952313348ad954115212ed62ec841324c51bce7658ccf20060fcc91683f31d961bcc7fc8e4b25923fc45288fe69017152484d46f38c123ffc22c84c107e21bcc0a892b68de73b2c3798cb30bcd1bce6a38d4b1b32179c1028f768c1318247f38c571d961bcc0778fda8de7315c7658ff10c123f9c5da8ff91a82392c29d84031a9235141e193db005a20cc418883b10a21f1c40987d7070e10d421986f3105212bc0988159233a202c8cc4d41807602bc12d4c579aa6315c7258ff108062ed47fc86091fce35043db87b321b220cc666925d08620f047ed83f329313506988802f1eed333e1048f7698af354c62b8fdb0c124d3c7f34c579fe22ed47fc840318ad2ed67f88bb5076645f41e08fda976b18247f38bb5293a20cc4098d40976b48047ed4a07a4c220ca3fec031039d023e9c0808e8c133fc43fe90051ade3f6c3048ff922fa0f3c9988e4a8c133fc46b78fdb199e3b2c29a853b1ae6333c76583f51ada00ec203812b0c1220c44279213083918261b984070ffa401429d812b199e3b2c0a685e702823ccc5da81591ada207441480af0a3a392c30483bd140d2ed60ac94f7250e1f444278bb49ae7333c8718eca9adf3fc46b78ff9076a35b43fe900525ba334666888329adf333c98d8eca9adb333c76584af1ad74c6c7fc47fd8ffa20cc6678ecb0076101c6a38d4b1fe235ac7259253015e181402790e726e637947fc4d6b877a52723fec7fd1fb6204c9288f768ffb1ff41d983cf1c96011c7f8949d106a1eac4068f769ad305947ed47fd999e3b2c2038d69015e3fc47258543077a011c20e81650ffa3f6a6b4cccf1d961f1c6b4814d0282179ca6a8f329ad34dac08b92111fb5202e35e8159022a14740be8181064a0b841548353101617544034ccf9fe235a472583bd008e00a42a1825314a252746678f331ff220cc41a80f70182051440987ab0e063f6c9188f769ad3041c027850d1ad23f6c22991f7079e45e42ab910528ba12aa6b4c27100623fe40e792891e65187e1bd920308e20fbc2ee861e8de71bcc7994d658786392c1da8d649acf11346bd4d65a5ca3f9a6afc21f2165355e1fd8d569aa707dc8014d5187f61bcc799802d078a15f40e18ff1258a4f4c80288191022206c3ed90bd0f5e43740338fe70012001c1bd819916ea3ffc01d8863012a3fe4095814d24720b8c2f346f38de6070c7bb46f3805a0f14379945319be) (ReplayFast.packedGroup 6 0x282c08789f70ea627fa505ca450ea628f2502ca050ea6282a504c9fd1486043c5044b1193ee1d4c4fe4b0f9d8607947584b0585220a645824b0d9e0204b47af4b0987ba0fac3014b058d9602a2531c3f3072d069e037830b0bfa2e440d281a7015201cc5314af78f0e0daa531c23d03a90ba65888af709ba2c12037c2b500de0ba4148836293f70f740d1432387d6068a166c3230599144ea42889886c3144c195947685d301bc1b08a63019e0ba46198107016e27ea174c06f05d22c0615a81d291eb23d40124ac591de0092174ca63019e0d840378b0118420ba4a0093e0957f2afc5628b0e957f2c2455f85ad15812c262da85bb16192c0615a8a9695f70f8ca264abb893a0e42557c9f50ce227f2554c3f323e1298e98d8a62954b0ab49e24a6394c634fc0678361066229fc037810721e20adc06a8b410ae23084174849d09162c245548aa515f62abc58e8b010cf63492552c66f0b762ae45528ac71a4a2aea6a3cc2105d1349626e93e49683035415a8a9718422bdc5888abf05d2351c24e8b40984330842de926698432c3c2df8abe9773131c28042e985d22bb25a0c4dd16132c2458285bb15790d8669f83311a4a04ac090836090f321e45a04361977201bc1b4877f0f0e04ac06a836118420fac1f08095002200545234c2181aa01bc5dc83690f0e1dfc61083609a430fec2fd4c218aaa30841fd8600984304ac29a8b5101a6303e66f808c86c304ac74a8bfb06c20fdc30047e587b61f925dcc12b1a7e0cc40378d2501aa0da40908bb91d2a1414383836186c207d40f580c486c30d842af4c099812137c2708c0e981330242718c20977304ac06a8a630a0a349469f83310242034c0378bb907f60fd408b8b50977304ac04a4b5196a204f40978f4496a3402c0988f3494c70ad4a3f4a0d8256298c6904a0396a2138c5af451197721444506850f140529be8e780a08a2314442898a6e9a7f0ad4037836299034a8c1104c3d87620f4261cc33102d106be19781af2a1130de02f840f29b930d63a98b1886c3559c1b04c338f06446a618c5eb13fd2fee1f0955c97e746e428d4bbd8a2a5052578caf50e8e2bc25dcca7b14d614545024aeb8d421a8c3c44ae995d22bcc26e8aea976f0fbc1bf8b149753152c6b94b6f824e0f9467f4b6d86f2161a50cca192ad616cc2df8b6696d32c5c9c98ac296cb1804683932496c32ea42da8b3c96930e448be83db07be44e258ac42f0db219a255bc379150b17d42c34a7f8d460ccca844a2586f6169a50ec32f0d4a06c4a844a19aad630f42db8b6e9143290c0ee8a2490f321e45858bfa8ca30cc405643a59ab6275a1b0c12f1d410d660fa8ecc85f707dc2af42e9956e16ec57841d783ae2d22037c2b5220e195432880cf01a6520415b8a971a4a035412b83612a120d64199806f05d2169c2d2837b258e291c1d29387072a090431b808d1a7e555c64088a085d334a412082fb14322edc5868c33186a30dc17487470bcd286650c8a7e85f70bec2f38a850b622872542ca850b762dac3a38b6c83af075c2d785bd0b722da20ebc1d70b6616dc5b241d796c216fc619406f856a441c32a82b7152e08f411d81d700de01e458a8b4197e630c42d98c38962b21e452c8b0b8b7230f2037c2b503ae01bc2d3837b258e291a56fc12d1e290d8615a91070caa194406780cb01a6520415b8a971a4a035412b829106c2068c3f08d290482023456f8d3f05f6228256fcd290c764f8a562cb150b622b1217dcadf05d60bec55a85bb15c52b7e56f82e9158e16ec58e4adf977a16c45a048a191420bec1748bb8943316d450c48a196220bac56f47e1835a2c2a1b0c29107c60f741f483eb0a12049c6c8823d047608bc85b88a10bf618b41b087e112c223d41748d3e8fc30dec3f091c911593646011801d1b2206d411b8d289b230dec14885a31b2218e49f14d9187d60f742fd809513ae356c4b089cb1ac30bac69f4d5b8b7624a2692c2b5065a34948834d2998ae42b461c4c97856a095c1bd805d148d2c2e0d98a4694c7138c2708a629607154c3c44afd996e02cc65e4aab9556329c09e8c96955704ec09c8d6085a70cb41694aa995522aac57e851516152aae289851116052aa65558aa90a1e2ac2052c059042e0292693c059148d349632982d29a4734844fb84dd13e934864ff8a6909be29e2634c48b21ca11e2523c0d32665068e0d381a28f531b1444f82130e5115860578a46884f523c1c840c58ac23f046348fbf0f52109c0629574884f31a47df85611f821ea428d83b3084e3f140628d210ac23f042008c691f7e109c7e28d2300624e2c2af8d9123360282634c561084e3f141f891f7203e109c8be8fc48ac3109c7e2856124023efa2b0cc691c760f342b04c69818a109c7e2851b078631a4690d0e71d7515860628560884f109c28d4cfd8c420882361c5e107dd109e3618e3b084e3efc1e08f6728c6205441a8d2924b91b0e2138fbf0782045c0628c69260e3aea213c42707ea48b42138d2102c9109e75d813b084e38ec88c861f878e09a2213ccfd018b109c361851b1a4a3efc30f8fc5084e4dd43d988331a520312692c61f1f8a146c2a48d251f82100469383bb0839349e213861f1f8a02bc6938eba9a4b109c1e58da9084e146c20180af1d76187c7e28d251a4f20cc3d99311005e3d9a692c51b0c3e)))) (q (q (ReplayFast.packedGroup 6 0x41c184850501a6128417e82b502422bb41ed83df0a5e2be4501917f0d96144453f84d90346091a501c06f06120c2c06a850515ba069c037830914052be65868fad108e07c484b4aed86161a445c786a104ae2d94574c39106d92b765af8c211d612b3e199873e835f095c037830b034e1a443508b8f01aa032c246889b01a60ad40d74aad908e280e29a836c8d9702dc9f38878835f0cbc0d786ca91370de41bf83dd16ca163a2acc4a1091a4f9c083806f0612156243cc691171e1a84185835f06aa08d411d911d2a12016405681b507b6330c0c5938888c7095c037830b05fa0c240d3869109420354231478595ba0774567457f9f5207bc77e4559816e14d453440a580b20cc424686a1141a029461c84d9082a14b41f48b0488c712345c786a105b60eb45778af9160e2c645708aff0cee0944360869f084a44dc41e8841108a1e8c44d94890ab21bc45568abd0bca30e48e9850d16260e6c23144d986661db41b543ad95f22c1c26e8b1885d3176459c41a781aa01bc2bf83ad034e0d7c11d824122364e1a0d3c2e900de0c2406984d9012a15fc5db80cb075a0c2c15a81a709be1e142de8a028f0b01cc4fd81d089bf137c57441a780de0c2406984d9012a0f7c1ed83ad10f2069c15a8a81187a0dac3c2810703aa4e1a174c06f0612034c5db83ad072a0c2c1748aed020e121c9f38a6895030cc4199835704e529a6698939694cb0f7c1ed8331066614da4fcc23b104513662bf8bb7075a01bc0d3830906160ad461984d905d2127c9f68b1c89b3034c1d6839509b2069c5b781a709b231f22bfcbb7075a034c1ca806f019613640d3830905fa0c2c15a8257011a27e42bf8a0d14ca29a49e485eb02623a82532ce971dca04c461849f980de0c245db830b13f229942718a8095db2bb45f084e317ed15fe65b8c910afe326a5dbc3ad01a60e5403784d910f20c245f28bb7011a303c7704a0d824235c48f083e507d22832607cef7020e38241e18a56976f041c6078be500de136443c81a719be3ac4704803318562edc7614c2b86be3c1c77b854d07861a4a607c3ad01a60e5426c8879034e3b8482a80b11f1a07f47e94be5875a034c1ca806f09b221e40d3830917ca303c5f6cc2b20a92f967818ee10afe3ac25efc1eb1925137e5ef84e309be2fb25efcbe509c22f7a5cccb991fd9315e01a808c987b1e1c3224c2b8af23e3260ccc2b09be3062619c0730476075258ed3870f0e2c725d4c82f016d136661984d9075a069c03783091752351c043823b15ed2ea609d8ba8986701bc1848ba909b20eb409d89f313f216e44fe4ba983ee21e40d3954e89b301bc1858309093e136450280d310f2069caa78209175113660378c33020e1362619c35f22352d5ea84835722352c561f283e716290eb6250806f06120c2c24e83ad140a2d5a5b7cc7f1dc9029614c8b6f148602925abc0d3075a2ea4037830910f2069c0468b57184307c47814a4382d210545214ba980de0c240468879034e3ebc0fb8eb0875b0eb4069849d00ea2ea4037835510f208ec1208c332a12069c61081f11a5201bc43c81a706122d7c781809507ba1f82619c6a51a5130867d781f701623ac25d4c06f048208ec1aa835f034e0c2418582e91406064c5d48535012a0f7461095091a2e15dc67c4c218fc234a25d4c06f06160c241748a030326069c1a080f7175254246108c330a963ef2619c5eb13b231043f08c56984330846b990fc98433c4475a86e1184d2ea668f8c5b175232421d6c49d034e01bc184830b056a0eb4610807501a630cc1748c3d03a2280c0c994010a6a337c0f58f90987b01d42458c3d016d30ce0378c21075a21e40d38c32987b01d429a809507b60f743f08059187930ce1848bb70a6a337c0f59054984301bc1858309093a28141d68879034e034c0468bb6875b034c037830b093a21e40d38309056a0eb46108061019630cc0f88ff498670ba40c98a0303a227ec04a8c92875b12741d980f71ede3db41d68f6f1866389a610c117093a308471e8fd3186701d45024c21a80e45e46ff82091c8d0eb60308a0505d202dc66f8535012a3da41d6819327d1302608b8fd696bf2ae45abc2092a9d2ae60fb8fae85d330241744a0396ae280c27084dd15712d5e5ab8b5f09be2b1a5dbcc991e0607f47584abd9ae20b3c92c4a0394062af25c8c06f04de032c06982fd0616095c3529509035a2d046c986d922c61f825a0c3e9004929a65348a810706297a58ec36b0c8a0a440e9938690f3041c43c4af783d2324a504c1a32a120d540e9487980de29140d382b504ae127424f855510f22824037830b0612291424987e5056a127417e849f0a9e095c06584870aaa21e41aa826f17f62bdc14c81d7270e1f845f883dd07d22eda57bd5090d4a075a43cc82306aa08f485b88789047208c1b54a4580de0c2418580d50a0928263229386834f041c0d349f793ee2822139d1710aad069e0378b1d0616211c0d385fd06620d5c19782730c85069e037830b0bfa30cc0d382b501aa034c531950915ee1a9c52284a2963b03540698a6300de069c18585fd06aa08f4a848c330d4a075c522ccf107a1069e069806f01aa0c2c5c885fd1866069c5848a63020e1f840eb83d10916017c1d84a43853233fa51ec40319c9283602c8b04941737fc0e18ea6940b283469149f7940a) (ReplayFast.packedGroup 6 0x2ba2087c2b500a6095c03781a703a2208c1aa90b7045e034c18489f9011a121c17e849d021e05fc05584930a721a441a080f714fe5424315865b0b1e0e448be8b4907b6055c1d48afd02420e9a0bfcdc90ab2155a055c2b503a2014c087806f05fa0c2c6838d7100de0c2c1848493056a0744029810f0a22341c66180cb01a6211c24e8539068203dc12b80ab07c227ec1f98a810aae29fca84836b216e121c08392170c5214dc0ab83a7024232f42e9827282430ba4090817f06ae1f4c3e381e1241502ae037830b0612124c15a81a703a2014c08785111a0e330c06580d3108e30cc24e8539068203dc1c88601267e2a042ab85c9064640ec1b58107242e542411780ab02ae137c13942e982760ba41ab44df82420d5c17483a79bd6003c6d5435799d2003c66b42e982fe1f4c3e887b3233a4c4c44a8c7284e7329c6448c9f193628b4651412193ca329c0988c88821f08f48a9405383a201bc18482fd056a095c13980d30196141424e8121056a01bc18583090926074413980d3074e211c17e81a70bee0ba426f83570d220e44029858d06d60cc414891730bde0b342b1810f0fca1b12087c1af0b7e16d409d8b611656043c34b405381a609cc0d383a70bee124c1c88505056a01bc18481d1059a144c17484df0d22095c1aa80530b1a54242b18567036a017453485b514b11416249827301a6069c1d385f70d22196c3b943a781a601bc18482b503a209cc289808d01960e9c1ab82fd04ae141409088048a0b0ad424e827303a20a5414c850506d515662668d70874f069c24e917d06d90ba643c8273893a034c0e88493014a069c34882b51132224c1b58331066615642b182730b1e121c5a44273834e0ad40e8806f06161a4405284931132224c1b5832f0ab2158c19983310522032c069825704e60ba4675860116ca16ac1d38d9291331a9450c489380de032c12b830b034e1a442498355090e542444d889884e701bc1858d0719860c240d38493112607441ee827314fe22663f0855891272fec8be93ef06d921e60e8806f06120bf415a82cd01a6144c50881dd141d201656e813b02623a440f88ea08a0b01bc1aa80d306120ad40e88513011a0d5c0d386912a12196c282858d252a2bf409d8adc8d2f3a4434b81e506aa3a4a26fc493034e1a4426f856301a6523c3b9cabb0b19137e24e84df03a20294037830905fa0ad40698a190a262282029c3550482014a289c241020e0dac05b84872636144c04a41218242283419886cb84820daa362c6330c8515660528a188a2729942ab451197f64fba282c6370b11137e15a81d1084e0b340528a8a86af02940378309056a074426f82cd06ad137e037830909be2acc282849d159914160378309014a16fc56944df83a20294037830905fa0c2c15a84df13da27f42df849d13e5137e24e84df06d60ccc28882250a09144627285110a262b1c3a38ac88a27144c2df8af089bf127412084de8a2716fc579451183ba2b8a282c1dd1569137e58b8ac30b7e2bba213c32f046a0daa166c32f046e0daa0e8c2cd03a21e1c24980a500de0c2c2138c4109c6304a213c2cd03a21e1c037849305fa0c2c2138a1d09be138c608849d0b662f8a26fc787187e12742d98c02884f109c2718463970e07745e04427970207745d742cd8f0e01bc18482fd15c20b340ee8ad0859b01bc184835f0f0e029458b8a1d27262b0c0d28b0083a31e1c037830905fa0b3457082cd03a21e1c052806f061207745688357943a2da2166c06f0e8a0b6c21384df0a2219dc1ab86c12916226444988871002227c16687730f0e1d14052806f05b6141459a8463188514163a2850486af109c3b9878700de0d5c05282fd0a261a94a8481b31721144e5dd8bbe8a231e1c03782fd06162f043c387450a22200444f851300de0c2c3b987871889144e037830b05b61b14166934b28da04342868c39166d144626f84270f0e01bc3a280a50616220c5528c408a0b0ab435744df8f0e01bc249830b182a1e1c249806f05fa2ebc213878709260294609806f0e8a0b6c156866d0a26522a213c1d10f0e124c2138b5483a301bc1af8309056a034c065855503a201cc26f41d183a227ec04a81ae884f01bc17e830b05b6109a26fcc57035d118e9a5946d021a143461c44278ee61e1c3a28553167e109c086810f18722c7a213cb7326961b14402889d26922dc2123c4270b19029624f80a4835f2c3c0c5c1e903de3dba052c06f0616035412b81a70d221a845c780cb091a226c0528567148e01645ab40a5856a062c26c806f061603540d78309091a041c06580d3034e128434886a105fa095c58a80a52a120cc405586cb0347211c29a858e814b062c037830b061203540d384a1014a137c12b86910d422e3c065848d1136034c15a80590ab22c120c5c1a7094212349f3806f0616118c06a80a5035e095c34886a1171e032c44d80d305fa0d7c1aa945d2a12091c02c88790162291c04e818b157a30e41078669099614b439c813b02623a8c0078e98814b118c12b806f0616069c34886a1171e0354065848d11360c2428280d309420bf415a81a3066254249f380a500b20274523818b157a30e41078669099614b426c8739016214440078d5d1e0914464bc8eec80d301a477041a3835e118c12b806f0616069c34886a1171e0354065848d1136)) (q (ReplayFast.packedGroup 6 0x2f2c19893fd06d60b6c8a082a114c915763428be703621a04603868717361a0c5fc829f05de19f20d8c0eb091a2fa42128681180e127c5f784dd0d661a0c5fc8687173619ac32c86a10fe61e7c420889d290e10dc57a85ef0aba2dfc0d8833b17fe16c45a745ef8d621a1c5cd8681180e0cc419b8bcb175a29fc375455d8d621a0c5fc868717361a04603855d17960bbc53f85770ddd15769fe82ff14f101be5408b7f0d0e2e6c127868317f2301c33b8a9d054645043f687f30f3e2114420889d00de101c2428bef09ba504c2f785770de1101e54e86770862264c5f484a50d3e1094073876508ce44dc29c855d080e066e2578171a4ca1472037c8450d0e2e6c151824f0caa28440b88bff17de12145f4869f10fe01bc1cc819b0b4d2abe07280e9153a12345f44a81865e0af431586550d062a045a78aa5845e0daa540cbf90b6230149ac8bfe94ff0b0c24f910d17de1d5c603430782360cdc1834a7b8f06301253cc1dd175929965a7823b14c12966a2e85fc948f1a0c5c74705879e1c12339c6730e9a44ac8a04a458d0a18aa521c69f04fe212c23446178f9a185a51bd2a1015928ce1519474945b4304a3a4a118d3a284250ec6530c5528460d0806e941f221c94541b18d4a06c414d4a0d8c5206c43174a03978e300c1708baa93ff0fcc1c8456b8ad6169c1bf802490fb2f7c57b887c8677069419d45118a223872224c71308911446095956d027227fc70b4449a7de112428849ff940638644ff80310782283470a81fb1c25283638983f728d652cca568e2494131c4c502cce710664e42501cc5518a636644ffce230412384a4fec571031127ee6128c270eaa2f3a4fcc3cd0b3e27a24fbc6a70d4a0ea24facc6f04f127ce673883293e330b4617875517a525e63a984dd0dd517e62f985f907dd229e3898510914300fc1f88459173d226e97d8bb49133208c30048938dea1c048b148798b7625f2411c6fd0e1e458a402c3d70bd91fee1e392a88fcb10041de925c8fc3051c29a464f81da31a22aec6750d7a157432747d990a21fe499384e68fa702c43e980571c511f4e28d91c307ea3de41e1851b0f4e3dfc3e9840508023e145448f7a8fa70fec2af85cd07ea3de41b8925d106648549be84b50142528c78a47a78162439a3c2c53b095e4fe23b9c3bb0f4d1cf60fe80c48ddb079c2af46c585e6139a224c3ed250211222a8c5511ad51a5e538816880bf017c2d090e48cb746d420d464b8bb218dc9f746478a8e108a270c4130c6a467a17cc4e105f214ba315c2bd22851826338842510bd0cee19d939e8bef109421e45ef8c8e192c21d45e1861236e22c7c51506562ef4a3b884b114d03f607380fc8acf039c21284670ab3445c07e4307860e4052297c67722821fcc3cf8841113a10ec32586ec8a2735bc89f86008a0b0f1c99a44df880a40ba231c43115ad10260a9871318d50eb604292f719410e9e0428d0086bf0d7c0428d0103de07b465088470a350d7e51b808503e23402191c3c913dd0ba61b984090ff50ad6014951084e714fc949424791a2069e3a788cc8347231c0bfc5ad1199034e2d989c8814b14ac19f80f30e7e198423c406f864e03943fb40598b0a1822029c06f0612069c083827300a62ab405b4053814a0164037835f05d2014c065c1ef1f65014e0378273014a016411a835f00a60c2417e80cb0f0a152469e40cb82760162052c05904e608d4120806f06aa0ba402980a506120c2c065824713ca05fa065c6a50d4618ac592813b19e20e9a02cc273048201bc1af80d505d2014c05281a70d220c2418580590cb61a8c0d18ca71982152c06583ac80b301bc06981a706120c8c02c40cb86ae30642718c0c80b301bc1aa827304ae0c2c18481a70d22014c06a80cb048e08d412083ad2a120ba44028d07198601640568c39041e49cc931860107ba28cc5234247aa12069c348806f05fa095c6b88abd07d2159c693418382623a92065c06f01a60d7c174830901963c1c7d9917f03e2427a065c06f034e09cc069823504820ba402980a506120bf418582b501961d4c23140cb80de014c1748273020e034c12081a7048e0c2c17e8309014a0ad42b8834101ee097c1ab80cb02ae02c47048eb1030600ac0c387d30fb240e2123c30906160f6c661809515b9032e03783552a1209cc11a824106be03540698053034e1a44184830b0196122c26f820f0a0a1cf432f82468a0b095c39c91a922c61f8431644df80de0d54a84827304820d7c184948d159e178486a8661192e11e2065c0cb01aa1a4412b889b0fc2137c1f686d10c5a1cf226fc42f0a5e52348d4862c86af309c3a38c28856b08d415a83238a6a45fc1b642b59dee15345d981dd170909ce1748053014a01bc18482fd06160ad412b80d301aa032c046832306be0d545028357141a54241398a431d3a27dc78343578d4637c46e3854d14ee29e43a38a7a84e7095c15a806f05fa0c24052805305d2034c06580d5141a279418482fd06160b6c13988ad14110c8e037830901a6023406a82e900a60c2c50281ae84e709cc58889fe85d3014c5224273940a27d44f689ff155e27f44f8948b28e62a920e8c1eb03ee3af20e6c37906fe16320bfcb07186a2c5a090c5ef18cd043e36c916280a7041c02940ab852207341b540538156069c02980cb01a61274249810f13f6) (q (ReplayFast.packedGroup 6 0x1d406f49218b26060c1bc837b125a24ac57e891f0e8e1d4c2d986ad125e248c57a83330e7e14841e880751242018421e88d4964b16d42db898e95d307744b3464d86f20dec03b83d085b319641bc837b05b23e240f28fce85b319640ea8ae928ba17d42c9818307d60f741bc801707c60b643268633190e2c3c0488077162a16cc1dd8b350a352c3e5a68ecd1d7a07e4755464d83aa451432683bb15da01dc46788cd0eaa22ea16cc37906fe163434880f10cb20754574945d0bea164c0c182d90c9a0eec5878077131e26443aa86f112d92c3e0c188cf119a1d5437888ba8c9b0de47e881e51f150b660ea83eb06f200741f18633034a08cc10f82b906220b643268c8100ee2c5458783bb03ca3f4258ac98f13221d1c4ca4ae98cb2190a498c67d12612b561bc837b1fb216647e74659803a0f8c50f8ad5164a287c58a85f50cb22ba40c18b17165e2cac57e4b3786fe0df459c896912fe0bb43a78953166e278259cc37f06fa0bdc17987471282255c4c08b378d224422595cb2b0b6a2cd257ecafd12592cd64ee82f312f92b8657088b0965f00741f18241046e02a2595c37906f6401c2cc9010964b287c58a85f506f60dfc32c85a3164a060ca2e823d15f12c964e9818306f2005c00e837b124e2c5c4e88af90b7e1d4c120898b136e0f4424e807a962f0dfc1bc86830b192c5600b8ae906f60dfc32c85a3143e2c5458b9301003a0f8c51f89c506f2249c0c980711d552c5e4e2837906f608fc49385bd032601c44c58eab25aa0f4258aca1f162e2ba458a4b1f87a22c76250807a963316b44c74b1786f2005c1bd92d526020f44534823f131216c448e4b1586f201c4559cab31d992c4e0ee89389623275c4e78aff8b6a24a232ccaff07c60fac31b938f050219643598b0587ba0dfc1bc837d0b1a49c232cc3eb07ba44348a186830bf50a06140865922852bfe1f1863715fe164c1f591f895ff2ba41bc8a2f07c60fac31b938f03060dfc1bd89cf22b2169c1d28285052228344e38aff06ce2a9257fc3eb07ba0dfc1f191d70d8e44c2574c3eb06f20f8c5748aff1b3618dc9c74aff86f20dec0078d8095d300741f18ae915aa2bfa57ccaf913a52bfe1bc837b160a29a496a837906f62c3c0f78afe961f0de41bd8f8b07763e22582c3eb07ba2ba41af88230c060de41bf858d0d060dec31b85a315ea2c0602b83d095ff3b741dd8ede95fb246c3aa892a95f327443aa897695ef27742da892c95eb2474579c98f15e316d44c54aef94d22bb64b6898f0eaa2642574c379145e2262571c9db13ae1d3c4bd4ab383da3aaa500c3eb07d20af45008366954b27644eb875512f529e64dd89d90ea6275a167c9490ea225520c1c37915660b3c774818306f62a942f3813914f12a961bc82cf03062acc1bd8aa514f329e482842cf83062acc5718e11059e2c8477f4ae395c62ba4576837b030639cc4c64ae995da0dec0c18e7315d20b3c1bf8aef0c6e168c4c58599212a2c847474aefa1262c847464ae983ee2ba2576c37906f6060c1e84ae9956651f2167cab306f63bd416781f720fd0b3e1bd8ab31dea2b8c1bd818306f2411c7398ab31dea00c46e08dbf07d60f741bf83e3059e475c83a931104d241ba0c1c37b03062acc5748ef4859f0dec5598ef506f2411c01883eb07ba180ca35857121024b1483741838306179c02b81e709c9060e5768ab3010a0fac1ee837915de3ba466083b515e23c1c2a4936710660b3c42888131d4a060c25a84e7105e1b6c30185711d7200cc1c44af180423382577c02119c22bb45778271080202146f882cf1b5a3d92577caed08020de40108aa519c24164577802f1f292bbea5e808895db2acc77f8ae980ae2b8e0f484e4859f005c010810702860b3c93c916295c316d44664add87d20f8c97f4aa586f22acc7748d9f1b3a0f7409d812d15ba41647a69163154a116c6bb4add86f22acc77483eb07ba0f8c095812d23463d3256bd15912352b4e0d485aa95a302c49804ab58b62262a559cab3156a1392566c4830a6d2b2616f82e312812ad61ee801725b12ace5598223156a1912563c3dd002e024255dc3dd002e025255ac84703ce179a559cab5108e2aca55ac223022e0de40f590629567088c2f38369068e25ea44cc3eb07ba2262557c37906f629a468c4aa586fe0de41be8d9d1b3e1bfa361c41509961b0a02cc3f300b1222e07382af11161aba54ec28722d12a061f8844b27b929fe2a3955a8223100c0884a7b941a44543144a799dd239a4447904694cb1a842514a118bce07fc27249938a9621521c9c89b07e60e4a0c1c1831e0d0cee87e8dfc857f0afc19d489d8d8e1a043b0871684fb143c44f884528ee09f49cd483f89fa48aa378c2b9047a45ca377c7470d764d22375c6830b0d19f649d8755127117be266841518b103ae075833f0a4a05a48898dc90aad10f621280fd107e10f22aec66d0ea61aba297c06f14f618aa203c32f15490bbe3bc862a8363046c16c406f8d0e2e6c3428be70d02301c35886b303620bbc5e5806f05b60b9c5d6832d06cd0bbe3438b9b03622a74151868517ce093c3418bf90d02301c0b782ef263a1fb43f9879f108a2104203848517de13743ab852e83631a145f381b1165e1a04603849f17de13742468be90cd62abc9dc41b18d621acc3438b9b0d0a2f9c33581b10aba) (ReplayFast.packedGroup 6 0xde447548fb861e17ac4bf48eb8a1223a62f5834e816b033405a831511d225fc037871b061e25041ee8379002e32944f889750122065c38a48e9862a01bc0c1837906da25d45f686e1069e25ea284c31512f502d606685090169234e1cd89ce8a13060c037837911d6234c37589c711d217ac284894e91d7060c36d831500de0de455288d3869e1b840f88f8c816b033447580b48e2b0de438a8f90816b234c0c189dd0e9e27840378379062a2a941a7893b137e0f7400b86410cfa089c4f880910aae149448888ef047e02d449688f5169a05bc576849d11c923d61bf83790322064c4a99255139523be0f88f688c8301bc1ee8379002e18844f8809104721902476c5af13a51bae1bf83790dd5234e066806f06fe0de447486eb11a523a61bc88e9056d234e47689cb00de0de44a9819711a63e42476c0cd11d701bc1bc871b11d305344f848d387ba0de400b89f1032e024438ac1eb01623da2284c379032e3e42279c37f16d9033618a806f030623b427980cd11f214243ab875111f623f434086c70e29142606688f90a12446c475450991e6005c010825f01b2033424f88f8819b13cc18a88ed0306008c00b801d00421d543ac874f11f623cc47e88f7019a1b1c8a688e911ea05bc469849d0b7223ba279c31511da060c00e83e30a1213cc47c87590e9e23cc47e88f717fa033405644f3862a23b4284806f03060dfc1be86a109e623cc3a888fd16df0d7c37f889c89e70c544768509002e0084279849f01b514260c183e907ba141c47d85090eaa124447c4b6993ae276c3a389d896cb1d344eb41d183a251047eb49f1871627c25afc3eb07c60cbcaa146518282050c0a2836728ce0cb46b1431580de0de4328834f062a2b1c1c54a838a4a444a533c0170042036424980e093e32a0c772491986fe0dec4f8491595c22322328c31511950d66341862a862b0c549ff831500de19441bc837b06b202d41e88a6913190d6653381f706b119461b4831580de00741f18315061a0bfc184891512320ae4328491980de2d5448c864516bd2d8649689910b7a272a48cc379069e3f5c7c881bf125124561bc8241047608d45aa8b5f1f22252c48c81dd12292d7e4e385eb13b10c56037801700420c54120823b16aa0e9488d862b0d0a03821d2c3a5138d2d561bc836c862b00741f1831516aa2d5c328c36b084e19425abc37f06f60a1415c85a716212d560378644862b446c15e910d062a0cb41b54b4f969e2d544e18747137d2d563a6875313c12d3e4ee89df0e9226f25a6c37906f63e247c583bd1c552cde00b802101bd2cbe1bf837b0c3a42ba4a5c1910326252a57dcafb13c21d444df4afb8eae1d2c4e1493b8eae1d644ee41a3834627743ac89be8d5b277c3a589dc8cb30cfc87f443d8306068c3aa874b2786277a1b2c929057225ea0d1c7550eae26f2037c65906fe0dec0d18a1f00de10f42fa893b06ca1ab42dd85b915af262c8ac891c92770dfc1bc837b13a227242d191590c3a24ac49c8193044a3da2356ca1f087a0d7c0d1865906fe0dec1b285bb0d5a1a8c411893b13e318642d1493b87ba0de400b892703aa2c3c03b80908d5b0d7c0c186ad0e9e181449d892713e22bec32149f1857208ca49dc37f06f61a942d38823050a43a2356c37f06f627548ac892e8c0b0dfc1bd8ad712ed0d962fa835f03060dfc1bd89c50d4a168c2d3861910460a1414889cd06ca1d3c4ba443d80de287c0d1865903060dfc1bd893b087a168c2d386190c0a1ab42dd89cb0e8e2732356c291050a060c4ee89df0e960dac4be46ab8b7a16fc4e44605943e0dec1bf8659034601bc49d843d0b4618642d381830c0a27744ef874b0d5625f2302c37b06fe19640d18a1f00de24ec21e85a30c3a169c14882970c32060c1bc85bf162a0f443558931044a3f440ee8b371f7e1ab429c848f06f20dec7e78401003a0f8c211883310621ecc40e83a1000202b43028e5b1d7a4c447e946ad97a227c44f0875713011aae148916e887b060c1bc837b13a2274c35686ab0b7e1d4c4c589b7093a0f44247848311be01844ce843d135524ee0378a1f034619640c1893b13a22be44e989270e8e0ae48b989d492770dfc1bd893b0b45291e1bf837b138a4564492493b86fe0dec8ac8619125624b43a3892e80df287c32c818306fe0dec52385a322b2169c9ac8619223a0a14148910d228601bc1b5897f123625d44c085bd0e9225b424d897280df446c0c18379165e01bc4e5893b04523da40ca895280df060c3ab874b1386273424d85bd00dd2cbe496874b125d291e88d86a106be068c1bc894d148e45243408823124e0bbc0c88b2f12ed291e0d189d3143e0fac1ee8b4d12ee291c3014b4da236060c00b80210eae44444db4b4987d60f743004aff95fe275a59fc5b11251068e0d18a1e92431a8c363916285b325f42d689748347196449081d505b22cfc069807703452c661f583e30de20ae4166863281a72c640698988963316bc58c4b3f92420b641f583dd2412180a59cc9830b5e266a59ac2a30879248616c835f0cb20de45848921124a16b449586a1223644344118917057a065c48d8b2f85da3de2490c3790b6216d44e4911b221a252c15e819112ea08ac7b442d985b22c5c57082d9162e17d41bf8379002e00841bd858d01e219ac348868f12422c94595c3d115eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c1b58a9d0662014c487816b11c5169e12088cc8ab70ac419682fd06cd0c761f583e9052a0cb408742cf814a25fc0c180e10e422da418e82cf0ab50c7618e89d301c22bda2adc0a512fe060c070872116d20ae411e81d2863b0384052897f03061c845b4837f06f6169c167c8cf05220a1436542678922095c18e419580c60e6c2b340e1802e008407084a1092a446c06f40e1962e06540708990832b2c5c1af81950e42060c3a48267136a124418e849f09222cda133c6bb03061d2434d806f0cea0b3c250849b092a236c244911b1332269c1338948859f060c3a48195059e156c2de8a45133116f6248837f06f616f448f91590b5e26722adc9870922260a167c6bb03061d2434d806f07060b3c4c3431d8d420fac1f480170042127c34391630db20cb49a380da859f01bc1c18675093e446c24288d712862614133c425044f093c2be8573273a099a0cac721014a01bc0c182cf092225bc58b849b12ea0e0c4b640a580de060c1a080a50e421d2c16781950936124458b899101d7268c1c189ca814b029407589dd03060d041138aed063a16fc57e4509954a067c0ce8af9165e24c218ec9dd03062bb41bf837b22b20c562d98af8844f029407589dd03060d0455289e112322be42da8afd0c9a233a075cb17014a272c03780eb137e126c4c883830922268a075c0a501c22644250817b11c903864e5806f07660e0c4d186850d6e2d82052c1830eae038407580a5062a2bec1138cab0ca61adc33e4315814a0384075806f09222c5c284849b165e0a7c242833d0c4232ac9e187410ca61ae4369850d093e1adc2ad8315063a1a5448f899d11b2265c320895a8d2b0e0c49289c511ba26a44b08641854e067c073839b04a2290a2adc91d1306262446b898512b2262c153819f0cee039c34f842504a20c642ad4509962e01bc24986408637446c4a740a581c203ac0378509014a124418d869509362c5c14f469580de4f0c24d8b170d2a263448e89890c322ad234ac4930c321a541c186ad924a16dc4e246959672267218dc06f28ba126c14f84f50ca61ada14fc995139a0e0c4d240a583061d5c037837f06f62bec49a80a50636269c34f869528ba446c35b9159136a252434289b7049e0a7c4cc81a10706261c25088db01ce507234ac183044e2bec33ec67d162e26d233ec923123216c44db464189362632284c01d07c602b221ec37906f629a218ac90b0706241a0d1c37f06f62b5a075c1830eaa0d0400e83e311f22a940ca80eb0346259c3698cab0159068e0c1875503060c540d1818306822a9446682390c85068e1a081a2862b06541a08aa50c42068e0ee893081d7060c0ca81a306822a9419f843d0a4a2fc43108af91262068419f852503061d54541896705c2094421e862116f20dec0528bf1183a26bc18a80eb03061d544d086770342094447182a901ce1e8489d913709aa155a18ac0d101ae238c54c895101ce28b2070c12b002e008407083152236520a18ac31501c113d619f949e81c304ac0c18341002e008407080db2236068c1bc837b020e1274577431583061d5418a81a28927271c1c1899e862b124c0ba88e2859f2bec4c0897f0e9225ca140c2cf12f5089e4ec87571375049e14091d482470fa401081271506048a0cac6ad0eaa1d3c4f040b58d461b1c1af916280df02d4037812b07ba0de400b809513e103361bf837924a902d605a80cd032a089c0a882b6844f065428480b5019a0c54037818307ba0de400b84f50eaa1d3c34a8aa513c20d3c320867d044e27c447793bf01220524454823f12d224b447a8d448d2b060c27b830f0dc513d60ca8509016a033403781830d2a13d427b86e38d1a44bc140469586f2054c4f844f5830601bc1bc8315154a0d3c4ee86e303e23de20cac31500de060c1bc8717032a1bfc552834f09ea17ac4ee44f5832a1c5c2b886ff019a02d40c18509034613d434a831506fe0df43aa874f12a62784884896905ba0c441bc81971ef121e64dd875913ad1bfe0c18509032a033405a84f705021a8c38b837f06fa0d7c37f88790eb225440cb837906963de243cc9bd10f216ec491487986fe0dec8ac85ad136d0a0614089c30e9e26f2140c7590ea2277a0cac509016a0334037818310f213dc34081950502227435b89230ea224ba167c9db0ea226ea140c6a1016a0dfc1be82810dfd065643c80cd016a13dc38b85710a1201bc0c18379032a252c67b41958d021a841bf837906fa1bfc8b1889d0d9a0b3c0ca8f7905ba257c3a8896a90f31c5c2b8887911d22d84474899106fe0dec8ac88ec91d302d41f483dd092a126c28048798e2e19d428481830eae02d426a80cd10f2253c4dd848509ea26b44cf8425086e210c3cf931d093e238243cc71700de0de447447178a1202d4066806f0306005c010871710f21bac4e58757136a13d4887487986f20db44e5875513911c5e1bf837909ee1c5ca7e89b50eb2272238bc37f06fa1a8437589b50ea22dbc4e6450980de0de41b6831506fe0dec4ba850911d625fc38b891b22b2482416c89768e2f0c544ba88eb12fe01bc1bc8509069e0d7c05a80cd06fe0df438b88fb0dfe252c67c4717862a21e41bc831511d625fc06680b509ee25cc4888941032a3de403786810e2e1b34564895692230c5403781830d1a0adc38b897d0d8e1d344c048eb80de) (ReplayFast.packedGroup 6 0x10ea03cc07907a1124e46488bd08db16cc466443b917651840bd88aa880f1dc446843df814a0df41bd80f308f2154c90640a5814a02a44bf40e1815203844f043d387a6232c00e83e3147d0f4e1e988cd06cb2abc00b801d06c90f4e46780a911961aa41bf837b0c72168c48a4365963a01fa170c31905c20d4a0cac4c303290d861f69322863b0ccc18e427d8e9209f2193c2a3228102ae14280aa864b0904a004321877e1bca18dc0571aa50c562d78b0a86130bcc5c542ef80620e22173c74906c10b3e20789f8859b0af426c42b18a9e4542150c03b23f50a2e3bf8d4884ff1a04177405f881e017a133c333297102a636d80a884cb0f4c258426389862a52112c3df18990656330846c82d710144154123827a370a087c37f06f64562074c8cf015303a40c1810f015229e40b58241024505ae0748183021e02a453c8b4f0de245cc1588285066633f40ca861902d624ac49c8951137a08940c8854d1ed906560c1810f01522d3c53c80e9066645cc1428cfd0de20dfc1bd83390b5609940b5c753124616d44db41238046005c00e8021119a1d4ca3040a9815212740ca80e901c2048c13188e705420da413382ff02d5099e07080e904c60654150806f12d6099c19782cc84cf077449e416b82d623f2132cb1312cd098e07480a9032a09fc8b982b1044f123c59b4123815206540748379002e00741bd8263059e1bc4113812306d2099417f814b04ce0a2a167c2630152065407480e100de244c1508369022e058ca9a855684c7065407480e100de098c489833105420b3608b80e101d20dac15c892f050a043c4ef83eb07ba0dec30191150b6a2752150c24111a1098e054819501d20de400b801d06f61bc4113833304c62a741328ccf051723fc0ee890084ff1bc41bc8017003a0dec113c241223d065605480e901c200744ed83330906065434c89ad04fe088c113894f0ab64d1c4b288f704a2127447082af01ce05ac48693c30c0e29b410d823b126e24a40ce8320844f02a4113849d11c1089e0ca80a9030603844ed8483135a1a8c037835f01d20ccc145836711320b6c336869906fe0de40738a330fda1fcc4228841091e267c21287650876143436e8acf044e194c2c389c68517043c5ab80e884ff03a4070810f13b60ccc5ab836a832b043c4eb40a9821e06544eb8195131a02a42df8928815303a4052898d051609fc00e83e30476101c054428b81d203844ed8333014a0dac13fc5bf06c9065608780e901c2060c1bf837b032a1bc48ac89df162a16cc4ea4195821e065448c827f125624742d9892684ff246457989190b7e16dc4e842678a4a155a132d173050a0ccc67e4195821e03840c189df162a16fc497410f81d2038403782bd021e12440ca8b1709360a7c8b9824103250656087849101d20af435080e100de0654500836705160ccc8b1868309360a7a0cac10f093606520d0c94b124a065c48b4195821e124407480e100de0dec0d082670a5e0a7c4d2895528ba4474242849f125e27544d988e7054206520d0c10f0d4201bc1af8899092206843758192834303a415e810f003a0f8c21380ad143a13d20c9c8c7117a0e0c45f410f81d229140878193131a03a415e80e113b61a84199836706be2264375849300dd064e2508495021e0c6c12f8b36821f03a407080170042043c0c9825f034214bc127c4a110ed068615e91730de2090445e824106f2005c00e837b163d064e07482bd162e038413281a10326038412742658de2093e88d89548343446c48b410f81d20af458b83b3049e043c8b986f103260682087cb1706be1a8407480e100de0fac1f4829f12aa1a142ad810e832703a40c183e907ba008c00b801d00420ccc8b9836704822c24a3088b5118e0c240c985eb0a0e152c7d7424f876603a458b80e100de093c2188383053e1bc448c86ac849f03a4070862b04be0ecc58b806f06f61a1414f86f1123e252c8c941a1848222c2074c0e1014a2604074897b162e24644ba89770b5e029407482cd062a005c010887712d903a6052897d030603844c08315128219e455282a50ea625cc074911312ae0b9c0d082cf15d90686241855712e21354247896f228244dc42087f281d302940c1897d0ea625cc18a8941054a19e412780e113021434290852512e2240c07481a112ae0b9c13f8aed04ca1d941924265814a25f41528264864b123c4b7427f814a25f412782a50342255c0748699030609fc426942f0a1216cc302427f81d201bc1db8468834303a4052897d0d32060c55280e113020dfc1be86d322120ce4655861912622be419381a104fe212c2d6876512ea1a3c4b74315a23602940c18aa501c2260418a869112320b6457c43158d46095c8b18aa512322be416c837901e10b3e48c8314859b2c5c4ba806f093225bc1c184a112d9098e199913481c302940c1872101c22da4167874712fa16f40c187470b4e098c196801700420da41b582ff23c5098e0c1874712ce169c54e895105ce0c9433c824f0d761a6c1be837b0c4224e41978b2f059a2744142829d05720aec13182211256238c3f68607033e227c39687f70a1a039c23c89ae8c43060c3a38ae884c70a7415c8263032224aa2dec0e1014a060c167874712fa1c845b4835f0ab6259c2de8309268e0da418e82410d222b1c5848d608b7b0ac40c1874711f2)) (q (ReplayFast.packedGroup 6 0x1aec0548745016a261c0db82b9131a0d7c3c181a3131e19b406a80531106227c25882e7126608544824053a51605dc4a188d701da014a06ac98f0cda02a43a2898502fe229444388490aba4a2c0bb82751286235c9cd80d5130505fe35d80a90e8a01e4258817f1266026c48240b5816a26320bfc32b0a2a51da05ac197123a069c4c782ad04521d143c3877b0ede25b44c88995063e19b4357888d22424aec4c4817f016908a60cb891d034e263c054899100f616ec4c441a7923a01e41af837f002e0df400e86a10f02127c054808113221a0433486cd12b2069c4b6822904720774499422981522644350835f06fe0df434086690d9a2564322882304560b7c06241a780f20f7400b824106d202dc1868094832f065c4c78781241202a44c84197836e068c35481930152264403d80d2832706dc0d180790e8a1e1c3bd876f12da26444ca82ab0cda1aec3578883113e51e425889330136241428a8985090e05bc46b417f80f62644054878712da08a44998b2f15e102d6179835280f71a240cb407986c602d40bf807b117e0d7c03c868b12420bfc1b18247030505fe248823c80f710c41b1806f00f602d40bf849f034e064a0bfc07b016a05fc242828d034e10c417f836300de060c463829f07061d3c4c7428d86c602d403c837d06f61b1c8aa41a785fe0d8c0c181a700f21a24146417f80f610c41b180b5047a12a203dc0b50936127403c807b02fe1a24463417f85fe232c1b1818300f20dfc1bc817f0e9e2a144e4417f86be01e44908365139901ee1bf8379002e00741bd83d100f645640bf88c885b325f416c89750b7618121b2c8cb032e01e21b1c0b500f21dec465432d84ae1a3433440bf8d4202fa17cc0d125161abc338894485330c7c18c896a832f0dfc55b40d790f225ea05ac197016a0a6446240b5830602d403c88cb0eea233205ac197016a035c0c140b58d5202d206bc2f901ae10ec06880cf118a22ec3a28079055605cc45f88b5278a22bc3388885060e1fbc45c82dd2281065e03c8681032e2334462818301ae1d6445d4197832e01e434688b4832f01e434088cd00f21d14344866b01ae4a2c20382a5110a1fbc8a0819705da25d217fc0d7117502d606b8079016a049a17cc0d70046005c00e8021117622b40bc94608533035c45d80790ea20a3605a88d0845f25c42878980821b0a2414a836281af01e4086807906be0a34345892111a208bc06b40d9a902036206bc0d711890a2e5b289ba82171a0449040d781ae01e4a408a6681af01e400b801d061a0a641af80d705162b1c08593e306ce0ae417c40d781ae231214cc0d700f21dfc462410b861a0fac1f483dd06fe0f8c14a832d0662475c6b140d78532042c5638079061a0a3406b84fd02aa0bfc3bc8365119a22ac45a88b9055e0b8c339436580f20c3456542ff861a0fa40c183690ca21d3415e85a713ad042e08580d1117d0be603d8aae853301e4186810b11a21d9c363883f117d0a3608588be84fb1a2c490426786fe0df458883a50d4a046c344910a82370dfc1bd85af0b45042e08580790236099c46580790d8e1a8c0db837f06fa0d7c30c866911921a04570411b91a2232c03c837f06f2046c3448a84823710c408d822f118a08f4466810b0b76231a11ec06f162e126c0c9422f830601e43a6827f1199046e03c810d8efa232a085c8b10216232c03c823d0efa190a085c8b100f20dfc1bd810b22b21df458c410b916216bc5af810b057201e43b3836a82170fac1bf83e306f608f4117846c8207276c30689ce81d333740f68eb680ff07cc062407d85320a34449407980f222c44658079155e005c00e807b00fe127425080e900fa1e3448c891480fb01e400b801d155e01ec03f848b0206042c250849d119e03a43a288cb07a61dc4029807d092e0d941f483e30a5a0ab43578883110a200442b810d05f2251c13e8954821b0fa41f1852d134e270c2c78909066255dc1b1810d05b64d2c377895f023623ca17cc2f912f217ac4ae88f1065a0bfc8cb45eb908a522413e891312d623f408d9576892f01e400b801d155e01ec03f8497117d16de4e485b513890ee61dc85b68b7b24ac2d689248b6f0ed4720436586ca23322d7c3eb002e00741f1802106f628342b5862886cb01e41b245ab86fe0df412b87de8ab7157c64e93a1277914be4eb89ad11162382290c9d7139e16b44e3450986fe2892283c117209913d61bf837b15a501e603c88ca88db4564316407980f2233a203c2a527b24a2a1cdc37d06f603cc23c4177855e1aba03ec6790cda254203cc07d00f205dc21d807d00f222ac1bc837b07a2018405487450f02120c46688c1057f19b4445407d880e0dfc1bd915906be1c841f58379002e00741f1837b119222f4557807d08da0e6c15f8633116618346c58493a08a0eec827439b91921c841bc837d003a0f8c1bd88af15ba193c460839b0a2a41041e0906888db1a84236417781520dfc1bd91590f0605dc24944d981a6291c4c585b913a105de05487870f060ae420386bb0e8a0dfc1bd915906be0f4c0118017003a008403c88c9119a518445582af0aba220c44f82e7096222bc4598331042a2304287946d02ee22e41b182ff115912c63068728880f02a420380a906fe0dec8ac88d10ed21dbc21d849300f30de41bd80788877008c00b801d0042) (q (ReplayFast.packedGroup 6 0xdec6bf83bb1b0504363538a6481a72634086916302e61a24069410d86fa014c037837f11260f8c4c680d100f20fa41bc8017003a0dec32986c714d2161c2d7811b04ce129404082750206026c118810c8207040c49b427580a60de41bd849284cf0dec1bc8a6900f201cc0bc40d1931a03441bd805306f2099c6bf827506fe1244069868f160a43ca068c37b00a60de413380d11afe09d4037903d13ae1a1423f9163014a41042a189ba84cf01e41bf837906f6099c24c8a6900e60a0413e85a314310a0613a805306f2099c51784990502458a133c37906f629a41dd83dd04ea014c03783eb06fe0de46c1845522c6099c87986f50c01099e1bc80531b0609d422a9163002e0074040827d09ea099c4e3847f062909f6029827d00dd0a0634780d284fb1cbc2d7427580a60de41bd8d81131a0eec6c2426791a626b2128c05306f228ba0ecc23103b1068681183a082f3271c59f89ce812b553c7814053812a0fac029837906f60f441ee817900ae180c08b4179962e05e41bf83790b1a1a443478079002e00841bd8b2a833f4b740c1cd69106105ee4d084dd13b903665aa80d8824f01d41e8410d8a660a4c23c40e18d420fac1f482570d0e458c36c82fd002e008415b80de81b30dfc1bd852122b20e9206bc37f06f253f2054c17b11bd025603c8379002e00841bd805301c202a408680950306049c24a83d122362bd204ac10d01520384029809501ae54ac0cf80d91126125451c40bf84b21b340b94095812a02a402983b307d20dfc1b7837d07c60d7c113807b017e0c3c384870b0df206845968d171a16343c68284af29c902fe029837906f60f4402980a9012a04ac05f882e832f16dc2dd85b113a102fe113835f076601e41f4837907c60dec38388930bea0f441448b2d00ea51fc05f81a10862342c68787851a09043604a830d06be065c1b4810d1126045a0cbc37b00a60de45804095812a0366029807919be01e45d48057033d025602983dd06fe005c1bd819706be089c2fa809504a2036438387090c6a224c2d18aab157d03661288053032e005c1ee80950152038403c80210306049c19280d884a3014c00b807906f200841bd83d1092a01d406d4197815203840cb8251030609fc14042518d420d7c4494197815203840cb81830e0e1c241af889315762aac47b42479dfa003c77542278c9a01e2054c0210152014c24e8017091e036a054c22701521dec3bb805306f20dec1e8825700a601e403b82668153089c27b8079061e014c24e80e107d20de400b801d07c600841bd81832246155c38d86cd0936120c29b85e115c617d41e8864d00c2091ca3f8285053a15ac60e82d9053209d44718967135e274407e825101ce02a213ac74f0b762732123c92f12561d3c48d423992fa08ac495422780a61274113419f86f20dec1e841738d421a048b140eb9592255c176893e81c31a8c36380d500a601e41bc801700420dec1e8807506be09f406f40a9833e42fa052c3e907c61cc4296405382f201e411c80a900a6038405282cd04822762029c1790d02014c11c8017003a1adc040817280a7014c0bc83eb07ba091c34086830c05014e11c827502f2126405486a100a60dfc1be835f0cd21bac34080ea84eb194c123c1790586450c11cc239162e05e211ec23d12fe0bdc4a0423d85e60bb44a9423986f6014c0bc93170d4208e44498b0884730dec029882f1a6108a61bc863b06d908560a3917e82f305e4029801d06f64414698417982f2014c1bc837b1c42085407885aa842b014c0bc837b00f234c40398017004206d606f868f039906c602981a781a2275a0d1c289052a0daa0cbc28b13b5035e06b8791030505e602980d386fe0dec35580d309b2291c8ac85b9125505ce21e805281ab0dfc1be832c81a30dfc1bd85bf0b6624a48ac89ce816b06d49464053816a261c029896d131a034406a898f0eb2060c0678763132225b44c782ab0eb2008c00b801d004205e40b98ac5120a0cfc2ae888d22420b844ac86d30361033e4b6898701aa263c3ac81830556008c00b801d00421e340bc817302f62b1448288d7019e0c1c4a182f912b244cc43340d592da042c06a899482170d7c08540d1931a0d7c02980b501da0344085c76902160292068c0b500a62634076896d130e263c3ac81830ec605fc0cb8023002e007401080d0832f25b44c38173120a0f7c251417f930e05fc4b640ed92da261c4ca8751030603544c7878d01da05fe0bd88d681db261c4ca8023002e007401080ed130603460688179158903b6155875100f2008c00b801d00424f140bc8883158a05cc482830712b21ea404d893281ab1d440c1877513220bcc3a881830eea264406a88a310ae1aec85d898302f6126446b40d5a8f20b9c286850f120a0e6c4c24053816a014c06a80ed06661d9c863835f12421a2c34084aa81db014c05a8987132a26343be81830e9a09fc4c740d580a601e411a89332a2a07744ac4053932202a402987711319014e4c880a9016a014c48e80ed01aa262a076c0ed132202a40bf8995130e261428789910d7602a43a2898f0f120ab4597855d1266220c194953881db26444ca86bb01521d144c380ed131605fc4c78789055a2cbc2ae893311060ca444f872b05ce14341cd890482ff1e0c08d40ed932202a406acb250f062632029c991132a) (ReplayFast.packedGroup 6 0x76096916c802f014c037801d004600843ba8495162e005c03989cb0cf6268a039c0170cee19d44cd4021802e19ac01186a1003a014c0378379145e458c01089c709e61bd424a89d90cee267a010c0170046007433d8495133d005e011805300de01cc00b87790eea25ea00bc023003a014c0378017004201dc03c876d092a038406f407980e625fc03c80230d420074029806f07d20f741bf837906fa0dec24a849b0d621224280896f12e61e3c4b8842509ba442434f8437207e36246c38957107a458c36087a304fa165c2d1897680f3008c00e805300de0fa41ee837907c6126c3c1876912e625fc24a84890a0225bc117852d09ba414a03bc02309420072039c01d00e60a9c15482270046007425088d480e701ec1a0805300de008c3ba83eb00e60f742ff8761003a01e41bc811b0b5e01f48308179020601dc0ec407d8046014c037877507d601cc1ee85ff010101ce0118681017e1a84029806f09e61bd403980d501d501ee01186a100a601bc1f583e900f6095c343916300fa1da436c8023003a128424a8023002e008415b830301b501f603d825700461a8434391630d720d0400e805300de0dfc1be849b09121e3c052827d2212007401184950936122403e869f06fe0dec2d183e907ba140402983790152415c8228d9720ba117c230853f136e257c2ce85972a2d02a600e8023092a126c244807d0d3e0dfc1bd85a307d20f7428084a100a60de44e785990b2a166c6be9041207e14fc4af88db13320c6407394c880fb0dfc1bd85a307d20f74280805306f226c44cb89a71356137481f859920ad01ee00e8023002e00841274023803a02a403e80cf00a601bc068878b09060de41bd802307ba0fac03d85fb04a21a944f3872f22c619ac24e83d100c21d1429740d1804601ec029806f06fe0dec31a85a28153008c03e80cf00a601bc3c989190f19008e0678023003a01e41bc837b12ee03444db83d100ea02a2068c02313a2033c4bb82ab00a601bc3a2807d13a619b400e848313561abc442913b0bee123c4ce407d819e01ec011807300fa25dc068825704b2253416e896281a3008c03e80d1136e01ec029806f0e020fa41bc83e3112624843538b2d13aa26ac2878d8c81a3008c03e805300de1dec4e7407d80f6014c037807d0a11033e03d805300de0dec067877d00fa0344087911507490346029806f019e1df401189ce819f01ec029806f07d60f7406787710c01033e00e807906f20dec093807b0046014c037874506fe0dec5a486350f0e168c06789d113a6237c4ce89b70cda05dc89e9412819f01ec011801d00a601bc3a2837f06f20dec1e88061091e11f43c486350b4627444e988df057e26aa03dc0d900a60de4040834e8047008c03d40cd84023de205ac2070e790206029837913e201e40f8871480f7164c00e8197044e16f2011c05300de0fac1f483dd06fe0de401181b716aa020403d8601275608a456a82390f0e26f42c6868f0d2210fc0bd895103223e3203dc023036e01ec57f40818b6a008a039c05300de1c241bc8d4d1a9e224a011c01d00a601bc3a2807906fe0de41bd8b55143e089c03d83d1125a24ac03a866d11aa05dc15788850fde1634348891705ee51d200ec02300a601bc0408073003a1e0c3c080ce803b008c1bf837b003a45640db84d900f600740118081131e014c03781930102263c00e81b706fe0dec8ac84d9016a250c152899105ee01cc4ca8673130d01ce0408023003a01e411f805300de1dc43b7817f00e60752040c02306fe0dec00e9159036e0204029806f00f20de41be8a69077601cc06687710ed21dbc3b184d909561a3c05a9109047a0c4480340cd804601e400e823f06f60dfc8ac83eb07c6033416080d10c7e08cc31940d181a2014c0378023019a1dd458440d1962e03361bc801d036e0dfc1bd915909b201e45348073002e00840da80b58d22073200ec379003a0dec06880b50046014c037874506f624744c78b250b76262c4c48b2f1232279c49989950c0e18d419480d7019a26444a19341141e2292068c02300a601bc3c1810b0f020344067c0ed019d03461bc801d06f602d68828a6881030de402980811fa20dec81e802300de0dfc05a834f0c6a413c2d185991316034449385bf045627443c1897681a30dec0298379207a0dfc0378023016a0d3c31a85a3209e16646c2835f11260f741f5860301a22c5c4e840d186f6014c1bc903d00de008c05a834f0c6a413c2cc837f0b4601e44c58a6900e6237c6c2835f1126274c1ee83eb0c0602047e887450cda05dc44287ef1f1616340fc8691064e253205ac37900a602040f58fd081030dec0298379207a008c037837f0c7218ec114904f0b460d3c2cc8f8b0af22712011c98d034e05cc011898d00a601bc03c83eb07d20de400b801d00420dec35086b10d6a127c242876b0eee458c534811b0b5e1b6404082750206069404d83350f85008e068805300de04340b980d303621ac48b180230e660c743c7402386fe0dec068810d07c605cc029806f03621ac48b1827d0b46263413a837914d2007411881030e62008c252839b0159008e03c8023003a01cc05a423181a204340b9805300de06c4358916304fa0dec1bc898d14d201e400b801d04ce4a340408231235d099e1bd8379131a29a400e81a5220905ce4c6805306f2)))) (q (q (ReplayFast.packedGroup 6 0x384c0a1830515790c0e02b823080ff01c411881ef065201fc18f8e3121fa0fc418191b6863f07bc038823123ee0c92118c07103de08c41e78077252a21f2118c1e91c4d01fe3e78e3680e308c4138807f03de01c4192423180fe088c0f7823080ff01c40f7807f03d20cb2101c635265101fe0f7834e80e30cac0f7807f063e080c31b85d907ee4fbc9208571146201c218fc077080254041c5420380ae38d203fc1ef040607a47b4831f00fd0d3e0f48f68867b113c19ac5551aa1080e0f78203022e3e42101c1ef080254041018f68865707bc19483bb08023e4c018832b265a3ec2195c1ef06521004a808fbb063e3e1409c93ce8653003c0f783bb266a20cc3d9877300020224096813926221004998832b065238c47bf823d1e390ca68fb832918b638a440f8e3486570eec99a88330f661dcc000931100ee06bc0f783bb266a20cc3d98773000202240968139262204ac418881d24ea20e4416881300924cc43038335070e0e2408b832b0af6281418f85390aaa119436d80c529b2179a19acf17251238aa199cf251c7a4a247e9432d84e23dba195c3870712045c21885711a96497a194d501040608c48fb8e26864f12bc668432580ae38c218fc3b514110c663908d5884ab4df412a43158a9204ec04c43078bb21382181c71328d500860e38020845712bc29d8de1286907f60f6855e83af07c471341c18afa2dd205ac4b50f8e48549a1855e80f30b1c1e88a3a80ef4c6c1dd8077016a01e2066c03b01624c0405e905503ea402a05ac05725ee28d41cc83d1016202f405a831b238a1f4a05ac1f5069e296a051c1f5018901e605192db014601e405a8f6f238a390a05ac61b03ce07947bf40a380f201dc7e980a303d608aa051c07700f23f4c42381e7201501e603b81c100f24b6c20080cd0a924974419883510a221ac3d58535029a031405a80a31ee502d605a8a231c8d03362008373111220cc42885490a6a04ac0a0814d03fa1bb41008f15096a4bc47be407980f20334477822e819b075c0a681fd019a3e420fec1f903fa157a0ebc0af0076023203cc079060e3da203cc39907a207541b6854900f238ac0e38a2b16962d142c986450f02075a03cc399037e01e418141c180ee0fec18a922d010a211c1fd84012486497441987c71aae04ac0a0831f018a07046778e271e264cc47ba889b29aa3dc20e0c0c50802497441a87ab1062207441c879b10661f1c42885490ae202141b98399144631746308e15096a3df404b84e70b921af433b86e509ca0c64724927507fe47d42e781c10c12199a18cc0c507f618d418c431f8802497441d87d710661f1c2a4808506e6079418f933109f6000c0f38f8519ea3c5444d92a501410c7e7148c5b1c262fd47be8e330b9210545e4431d885a2d0218ccc63082e065c44d8a7b0da2391496894d5099e385218ac84707f610042a4925d106a1eac308839903aa0f4418c83151ef238ac1a381c716862d2c1d78b4486333da45118e3c862b288c0fc8e4c861f05345564307a38a38f2181c3d11cca0db45a342ff9136490a03bc077105e198c03b42f98e421d6a03bc40106e60bfc17c9233111215dc9c58c7918ea20cc418800110d6204c40e8077070a0e7c2cb85cd242a17b435f867725390be617f82f916423a0217fc2f908020dcc92e883310260c0c2bb838510d60bfa181c40124ba20cc409925118a238d217fc5cd09ae485217cc03b108e0be45688b211c860bf60f38e5285f300ec568840124ba20cc409925118a2211c71481e71c4d0bb6265811a85cf10548fe42e18c7242e216cd43d1af213340b19296859b079c76942bf8c4e1e2a15bca9b0e2108ae08b9054814708ac23180a2855f00b45ba42ada87a3a5c155c5d31ef908ae374880504550aa621284e70cee35d2153c09b14e90a7e28e85c929290a667e68e90851f15342a18f0c846308c4715428d8bb2493a145c54325e507660ec84e506960312140c3f904fb130420a811a84eb1d2c5474267a632140212cc5db229d009e4198813004d095e2a68543214509463868d66849f046c0ca9272804f1c4c9df8153004e558211fc54d0a863ee211ec1070182050c3814239a9763aca119c7d3018908c602b8f68845f015c7eb41038436040a115c6e9230108a62eb87f8844f0ed49b3803326bd04161fd80b119e503fe07f829b020a53e20ecc34719890736209938f219a046a0ded2c7004901e63f291c100f106d609e81311c2d06ce1e0924c836318dc37e933e835b05e42694017802e1b0a0d3c0170bf1069600b86168343005c9114197802e35920c9c01724fd05fe00b886282bb005c0ae417b802e334a0bcc0170d9105de00b933a82e7005c9584127802e432a08dc01707dd032600b80c8804b005c012410f99da4cd2086c0bb1101042e26f86e50a8e3782081c6a52a5903b695a8a3681d7005c1f9924128d6086c20b8a271aca226c364911525a20a5c1428291099e008a070d1c125b9036e3d988330a09036600b80c1051d035e19e862721fd0356383946881a71a3c8de40d18782191a067c1171fa902fe1dc8fdd078638fa054c3f7261612fa052d1ef02d502061598a9680fb005c0d681b3004901ee00b91cd0f9a1cfa03cc3bd037901de20081a1111101cea2a8a7c80df1a0c228943080a70ecc9f3402382d228da010c1bf1c6d) (ReplayFast.packedGroup 6 0x2a9c22390ef0bbe4afc6bd407d882e3ad42a4807d04360b8475c8d1b1d2213340b1943d0a6e0be4754407d9bfa3a9c0ea80b7038e285c50d85530c89012e03b8065044e000475a80491bfa4cc475b841711122c847558a2b0b2620c4419840106e6150c0258eb107e201f410d80fd1d220a640b084c701820514450817281fb150c41484bb02b20a7c56c407d9bfa3a9c0ea80b7038e285ca248a1a8097143411c404980ee019411380011d6a015c0f58ea6800301dc113806500963adc02480011d620fdc6488c8d16423aac039c197098a130c194404b8092019403b822700023ac41fb8c91191a0eec2e88b2110423aac41a924308b216142c1940d23ba49ba024c06500ee089c024807300963aca039c06500ee089c000817f1d61012e024806500ee089c6fe80011d620fdc1dd840106e6150c2118833106220ec3e387d7032e015c25684c71d4e3a440ac8bf51d52338405c811903c21e92024c06500ee089c2008eb70b32012475592ad107221d4007832c809301dc11380651bfa1f24000c07700ca089c6488c8d08020d4c0258eb300021f946288eab07e60bfa000c3bb08020e640328077044e37f492e883b0fae20e43f588330a920d4c0258eb308263244646837300ae3a9c039807d1d72000475583f30606064c748400186a207141dd840124ba20ec3eb8831103a20e441688331026152403b8065044e322c64780490b2e16d42d8875d0ebe0e241c286bb0dbe138c000843310be293c1cf87c101f901261dd840124ba20c440e8839105a20cc409854900ee01941138c8b191e0e841ce800100921a4c1c385bb0ae622043ae86bb0ebd01f6113806500ee0eec200925d106220742a4835300963acc20985d90c6a0c1c39a86290b260e7422e8553054e433a039c0571d4e104c2ec807306a20d1c75c8ea90c6a1cd453d820280e7015c753822d041a0c4c0ab8163030204c4748404b86a601dc03282270776100496e8831103a01cc0258dfd283e071c2c9815a8097089c032807700963ae41dd92dd1062015c753835106a6105c0278073036e20ec3eb881d107220b441988130a7617646488c8d080201f42c985b50b621d743af87210c66087c10e928d0e0a3aac1c483850002138c1cf8515257901f6113806500ee012c75c83bb25ba20c402b8ea706a201cc41d87d7103a20e44168833102614ec20083a1073a000494c8eab07120e1c2dd875d0ebe145427192bc80e7089c032807700960eec96e88350f5620c440e88390f36143426a840100e637f4628936300d63aac22e80f707e6114c92185710b8e1aa42ab84a680e7089c032807700963ae41dd92dd10761f5c418882910721fac257853b06a61764200839900ae013c20b8ea706a208b410690b302ae4af428e81310e423a443198037018201f42b5404b87764b74418881d06a601dc032840100960184a0f859300e6071c0adca27141501ce03b840107764b740258831103a507c2c9806106a618d451381d500a302dc50d404b86a618d42ec822700ca01dc6fe804b00ca01dc113853b07764b7441888291bfa1004257804f06e6015c75382550baa20cc18281b9038a1cdc20b81b71026322c6478c91191a01442c985b10c5a18a410e8721251a145c28e870508c2117c0ad8eab0f420e1421a885e80a3019403b82270a760eec96e883110520e6420084af06e609542ea8833060a1cdc20b881d10261f1c6488c8d07420e7400080070092117c02881570a3a044c3908e9114f6283431791e101361ad4039405188ba37f402b8ea70372071420b804f036e322c6478c91191a02b410e928d0e0a3aac1c4857b0b76217c02887c10f424ae407e815b0d6a2a4a025c3530c6a0eec96e88311052207441c879b0fd620cc257853b0bb201dc03282271916323c200837300ae105c753830504aa17540ef8343069a0d1c754804b0b26167431487210a2e1474230816d04061e843c285710c12171a025c3a1073a170c2e2804b0092117c33790c286a7089c03283bb00ee100475b859926624cd46fe883910ea015c196d0f91d4d089e8e28226860b12cc114430387e621447be80970b9210c493192fb27a1089e0328077065a313c18180850732089c7018305001e03ac707430580ca01dc196831e844f0c142be8226865b0cb494c8302865b015c032807727be0cae0f28ebc864b4b441c7430580ca0c1403b8e0906060fdc192819709861314627808527be380c194d2d124850c960328077060a383c0078077060a019418fc1e51bfd0c1602b806500ee2224419881324a207940d8430380ca01dc0f88e0d00ae01dc43e423180ae383a0d8cec323ee3af2071d2d121dd01c602b8e5880cb01c4528806480ff04e47bf406583de01c403f8065065206c40718a291455038e01484fb111e0d7c0958cef1ede112c8be90ef071a160c1f280e323fd06c61f9888f06be04ac68e8fb1089645f487785850b06477428180e38906038a032c07f00e2223c014804703de0eec2009451106a1eac0328ab901ee112c096803f214a07dc790407f836201fc03881ef06522c845158a291f2506c6038802909f607bc5908f6880ff01c403b8b2113e101c618181ef03ee38d403883f304620ca471b92410b0651ac34486db0bb2316c03f835f111220cc4288453007e46dca3281b11c724b442a380c31a72)) (q (ReplayFast.packedGroup 6 0x540c08380df00be0acc0e941bf843a01d2093c01d1d5e015c14640ff80ea007407f837b1f1503fe07f81fb00ea007402b837b1fa103fe03a801d06f63b7a03ac01d00463e5c02b8fdd03f63baa00ec663003a008c2ec81270666076c1e081bf01fa05fc03a80ff1e3e4fac52987b3047e4fd207fc0310806150c04c81ff06c62b7a03ac0850fe2130c0bf80fd03b60f04678804f082e3a447598403293a05642a1883106e620a4754920702a211749f38c37274e05ec22d826f01fe4f1c03a8a70837f00741998023024e076c1e0804f043a06fc38e8f1d27d61ec43d9882910660d949728fac837f0f040278eb11d2215248bd883110524b941e68eb3037e437a10ec04f063a0f34167805f0319076e0ed80fd02fe47dc7558f171f1e100c09687bd0a860cb20edc1db06f63e320edc1db25ca087409d854906f63c5c3d68f8e865b026441980030f8e542a10ec0851d563a441f99499065a04c4218821d1d65076e20b85d903b607a475543338046007409381e91d5906fe20194da824f015c7b58ea7037e3c4c1bd8f690782049c0bf8f71025a142ca4e412780ae3da401881271edd06fe02b84170bb203f40ed8f6f1ed200c41e08127a65a100c9728f70803b198c02b8127037e0ccc0fd802f0afa0f048af8b75003a04b40bf8f2c866706fc0fd8367024e06fc017805706fa100c2a1809900c204ec00e812d23ee0cca1bec3cd25ca4a547ea40a78d2e029a1b7c3b325b906fe1b392e506de0d9c09383c128c606fc40a8835102220a402780571d260d94762436f86ce4b94093836706de0df43f891f7098a015c0d88cf1010a0f34167805f229e540c08381f903a60acc9e38ecc86fb0dec770436f83ca0dba1bdc3cb25290dbe02b8e931d7a3b1409883f3293210c410e432d80720dba0dfc0330afa0f040df88690b260f344f741278046049c1bd92e501fa015c01981b310361eec0f2832c86f7049c07e80330afa0f040d9881b102a1eec41a837b03f62dd48bd8f0086f70f0402b94e126220f0402b93b6865b3f7c9ba8ebe824f015c011832d25ca176409383f31dba07ec7e7432d80ae105c2ec836703b603f40f28fd51fa60cb475e43678046015c17641db80aa0fcc0ed836724c50de62a48ce286e74fec8d3426581e2180c0bc826486df103c1e589f707250d9e7c383cb13ee4b4a1b2c4030a86527490383b308ba437a1b1c03118ee508a1a9c0551a110d1e01982fe865b04ec01785490806026203fc3c100fe20cca4e80a1040a3eb203fc7b310264d74a31807e86533ac451e8f00863b00dc11c4319a8c63aca189c02f01310c1e96383b086074d3c7c742ff878253140d942f98a9a150c83d427b8ae209ea176c1ef03ca3afa16fc2df1ed60b860f38f7a85bf07b40f280c4854f0a9c75681f31ef50a9e0f7955084cb0a9c269842b186d08962be83c126be044210ec53b095e46d4a1a41778bb2104c112811a808f15c4aaf402385be099431b85d900464fbc0234023808e03f4000851b0046019674d82051e35008e02385d907ee05dc000851b23720e64132835f07ee000431b85d90436105c5138057032e01949c78d59216a0b8427880230bf5019631b821b082e35641fb81970bb2087403285fb00f613bc19f8a63002242ca170c51b07a229a41638ada85bf4c6c023429fa2ca5352142c54b0dba139a0e6c8290099026e00b81cc81230d442a58180809b105c0ab809b06321472023c091009a00041428e75008e371414f8fe907323e8c20c80eb209102462f28090850b0004026829f00ae3fa210ec637082e086c2ec938f07e6289c44d82290047087488a8297050a008a026c04d06be0e640758265853e1794048800103de3db2026c5e5012201340008a40809b1794048829f05c2015c1cc8a690c6e000443282df006201340008d031c5e04ec9ba915f0f621ed42b8881d0f5620540c485fd04ca3eac36d899285c300047e883b71eda0b7e2be936c85530d442a58bce853f17940f4809081e303c414f42a789a615b418e429f8cca134c32b858c8187030c06084d28533199408d423981820092114d2d30235080e1538e41037e38ba048c09100020e6402b82390452015c000839914d2041476f8e07008e2c8c757409181220004101887d0a6a05342af8fed03f23e9a101c0010532211c28d81e703da3db2048c0010a0e00041cc85d905320fec01d88470c2245fc04881410406146c1e88a69008e0a7c0ea82a7044e15c430185ff21f618d49ff8b3d05be2d0a153c1c703863db214fc1e71fa1087e10f8ebc85330004757828d83ca3b0211cc3ad25ee3bec075ca270d4a03aa114c36d045202c41e88a69209a3e9c2be8a5684533ad47068ee50386011c1df8c7d044f00b49818388843f0794755421d852244548a34203888a3fb472086631d810786a4e8e8683bf0fdc2ec8a53082e332c0cb41c58bba453a0dcc3f108b212fa0dbc4430721064e32484c104a210542209273023505ce1fb930a82db3f349fb8dc882b7228425f4119889e051438f40fd87ee131c0cb40978bb218d4314407d8262025c25a91e5055101de25c822880cb0fdc31a828c8097177417640498ba64bf2000c22700ee01940248dfd000222241dd8831103a10049b1845d16423aac515859326623adc41c882d106621446488c8d00963acc03e8eb107e2) (q (ReplayFast.packedGroup 6 0xce01d814122fd007e678805b081e007c26884cd018600ec93c8b41258e374a00fc06d285a4e9c23e848b05410056269842901e20f24a084009802a007c0048032803f002400a80231f2e007c1d38050803f0054004801f00673abc0f48f6c803f007c004801500463e5c2ec80331f160fcca32946b0c6e103c10d80ff2156356419f933c8067007400a80091c5e0f1400480151d5e3e8c09d80150012007c31b8eaf1f4634140118f97074e17649ae915f0f6e15c486c81890bfa3eac36d870f0dfa46547d28471041e19a42cf856f00364e9a00fc0150012007c757851b03fe3db200fc009002a3e8c28d801500123abc09f801d1c5e00a40118f9700b6086c859815701121edc3ea90d902463eac5c68fa5233214fc179818080130054011800903de3baa004c009002a07bc9a78ede8013005400481ef051a192c5104009802a07bc1468015003a07bc70393d3102e436440890bd10321f6c1e281c30afa3bdc31b8ca3194200cc207805b144e086c85985a11ab2055c19f82270012001c0cc811304be3a6c0b191e11df2007c28d835b028604d200fc13d05ee466200ac023002a007400f8e2d009a3ab407e817f1e32094c7cd401f809a005400f801d1bfa06f40348eab19220fdc0428197098a130c03d40699d4e0f1c2ec802d02fe3acc20194230ae2079caa38ea8803f013400a801d0bb2007c0348e2701c601fc7158c5b00e5038e201817f1c6501fe1e08031284607fc2b895471c51007e00a804d00d2007c1fb808519e2065c26284c300fe1c4c4fa834e80ff02140718b0e803f013400a8069078e00a41fb80850bb2016c678819702fe130c03f8635003e551c2b8942308060aca00fc17f078e00a420783f7010a1764508810d080604442a0942326c220cc04c85710862339c09591d70b3e15bc9d3864f003d04367b881ff014101fe0bf8cf1081e0fdc2ec860103be167c8eb4015803a008c08680151c0a049c011801500fe01320dec0690099043600a802303de01340868edd193e01ce1fb808500e504361e393d3102a20d40bf8eef0222294c77a4015821a07bc02683f7032e130c262808500a233c420785d9043e4b444fa91d709de167c9eb80150add043651e81ef009a0214028817f03ca3b1203fc64b054d01ee9688a8080d30214028c40f0bb218dc9c783f7144e167c8eb8600809b00740268051004638b4034934f1c5501a66fe80311c620f0403d4051809a014475880231f3201a40d7850d078e00a420785d90c6e086c8558d5902ae1c841298543293a076c78e8833095a204c9318f8d071201fc6b885710312444a034c051035e01440268fad00463e641e38eb100d2086c5c690ab1f66058ca068f1d01d720cc3d993ea80a3013407580231d5a0f1c086853b095e06fc75381c7003a075428681bd003a01420dfc40f0c6e086c8558d5902ae1c840ed410d809a03ac0118ead021a3acc00e8ea725d2016c20781d5038e11c41d880b70c3a286a086ceb3078e103c6458c8f0c6e086c5c680ff2156356475c83f302ae058c292852b0a9250347558e91183620cc01684b5026221443e386930f2e0a140898573021903ae07581bf009a008c134c1e91ed503ae0df804d004609a4026802301d63e22134c029078609ec1348f9a84f718dc5c68fa10a8e4c4409d87b70f66457c86c883304f509be20190c4837f09bc11f804d078e09a41598cf1010a07a40df8f68856707a47b8426f847e013431b840f043642ac6ac81570e420f1c137853b095e076a137d313078e1ecc419864706062e3407f83f31f2909a62019314847f0f0c38e40ff8c6e103c07f41db8806457420e4069878e18dc20785d904362e348558d5902c614a4931905900d25474a06413588d60c5a07fc21b032e42ac2948d58809b07bc02640e1826a12d43e2407b84d24c42026c23f0a8600740708e0903860f1c11f80ff009a075467181db1dc10136201850d00b6103c2ec86370436289c8558d59067e0ca477083f324c601ec2569465009a3b4c42c92c70f8e535406c8e9c847f038400e8e0901fe06bc780840f0bb218dc10d8a27215635642c9852924c62244770404d80b618dc10d8a6d009a42aa10ec45d0a2d06f631a80b70aae285a070c0ff003a06f41e381c301c207541bc832b03b702dc1e48a1281c3070c1e38cf100b6103c04285d90c6e086c5138a6d01c242ac31785930b424d3c4488ee30a4a1cd495a81630a923ba474b8647096a04c45ae883304760b044288bcf184a1d5427341bd81fe00740de8e0b063e103c2ec8637043642ac317852b0a5215249f392630766380c0198cd4839b4b4455441bf90f60f240088392837b00740de83471c0506f69a780ff83de03fa093c1fb1c7d03ae04280ea81ff008c00e8e0501fe008c17640ff80463bb40428a270b26038477780ff11223b7207fc023193e0fcc44d924081c312bc29d8403043618dc03a83c700824b7453690b3039a20c203ac80d078e038200ec66300ae105c03a8cf1003a06f41d387f109860f341679503020e017c0bd81d3056634ec276825c803b01d400e805701fe049c0df81bd1f463c6c9ba87b10f6e42f486c92e503b63e920dec0ff024e007403a81bf03f606f20edc1db0172542a0dec031009e015c20b8f29006e4b941e68feb13d2506405c81bc83b700dc6668431079a) (ReplayFast.packedGroup 6 0x2c1c02b8e7b262621543db874b0faa050c0c081591eb50b6e3a2828318520d0489f947b13f6296412242d99ad240d2024c0312469011e024931b008d0b066788dbc855f0b641124047808e012411185410e8a09d62ab8149908e0892092c427065e46fa038cd6f0e761b4408d4049808e100c03881250f7a20e443a81490e4601220b7c3f700624d7409585fd1a0e51c20a4c7bd10761f5c418882904460d4400083f7080615043a2800903d23bcc208814902de0da476c8a4d17ea02dc75183cd098e4f9c5e3811b090a11ec13a8d6f0be62f620b7c07307ee0024389912d016e0f349f3845d08f6481c6bb8ea282931d141418225179e1c843898da1020a3a8c15e815906d60cc45984125808e0024000812503d20bda092cee703f63e4a038c0470e8a00242ab81490e4607a40f28eb6808f011c0388125263605ba146c51317b505be0048ec908061504000842105c63afa092c0712636011c038812500ae05bc042828d001e0b04004872300ae100c2a0874508420b8c15742c1880615041798ece851b100c0048cbd04623b640bf882b000215c44198ef30f8e2d64a6a80c71d4505be239857102fe313c04541498a821d14160412580e2011c0428745001205bc39181491d7a34b4146815306d207645ed924927862ca409281591e49054e9f781532632229a0a4c0090a82011c038816f0e460fdc0428745051a003c17b80b105b6144c98080930022052427b8601198631142e482d710e62f0c25d82eb1e690bde201854105e63b7216dd3ef277e11cc0a988a707ce17742ed801101a6123c000914f0756360216cc3f7081105be98d8ee680e3011c2a087450012155c1468071044a0b6c16c872318520a0c3a0924904c21cec89f816e85b3211c764422586d207645e740718a821d1416c854100e208c401682251d6d0a362a08745051a3af47ec83fb0e46144c614428d8a821d1414682d98e460b0661482830e824924130873b227e0d2c0b7c345067e2ec435c89fb02de2cc2146c0711dcd05be0ac816f22d600045508803091a12644248c1b10fe302a038c0b114e9011e201854100120b041468031008e01c40528001084204e417180c51a6a022a038c0311a86026409c808b0189011e01884030a82002402b8071001e1ff4052842105b204e41718e4f008e3cda179c42105c7104402d87230806150418140718062100c16c8099027204b40388f3f008f011c0bf428d8582100c2a08009051a3f64391800108423f3c418805b08220bda146c4030a821d14004805705c61c8c0078421106620c43d98829051a0c2402d8411043a0bcc4124309a00e397409c9118851b003c1fb80090a2630a41468d8101150c0e41882f7843a209441482f3841a164c855851f07610b8e6cd8e670052026409c808b20210b660188421013220cc095881308e651bc45342c18a821d14004855705821c8c167cc2904c244fc162c1e313f50b06201854100120b0401884030a82026409d81ef1f610b067ec905700ae04ec733802901310ace1b885d307822a1a157c3d114d230149248261227e280a153c1e51d590876208805b0a82102c39188391062209443a88290b26312c1d883d704390a6e0008fce851b2094142c59300e50a0e6148261179d09ee6ef8eb280df01bc315427597aa0e0c5e6426d803e09b43ac8751188509b600f8bdb0e9a2f5a132cbc718021d3c602425f83ba2ec2128d0870a7a42320f1c7410e760a0c329914282ff0f0c15740e985b603a2045c08b02fd077e20a82d881a71a9c0694073882201ca0dfc3f704a101be1e7806e837b113ca8c41978d3e4a720bfc151089105e620292b282ef002492f41618546159a06ed40301ba0c740aa413f8caa197c38c413589ee155a093c127018a07a4767412783ce07cc75f407b80f6297a088c3c114a90436198918a82030404084c54d0a8a55ba082c35718490176207805f13ee0172080c1e30fb903fe53b85ad14e503f62a1943e81e32a2c54787471519038e6148c270e962f3a02ec05d25de0a6a061ca4d04ea2a3204dca8d15161d5452640978062215203fc1e91fe501ee52e874714c101b60b08d5e80a3016c04b89ee809b07cc76f4023878e0f04726401f985230943a78bce803b11c429b401797260c245cb82e3174d00560f98e0a8013005c028851b004600240f68f968013002442380510a36002400a801d003e079c7b6401f80a2288200ec35f00fd005e4238008802b0024423934f00b6007c13b800900a200541af8cf1003a080c0ea83fb2406103c00f801718e2013426494d703b20da42d0859f168619a41d1807a803f0d7c00f40158012211c004835f07f6103ca3581792482480c036801500660022028c0092636014204bc47d076101fe1fd9203081e05fc2ec863728d64e3c52991d70b3e332a028c009108e008c03f80970012021402685d907f6005c901806d003a07540288c7119e2132420794d70b42167c30e86692156149c03d4097a69e021400fc05b00120fec901840f0bb200ec00f826480db0fec2ec84130236005c31b938f00d901fe004810505bd013631a804c80f71154080829b0d6609b408484a7188e0b12039c05b13de120c1d8401f8282007a036c17700a101a61e493e680a317fc8988d06809b00241fd840f0bb21cd404b859f01361c0469086831605))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1416280e2812f03a466e8ed88027150402387450012004c39182db0aae112c0a888a68027011c1f987450012144c2a080850002025c38993ef08e6090c6838cc30b0a112c0b9801317b203c41aa835b046a0b049398a3716ee30e2009c6a1090a126c939842f002627fa04bc04707e61d1400485130aae150453a8745003e0d6c11a8b8300ca0414180825e80cb18ac88685850bf9007e2a08c290e8a2f3c071801f0e961c3c8a4911b22862d745ce82c303222a847d8804d82ea08aa024c5850c55011e3a280470092019405f8feb06a2034c026836924fa00248468f570142084c163809681a7040413a40bf80ca0124069804d24fa019402480d3009a011c05081e700ca034c3a280490a9a0abc02681d906d2011c05083fb00123cb47ea812f058e2b945d284f709da0ce416b85fb17b2046c24d945d08222f1c8d580be81a7019402487450aae15343a28148812f2e942c88b7a80cb012402380651df207a47f5407f8b262f12032c0470092002403f80650142025c04581e71d89022e09c826680cb0024023804900fe019438980d302d620cc3d9881302de32bc04540d3808e012404b407f9ffa07a4785406580921d142ab854d0012011c03280d3044a068c0b58a75106602dc3d98143018235549b2807f1d8a3c04154836b084e043203fd37500fd034e2a687451e16426409d815504490196024854d0012011c0328405012e054c7808e9f096a0aca04bd18f1dc501963a285570a9a41747fe8f0b21320aa41388a75153a41e4208805b18720494056404980924c6c02380651df2039402380651df2412c6e5804908e606147ab812d00ae15c43fa915e80cb0124023800900ca153406980a10696025c0ce82470272557c2b88405049a015c705424d805a0932123c0470012012403280d30142025c2a6834b033a05ac41d87d726e206020cec0a11e1600c409c82470111025e1a5854d1dc641740b5883b0fae025a069c35f0e264fbc2398173030a330c2ee85db01a61a94a9a83a9000236ba0c2c35f05ed0196024835f008e00240c280a100ca06741418139025e3a7a141c40504ce015c7058caf005a0f0c000936128463bbc21885712642496c5ac4267806202920cec1f31e150196771905d027201920c2c049030a04ac22788a6830b00240238049030a0674007808b19e236ba126c3c32845090e38981050d4203420cec4730ae24ea478541859b1a022a0b8d35d02471ecc085c833255903461fb871327de341c1334049946a1d142ab8101008e034402490831df205c4072c1f30141012606887450aae040402380090092090c050834b050607cc7808ca90dca309c124813d160e1c941a58bcf0e8a00040b58a75021620cc41d823b046a12b442887d716ba2e0c3288a7f02460614306819d050e0a7415e82bb0862039461193851486306a121c009008e1d14080855701a2012416d824d02862c1c78087210e8a155c08089b9080a00040b58a751dde20c412182351706182c0ee87a51762136c1808c26849b011c3a281010aae03440048049034600c4052813b03de3eb2121cbcf04da05d4550848d09424f9a0d1cee320a605c609d815582862c1a068c7450aae040402380d114de055458340d18012011c3a285570202034482590831df21f8c09d803102e21d140048261160e0c342fe8359020905c600482db02762f3c3a5885481a3012420280d102a63c0474f8131096a015c705802d07864f6ca1188330ae2214412641538062029409d8b0c81a33b8c829813b00cb029401480571cc5012682e8f0b213200c498887b310660342023c0492636011a026c713172a054c3508288808f01340328049008e1d14121872302e2068c1b481d907ee1d14004828c85131d1414482950d460dac5ec41a39b4205cc3a2849110121c4c1fb80090a260bdc0d18bd882e3011c0248065009a090c39183f70e8a0024289817106d207645ed4171a7de1724181840b0e460dc42a2817103d23ca2121c0091dfa00247f782f31eb637646eb824305ef0fdc389817302964fbc2fe82630d1e49ca179d523224e4faa032c04926360192123c7b70faa025e9b88dd480cb0124023804d00ca002404b83f70612530c12342eb85a62f0a032c09717e6002428d82f308161c8c1a583f70a8a1d14289806506123a6c25d81590a3a0bdc42c93f30f8e2b9c08a84f705d62f72184c0971481019600485130a362f4c9f98b3302b2019217bc3f70a262ac427b860116760b5c1758b2685e70d2c2a28efd02724d743db87d51baa055c0ac8fcd1eb5025e23993ef0bb617742e4835f0a8a025c391840b001e0bcc17b43039946022a17bc37102e2336c04542f382e654d4069914f27ce36920b8c4bb02b205c204bc0091bb2022a026c0492636011c0248097009a146a04bcd85011501262a287450aae01241128a3505e6011c024851b06961d142ab854500120bdc2a28009210e3bf4257813d0dca025a179c0470092146c1a587450aae151400482f7209d012642380470e8a155c179800906060124391854505060d447f482d91d8101262a28009210e3fbc25788471dfa04ec02493750db61edc3ea952301223d6c0ab8d072a810c0e2a287451fa2413c1a882f78e460a0a179c7450aae1514023800905b61c8c843904f05e6211c77e42f3895e1c8c2a280310276) (ReplayFast.packedGroup 6 0x1be7f6854323ee3f5c5d480011fc615541e6811080ab030c0518fed1d8e00047f180210a86100c7fa84af00aa391c05b9313020a4c5202ac0c301463fb40008fe300aa0d7c27280bf1fae114ca81810722f201bc04080dc817f3fb400080e31fc501f603e92068147030c05f813f0a6a0534051413f818604fa03ac0751ed104fe08b88ee826b0eec1e08fce817f030c05f810983e23a9a071cba906a502fe0108109026a030c27280bf016e0524071813f0792054ca548e42827f100c0a9813e829300040a480491fbd0526000826f1c7d02fe01080c309ca04d4084835f02920554037c3cd27ce11d44f78cf1245a114c11e950307c245e40d4806f207602fc39b81d302d20d7415f90aa82ab045c0a980491fa5054e09d85430806026411585e901e1052600082091ed504fea808fd28213030c08441358186028a084c1f71d81030e0618109022e07ac83180490042030c084811703d641342af813505163d2209ad27d03a1049609c9006821b33c46c04109818600840f5811720aa41340848e650a76100c1e393151dca39940e383c7213620d43d5806b01ee07547c8810d169607e4247855f054205347a4813115850426826800120860f3482a853b080612bc21088311052511c05781d08187030c96d8124818704240f58021018604d4000907f0aaa150c0864135824a04240f580210186100c2a1810d000241cc7378f9d02ca114ca278075093a20cc00382a10f8e08447a94125821207ac061800103d23bc2086c1d5272a2d72084c0ef10f904163d883b319f503c6002825481cb42c4a0384310766196a071c5550a8629d2069d3e729e642aa061c1eb173102fe9f3942d08de1be204dc0292469025e0808a7480df00e4a4c839507b647ac3f3402180de033c010806f0136025c00080ef1fc1025e72283c700023f8405b809681373fec04d80010ac23f8204dcec504123dc2037c06f0042000405f907701de026a05fc0bf0186045c73181c706da07540698b62818701bc05f80c30041034e2bc85771f1d030e01a8001022e02bc12d9040817f00840378001017e02ae1e490b1282202ac4f740bf83e23e6a055c5632439027e23d84811541026e08b905a812f0f2452d406f83d607a47844065950243844f740498aaa4eca010d08b03e23e9200fc013008e1d14004801f009201943918021227e47dc0ea820316e50086004874501d2011c1f980210e761b448d940658092007c009854500123fbc3a28047012e1c4c28d8349179e47dc73d90eb038e2d72024c00900921c8c08480e88093002400f80131fde421c12881e91dfa01240048fef0e8a011c29a8225061a0aa2024c00900ca011a00fc04725ee0124009801f00de1c8c2a2800901d101be0048efd00121c4c28d82051f51007e004874500de1c8c00f406f801201240098efd210e09442578009210e1b6c09d8855005e3ea2024c0470012151403240218e8a31143ab875317b60524621401f820203a2009c021008e1d1400f8013026a14d2009c01f0e8a008400980470aae1c4c8fb8369016e0764526401f80121d14010913f0026150402380e90e460124112803d0e2645fc186801e809300242a080e90e4629d43a28021227e004c02380b7009e08943a28713009209b4186830b160e2e74037819116ba0ae405581d280df3ec409d8eb68093452488682c30e090086004854100421c8c0748013008e0fcc3a2804901360da4037851317b1026e023874500120da42ab809b23ee02da024c0090a82008439180e9008e1d14024803d277e155a024c00100121504010872301d2004c02383f30e8a155c8fb80e5016e03c4130809a8043004c2a080470e8a0024010804906d2155c8fb809b196602da04dc7450136078c061406f8922126ca0840498e8a0da405f40218a82011c1f987450012008401e93bf0a2617f42ab80e300920412010c0010026011c004806f23ee013405b81d50792286c52d8021078e392204bc745184e03a405f874702923092037c0130a82011c3a280090aae309c07480bf14ea1d1c05b806f184901367f28ef303f63e7a009c0130a82011c1c087450012013439180e90aae13542258097227e1bec27584f7182e2c6c04f8c430ce2034ca408ba1054a10e4421879f22820b9417540d380121d1489f804704462f6c17891f707e60004069901f1c9e0f1c13240d3950210440d34097808e1d141f980090a26011c3a283f3001231140868a8f17b208d45c486010bba0b4c0ee8bc2809b004c02387450012054c89f804d0aae13dc29a8009012d027e1f9914904fe049406981a7013e0912026c0010a8229d4026813f184a09b411d8b5d29022e740c88f9f0b7e0f245f5413f89aa0e043a2911b221a09fc5ce829d179e112c605867f0872210c3cf834b228101362a08a750db602143a2804d04da08ec5ae9481173a06447c28fb105ea08aa026c13f04921b6c350911b0d02443413f8669173a0b0c5e786cd15422ec416e804d2059054e0048047002615043a280650aae4c6c04b40658e8a03a405f8721020a0af40324149948a18ac2c28cc8824b452413f824a821b0e0488d849f0922126c24280e517422a8c60b8c05183e0ef433c8b3481d31d1416740e583c6446c24f84910936034c2428ba11546305c602945d183e2dcc031816081a7124424d838e817f)) (q (ReplayFast.packedGroup 6 0x3e7c6cc82052035038e00083f106be45f428288330f66446409c812d203e3664a9a8cd681b30004ab8409f86be01f404f8001193e3bcc75684050896365477a83c70a9a4cd4418883510521eac3fd80f7007e466c8528eef29be3a6204fc0011de202cc779407d80fa00040f78f9880fb3bb40078f04800b000c900800480eb1014a824065898211dc291817b0e1a1402031c3c900c90016002934f0129003631d8580800b07dc0598f048007000c0028e3d001a000471f809f00c6075c7234063807a085406281ed1c4d003600180051c7a003472380011c7e018c0a98dfe801b000c002800d1c79018ea528e44801b00049a78e3e800b000c002800d0002002496b8fe2801b0014001829b0006001403180011a6634bc7f284051a1a3c9c25a80751fc6172c0068549026205e4a2780e506ee0dd44198839106215c44358875234a17b427482cb0dce077440380e30c250036a1a8255106600343e3821080eb00046868f27096a101469a8d3307ea0d7c2a4807d02623f8407284150b0a4bec931812102923daa031c0011fca101400090c51d7d00160018063082200140048fd7078e01d47ea94d70b2645ec41c879b02de3da203ac0091fae0f1c96e8833095e100c90a800b00e90016208805b00c6000c7ec840501b2001423894d70a9214142c9858b106620e442887c710ea056479284b50262139c36d816502ae044c05c803b004905962c98fd908e21014855820d21c21894a7a86151fae1c8469085310aa6190a0acc41102c613348558537041a50da002cfd91a563f540028f2500fb0564257853b080a0f1c28281db106620c48ab872710a21f1c41485cf00f900167ea8fd9080a104402d8505106220a4002815704e611741d8803b0b1608e2002c05b000a42aa09fc2e302d5001601d8ded000a08e2082c63f027d036603180031fb2101402d8ebd01b23f5413b931481b3018c0018ebd00523f64202853b095e02dc98881052659018e001806307924f9c23a805f285a5294208805b02ca02dc053818d01b1041e76482e31d89018e031809e81bb44b41d8409f87924f9c0b08165016d018ea5284d501fa041c06e863f00421d142ab83c913de4f9c858941117d640ec04f806316b90376083803d07ea1044678835f0792037406d90b0820f02dc1e494fa80b30fcc2ee923d064900160d593688007041c02c800325ee000400241b79c0206a60fa8e0c800b3814002800903ee39ba002ce050a9204ec44a8004831f0004738400580020c4c7164003820e4bdc0838059000a52940db821b031e07dc02d90b302ae00247438e2303224c44001937f0f961f1c41b81a8831f016c10d90b302ae00247058dfb1c1a100c2e69156800b041c02c81cb000a383ca5284d5031e3a240a98e8a800b529426a818f03a21354ab68cd90a9200147438e2302b2073c001937f0f9620dc3cc41d1816638320e5c107036f016c06c92c7064506a642c836482ab04dc7114111a8ca06242c29272800b101404780050131034e44b841100b6044202cc10701a6055402c40c38daa030a0c7c3c927ce11d44f794a5082206a41e489ef211242ac10b818e8223044405341a982d20a442d285690cca498a06dc3f30b0a036a0c7c3f3248e15a42ff415587924f9c23a89ef294a181c01f8453072a158c0aa90a902d20a442d24155879227bc303803f08a60e542b193572155044614b80f3076216942b4829881bb0f240db4059a5ee0d7c059800f25ee037477880dd0f3220d43d583fd001620c41f98c9f0fd23bbc921841500b1036e939822881a7041c069818f0222036c0aa41a78ff63ada0d1c12b0262115c7514155879227bc97b8593078e202c41c879b02de3ada088c15525ee04420aad4a504de05520c7c0d3020e000406d92f71de50166107805881a7041c0c781a301b6034c02d94a7079252944f78593078e202c41c879b02de3aca0d1c10701b6063c97b819d8002072a0c7c009031e016ca5380db033a034e10d80d2833b529478440d3878e1524201949d106220a41e480d2832314ec20187b10f6620a4419836f01a5063e004800101b64bdc7784185880614ec94940138bce004c050416f8386487a0aad34f214104469a78f0e820f0444083808d02a90586208805b08ea11c40534155801e02c420284d524f62d449838161096a0554821855f112e174c163815705a222dc91f920a82c33cd40fa8f4882ab152420285cb02f2509c8ab88c31066055c0ac8851112e346c8208553208d05262028505106620d43ec87ab00162032046c0b1007605040464111820e0444058800102aa07c40a4415581622a240f8930720c1052682280091b1d044605880011f262a247c44107820e04440008edd080a380c7558505106220d43d5880d0016052476694eb1dc611c40ef81371d2d0526419840529d60ab47714111820e3aac773800903e23b92083c0db1c5600bc0838e67080a0c52083c00904123992071c8a528d9037620290c481b7187c98940c981b64462061c6d70235025e0378557012d02fe20a804f07f602bc97591ad1da208848d791cb03560322051c4cd031d02060008ce51f3101be32280090c8501562bb8692809b000402640218186028c0108fed00023f8c0778c088043008406180a31fda1394763805500de391c1298f2f181215542258df50ab5) (q (ReplayFast.packedGroup 6 0x153c04f82b1009219640de405f882a0292012c00506be00340a8805b19e210540fb80b3004a010610d92cd29ae1684076826b251e0972012c1f11d6d003600693bb0abd003602d8cf1082a07dc059800d04364b34a6b859f0b4203b404f847100f900360fa8ed8800b0014001802d07860dc4000805f001a002487691e7294e36c46da815720e601040129077080614ec25792dd106620c441a8813060a1fe441487ab070e175428c93b5086a10cc41380e71096119a012d0ed0002479c00480b107860e040b18f53017a157c1688078801b017c00280b100060f0c1af8025001a02ac9838001012641f2055c02500a302c4208805b19e200ec0288094812700040cf9076801b0094000800d20e205fc2be8f98801b02c40069307213900360588025001a02ac1fd936b028e034a006c0b1268a085c208805b14e2225c0128c490002548405a815f01720fec049811d023615a44f783b10912120c006810101fe093205cc1fd1f5d02d6058803b0129009600080b107860304012927b29464c1c2af907d230a13fc7a940258162030405e80b100b654fc983855f016a00ec01240b583da3eea012c05b082a0dc420294d70b164ab46ef802510663c8405c80b4818302c498380ab2139017e00280b1017a017c0024051823e104402d803b028203046d38239258e014204ac05b0822225c05380f3060e068202fc1f103ea08ca002c00300be001411f800903ee0252002c00300be086c004802d07860dc4000800501960394855854902ae01546588cb51e12100ca6392dd0af615cc4198831106a204c41487ab070e061403b8433104e212c233804301f24ed202ac02d07860152072c00100120f0c7778403095e4b7441994d31de1032e004802d1e0652fc78040058002105c00480051de20296a6b859311223ad2002c0050002105c004802d07863c0c77694d72466436c2bb859307aa2064349886d0f3614e42a685ed0b823c1c36d86a9231101be25782e880bf017c001806f07861c7404a80a5019615f47d840cb8786457c0bf812b025a426422b8f62814b00040528ddf1f31029605280e50ae207bc0f98f7f1f5a062409f80ca81cb00b496240a5814a00b4a5640a588e210440528163099a422485595330a6e4fc42fe40a5805a03940c481ef13ca02947d940e59d2a05c2055cddf1f5d01be001802d00de02ac0728f0b05fe3ada072c3c30a9200047798411005a535c0d1859308e2077c75184b510a610d42198cbb005a0f0c75b94630afa070c0c388191022206c11380f50fb642f43d78007008a010c0cc81a724720a8c16440ab8002033420283c301ca152405593da81cb1044202837129ae11c42c9925d106620e443a85d31efa377c0ac8e9081bf35a477740cd9bbe3ab2055c8311bbe35a4759406f9e0a377c758405f800607dc3ce8f05000b436c8bb880a8007001402f8e3d015600f40018e4300024b2c71f405f800a017c06680091fae037c7ea80031fa63da40ea836d0af2070c5b1806f0aaa150c5ad40df80be001406680031fa602ac1fc80011f9e016c31140cd80be001414d800500be000c7e980ab019a3f5c1af8d2d01c63f547ec8543078e108c17184e5029e0cf2066cfd90bca502c7ea813f020902ae02f80051d7a07bc7b4405f80be4c6c02f8005000600047ef80ab269e3fd2055c0011fbe17940554063827e008202fc00500be002443e405f80be0014031800105da3daa031c06325d1017e002800303163b0a002c003000a017c73087a700be00146e6405fa5ee001402f80cd0002002406cce6f03ee3812066c003000a017c066818f001e02cc6368e051cde38b41f8835f22fa3664102901e819b0004736405f81de0014001920100bd03260e88e0e80bf017c00480c79d0207dc704405f80be4d3c740405f81663a0a002c0050162000c97b90e701990016002805f001227c203ec73900db153c107928f16f9017e002807d00020024001835f00be0324839806d20ee094c0638f52819307dc03e406d954e177c22583f11af64afc877405f8012016c67883c9285a017c064806d007e114c94780c1072a037c34885888193529400481f724023d84129909680fb0014001807d00124194772407d80fa48040008ead001200040f88ef0818f11641f8815a80fb002478180011dda0f1c1e494a513de3c042c9949d10721e6c0b78eb0800b000c1af800501ca000407b807d208a141441987b3223207dc82183f7024a04b438980d91e8501f6000810d082201f41e381f720c20fdc071905d04a652747a58833098e031c3d9811b24e64464386844d02562fea03ec001021a01f407180c901a205240908165aa6a36846638172829300a4129812d014a417a090cf47027e3d32068c63b0aaa0342064c3f7080a1044000810d0052032426380c70236176c2ee9273229e1c345fd8bb9025614e404c40c998760322071c3f70822038a03ec121029202cc82d813f00f9052620280290166416c2af854302720262090c4050822016c13b94d7013e107c2c9872113d620e207bc1ef1f1903967708c9b1dce003c0598edd1dca0f1c0728ee30a86108c1718ee90c7615540688ab281cb0fdc2088c9b01c71304025811b0bb6153c238914f0c920d8206cc44f2451027e2a7944480fb0124831400580060d7c002807d013e000406c80e30582) (ReplayFast.packedGroup 6 0x4cd2011c015004a001400183c10046031c19d871d03e23832011d43d001201247048e1f1d0604b40114049801201247078dfb0a92022a024c0092ada4d748af87b30ae220cc0c4857d00a9008e133915f13fa3a1200ac023009249f400a404980020014028800901b201440048015004a001400180490012016c10d82e70352002409c935d00cb1ecc41983c103ee0782028c001000a014470281f31c9d01460128005011e3964028802300ca0052047c005004a008c00a806503e6032203cc7bd1d1101961fb94c280a302cc2af4015804a008c3d38005014a0052024c2fb1c01005600280030092005470b8e010ffa028200ac0151c1e38947448065015500561b884050ba600540288dfb025e4b3a028c543080a00c40328098809300040118025000a0d7c0288e4f1cb202cc024855e80a300040118025000a000c1af80512336023a028c049019201949ae87b3106607dc9568e8a8047008c03c8025000a0d7c000831b006602d4058805b2a7e0142011c0050006008c70480312a7a4d743da8815012600249d78e8081273824741953d02e1008e03c8025000a000c01180010436024c7008e4f26ea016c0c882e70141024e10d8009000215240f98e0500b60b9c705805f8806017a011c00500060e040498e011cb200c420280232659024e03c8025000a000c04980b90462452c9488e0a8173001400193750f6620cc1e0807c812704f40008415099a058c05188a90a6e024c2388e04812710540b184cd0a6e024c238818e812700c42f7840504ce4cb404985531ce5024e20a8163099a0072047c18f016639ba03cc025000a024c03c8e5301624c1c0fa8e8080f3024c00280250006000403c80b106364c1c04791e7016b07d4737408f811e07d4711408f811e07d4745408f896a15240008371080a023c7378155112e1f4442781570d8a0602055c29f26b9024e0018005012602960049557036d024e0498e5303e63822049c3c1012637ec7128031080a4cb2049c549011634dc707408b86e21014982841c80fb152496e94ed083901e60da8e53025e387a02ac0551c6d0196099851080bf12bc1e094b11c19015671c84df1c6100960018117000a002472480031bbe389a002c0050006045c0128003000a002402f838109ca190c0234025804a0014004805f001a0154001802d0786053c9b0843106690096002805f0002015400183c3004a3afc7f0949d10661ecc9ae8ce702721c4c0624025800a002402f800d00aa000c01683c3016e0094032843126c101962aa8707268a016c20883f700122ee40324025a68a08342088009001a00b41e184e5004a3b2412b80a4804b00240069335004a4d84419810708621ecc9f5808b1e5a05cc06240658526029a02fc05500ca0a042ee85db000a13041fb800900020d7c03c8d350a9e017c8a790a680cb00240008055000a01947f280091a860d7c0714065800a02dc02a80030786019203cc05500ef00241af804880cb0024000835f0f7e019475f8f270aa204b413384e480cb13041fb84150236176c678889700b644b498c8065076101560028003022e001402a807900050156001800500aa01f407e8847018a00cc004800d27b620cc418813d012601dc79640938f8e002400683711efa174c16381151ff901f602a80050006211c0628009012601f420281ed1ee9024ea5180091e62377c789407d908e031400481ed1eea211c06285491a264f6a03bcd691e61015600280030786015403b8ec31d8a045ca4e8009106235a47644077800a01540018077022e01e60048ff71bbe3dba03bc3c3070201e40048077262901e61e1800d2629015600280b7000601e4761854900fa0154763407d800a00240008ebf081a44b4a6b4079847e01e4004811680f33fdc0008fdf00b654fc95680eb1e5501de20180ce801b10142018ffc800b00143d3800c80bf1304140841500bd010631d87070f2a15543008d0715d614042b281c4801b0014001802d07860d7c006800907ee466c000804110c201dc17c93db106620e441887b3102621d44168829070e0e24218857100f24d749f5812b0272020c25f8f3680f3000417c800910c23bbc7798ef50e46530474c81731d9e0d2c3ae85ad281d01de0048861000218ec03b8eef193e05fc2b88da28083466c0048411008201f4049825700f202961fb800907864f6c4198ce70f661c4c9ae93eb0272057479f40938786024c09f808b02d631940504093805a0f0c08587b310264d741c38389025604e421885710106179a03ec0090c7601dc2028079880607bc7db4041a336002403e828f0082338c75b40418012452c14793db078600b49b0824d086200248a580a900820b8c03c8ea4808319ec6548cad1d3e15cc25e804080fb466c67880091b4615c40bf827b1e1501e625d804080ef1c1c1e180d50a7227cc9ed405f8a9e06fc0ca8b2d24e5012667880e2801b000c002800d0786012402f80790806094c0bf949d0a8620cc4188829005a204c1c3867b09aa0dc403e8fcd02ae4f4c6888d150ae601dc0cb8519096e4a7a03ec57d1e4101e60f78fb480bf3c2463e817e809353c40fb8055051e01240fa80a080830dc450392ac804b087499a400d8002003401294b51de1009600085e2801b001420a800306be33c402d800d02a2009402f8079008207bc7dd40798c0e)))) (q (q (ReplayFast.packedGroup 6 0x3f4c75e80bf1a823f5409a8fcf064e4b7200ac0050006009c0008015007b35040204015804e000400383f7080a00140018edd25ca0f3477193e713de150c22e859321f221c442d9207002a3a5c38984c70089009e26a80050006015c0d88d410535005600281e71d99004e000800500061e643de903f25ca414a005c031000e0f0495692c5106615c43d98ce702ee4d7438387130be204e40094007800620bc00380051f2200140038015001607ec7724015800a001c117800280170014003800300023504821400783ee000c41781eb000e000c0028001002a35047e74007a0ca001600281e9004d00160018015004e002c003800500123fec8fb84031fea0c540178f72804f000c00a80050012009c2b0887c804f00140048003000e000496d8ef08017000c97280050012005401380010015009e0038003010a0014004800125ca013c9668ef11b6e02bc15b400783ee07ac0018015000e1584084400783ee000c96d819c800b000c8fb8005000e0004001805700863f7a003c00325b6000c0028057009a00040028003000e015c2028315005e09a2005c1f703d23f8a003c0050006015c96d82a71d7d0016013803d002a001c005909d000a425a01ed34f007a0054003800b00ea0c54017863f0042014409f8fba80a307a47fd403da69e002c001803d0ac23c3a01ec007002a002c00185610c7e018c784402786f6000a00ac0570005002e0f585e50006015c2b08007001a18fc07e84210042041c0058ffd02a63fda005c00300ae03f421082090bca00841718f70800f4b940014005827e18fc0104003800a000c0f580010016001c00a8e2c801700140018007001600040f28f9c8017009c005800500060004003822300a200f49df82de80a300140018001008307947c4400b800a000c00080070012002c0138f9f001200040fc88472035002e00280030002001c0208043000a000c00081e51f3650d441888350f56174c00587e88083009c00380050006000402180050006001c202800103ca14140208830808707947cc4041908e528c7bd81371e31009e0028003000e0004011c1e9054d001e00380ef004600140018025844621f2011d34f000d002e078800b2321001e0028003000e008c0f28f9080470014001801503ce211c7bc4015800a07940014007800a000c11181e9043d001600384f9004a005493d8001000a008c00380d8800b001c27c8004800f00240038041031e014402182d50086014401380070002010470d8e0502464faa028c043108e001c00080411c0a00c400488951cda34c49964043802a0104000800703ce393a020c041108e010c00480071cb2079c00a40278782009c956404380864c6c02040438082211c003805105fa010a028c051000e010401983c10a9210141b88cd929dd01460219383081a016c23883b10b260ecc202810e8087010442380148083001c0048023044602dc0208e0f00aa019472c871300be010c003805080cb002400380411c1e07fc011405f8012001c02080551906021407140558012001c0208e0f0046088c05b8e8326ea04ec2a487b70f661f544198055012206040be8e8f069a01e41cc850d08e2154c53580e70ab211a202ac023044602dc0ab8896808b052c54f4043876653ea020c0070082377c6fe404183d2008a003c00726360102003c007000a015402083f7000200b41e1800906e23bcc202933526c220c421881e71d9e1c4c0b98e990ba62b646bd8eee8083001c0028041108e000411182de8083001c02a800500020f0c00483711de63bb42029335106620c40f38ecf01be50f41558e98800f010c42380450086016c2088041000e015400282230786002478580b7268a52744198813284a0a4c2188173014d01166788007010a0112021c0072636010a022c00901c5010e002805500ca0106202824d0ae2001c1e1802d26c210c46b6805b08220f0c0029335107221d4419802d080a4d842188007044600241b881e70ba643e43fc8593095a0ec421f84710c86004a003c05f108e001c02a80091d6e0794002400780be211c0038005044606ba003c05f108e0f0c002802d080a4d842199335106a1eac41c88750fd620cc3e3805f00aa000411180b7268a225c10681570082071c0ea806700d608b40038045008603ec1a18175022627b40a18161142a119c4268c850ffd017e02f80050012079c0f28f8480cb00240f38ed880bf0194002840500be0f0c99a883910ea20c420883710066079c79d85d321f253dc2c994d70141019602f800500aa0b3202fc00507864cd441881e700be35a4050405f87864cd441c8875080a016c208847113c60ec202ac1e9000901264198ce70e26049a020c69b0d3a1852011c015004a0014001835f0046012402080551c1a07c419d4055808207bc19d404180aa382c0048e0f07ee04fc0208e1080ab1c4c1e080518012339c419949d266a3a22024c023002a00940028003009201447048e0b0a92017a028c003000a009400a80230092031c0018023000a01949ba4049809238241e08e0b0012383c1b8805080930f04018800900924dd48ba807c80a353ac03e40499cfe3a0c09f8e7f1d0a27f45ba4023804a0014001835f004601242388c37013e1ce4158833f0d46016c95a93a700d9012603b854f08e2016c80480c904ee07dc7458e2301d6) (ReplayFast.packedGroup 6 0x15cc21990bd21b2034c0ef807903e6037c0c480270a9634e436d85fd2112055c9bf80e1241602ec0e481bb059103ce01e805103de0152075c13b018d03761cb856f2475033e018800d056a002a00bc0170622037a04accf10b06438407585a50cba42ac14880f302d1022e19080d880df012400780c88087135402b8001010202540378044807b04840978a3503da00c201cc05b01b9005600a80390cc620bc07f4039802a015c01c8105000900e60f4801500ae022c0184015802a000498d8042802b00f401c80df002a49ec0f780ce8073041c01c8014809333c4024404b80960962083c03900ae041a07fd2db006d00e607f844f007204cc10280ce82674c6c07fc0010072114c01b882f00ae198c0f781f90009031e9ea935c806f00dc06380ff24f607bc0034131840a037a01cc03902620794045c057011504c602b8031007207a4006410783ce00c207fc1ed01bd00e601c8663105d00e601c803700ae031e0f280b4812714fc04c40918a7e02fa01cc03900ae0f3c90d89ff10f9022e0f7800480cf01f40078066808302cc0454001808200040638091022e07dc067806ba4f6017e0fa80de808703fc06340418082024c00480430002024401e810708e24e0c0ef83b300d604c451a80cf280a005201ec03d00be04be423808583ce037a02fc03d03d2033a020c00100860024042840b095e02441b885d307b21f2c02080cf108e037ca6a803300d5010602081e9007901060488009010a07cc06f8d691022017c020863b031215c417783b314d227bc870903b2a6d017e04883710012021420584af0ba61fe443783d910b61434023811d02ae503c844859900bd00060218001025e031c004934f020d04be00092f701ff07dc0674001807a04cc01e8001269e04ba000c001018e07ac01e400180be021401e8453155200540ea80010b06279c2cc8b6719722d4c5b584e303f607e456080ff019d04d610580de82670024097c1eb018d048e091811a824f0fb42ed85dd0be2549a092c33926a5048e1b0852d09961b3c08d4121908e037a08fc45303990076206801c823b12bc94241158e2606f2089c1c3001504462218de6821f038c00780c0821b07b4062410b81aa02cc06c410981b2003c028410780ae0214007805e80c7022c0078062820b0794006403b807e00ec00340ff829a037a07ec1f1001903ee263811a81f306b408d40a9898e046c98c80a881ef04c409d80cc803f143400f40f5899e506a079c3f3045103c61f9811081db0ce405140eb852e16949c640018002080a073c0010afd03960008a4081c7000484840df8002146a06cc0011df903560008efa81a7000468140cf8002381a066c0011d35032e0008efe819300046ec40c7800239e2062c0011f4d0306000906a817f000484540bd8002424a05cc0011fd902d60008fd0815f00047f740ab80023fa2053c0011ded0296000908481430004841409980023be204ac001211d024e0008e768123000472f408f80024132045c001211902160008e7a8107000484340818002425203fc0011eb101f60008f5a80f3000478d407780023d5a03ac0011ea901b60008f5c80d7000470e406780023d3a032c00120d9018e000906880bf0004735405580023e5a028c0011dd5013e0009066809b00047ee404980023692022c00120dd010e0008e748083000473e403d8002390201bc0011f1500d60008fa4806300047b6402780023eaa00ac0011c5d004e0008fa2801b0004757400b80023ea2003c0011dbd00160008ec08007328c000c00b0006004c02b800500620f0400a81e90002001c00480031fee3f9499692e50019005600580130006015c002801525ca0f0401880070012009c0fd8fb70806150c5ba81ff26c202642b88f85086204ac04140278782001c0048f7503823ff200ac00b000e0024009800300ae001400082c107823f9400a880f03fe4f34632901a802b001c1fb8085001210540df84c10aa2093a002c00300ae004c0058007001200140f48fd88027002c00a80010026009c0f28014804f000c02b800700123adc01a83fb015e02fca298094802b000c02b80070012198c7644013800e00240f28f9e8017004c0f48003004e4b9400a83c1002600c402b8405001603f420d8833102606cc38e8f6e8017000c01392e5002a015c0058012804f00541e080130006015c04380070e3a000495680491fbd00560018057009e10140038009000a00047e792e5079a10447ea93e71492150c3de845d106220a4903831d1e49004e01b8003004e088c00a8013080a001c00480bf1a8200046ef92ad0102060c7cd403780260f04001804f002a10140038009007a4b941e684111ba24f9c524841b08ba20cc41888131052518c18c9207006e08e4748403d80020332013c0150026001c00480050006009c96a80bf1a8204d407e8c7b106620c440994631ede35a47b84027802a004c202800300ae3b0c1e08549004e106a00ac0130006005401e8035277e35040008ddf05c100f600a8013080a000c0008ddf255a01047564015802a516c00140158006015c00983c1002a009e419881328c63a9a00ac00300ae325400383f7010a31eca4e854d1d8a064c2724013800a000c0138001007a001400a8003004e00042028edd002601061e6883900fe27ba013c00300ae00540038009000a)) (q (ReplayFast.packedGroup 6 0x44000800f017e006403f400f8006181c037835f0002004401b8013001e01dc09687b5102a1ec41b8801503e6037c00d80a1018e030a00dc003002a00a4389804b02a25582009c00300224fac0f78078801f00dc303806f06be000400587b90f6221d4015840b00060dc4208835f0022174c16c87a500ea12b41fb811b0bb617748a7843f00da011c3918127050a183a005c60700de000c00a835f0052007400580010032018a005c607001e006c00180870166043c037835f00163664098400f8006181c00e80870166043c00780150052174c00980d300c500ae0018015005200662e98013825a03ca000c015000600440008037006607dc00c802b27060ecc1cc80430ae2000c069857d002607cc23980de8087000c00a80290712206c3dd8043011100ce0158033001e000c020c08701cd00ce01b802b003a000c06d800100a61edc86c87b5102a000c02085fd0db600cc06f84730312013caa680448083000c02b8015005215c453483888003000c01b800103ee0102000c0370086005400180c70001010e20a8003010e004409580bb025a4b0403a40018c7600ac20a800b00024224021801280a74fac001404b878a0052021c16707ee13040d2809e8083000c0088019002900ce0f980028057002400f80650005006603f812d0031009e03c820900fd007e0fb80038006007c035927b021a037a00fc0030065003602d887b0792003402e400b8016003c02a401d8022019a006c287254d000e01e8003001203641af8109001e104400e80cb001a007c1fb827d0096192200fc009003d003601e8041014e024c04c801d019600240848011019a000c06c835f002a009c06f81890ae20034015804300d211bc07840438ba6029c205800706e235a49bd881108ba014c1c44027807a009a020c03d003a032c001835f01a2037c013c1ed00190076004803d0212004406680d90e8a00740ab802701324f042a2840b0e46530442c885d0f8e21d4a6a940f0ba6037c2c9800901b2102c0398115138201c2013c745001200f4084841101b2003c23880d3014e0fdc260854f02450076004803d021203640079089003a0024158801f81a6029a00ed34f008d0046008808d0082010c06580270012042400e8043011a009c00481090822036400f80df0022032c1a5804100060d7c0b180990a8a011c9e080dd0e462f4c03d8556803b422400e804680f70fdc0544043803e0392020c01f0372009c1f992c906be004400f808d004e0024037807b0082037c00a801b0086042403186e5095e026a03dc3f3082a058c26681110146046c19c80e1159a0162020c539020217bc0b180ec804f007c06f808d0106009c103800c804f04d400fc01f004e02c4a5381471495009e013801f001200ce07e80d4803f49ec00f816302ae00cc037802700220d7c06580d9021602642a287230816174c020803706e20594038c19b014d010606c80990816032c0568da1014e0f2408e89ef10ba164c2ba401f806601bc013801106be422444b80b10196042c00e8099008e02b400f401da11242ac2088011099a535c00e90e10bf900ce013801100ae042401980b126361f8431e83d114d2317c040801100c615142ab8bea804f009c0048034804f009c01ac1f700c9009e020806f004e052c01a80112782131c1af805707ee3684389817304c62a7c225848f0922113401b93e724e634c404080fb013a01ea020c027098e550201ac011082a058c2a781252319007620a94d7003a035c8554027812250f40438011002a155c08080270c7a029402080e9095e1c8c07186e10135009e00881010aae021c00a80c901ce00dc00783f3006a174c0f7802700aa4c4c39184110f6201c44e09492806b07bc01a4081802202f404040a58022029404040dd846e09049a240bd801e0112052c0b30179010602080be80230044052870b0dee05b206dc1f7021d029608c80108033031c062401181ee0054008803706e2006404680a5014e035404c800901b21fa440893d30019029600880370032005406480a501d60312064c371002a002404893130f621ed440a93d3018700d43f4800a812307bc0094019811a0062008c08d003200440048083811a0354032c1ef018900660fb80fc8023023400890a902160054014801b021e4c4405987b500ca1eac08990dc8023024406480f707e6020c00880db01861bd4661401186be032405683f30022006406180db888603d4241901281870d7c08f40ad87e610441e4806908de11ec06d838e8107024406483f301ee02341af808308220f24034846f00b2036c2ff408380c6006c073853f002a003c02893130ba61ec44dc94928037020c007804e80331bd426885dd0185004600886d124d5004692483f306be4cac3a18291043216a405680190022006c09483ed25a60372048c09101ef10540b185531521024631d8639011a02440fb810a8123035405280e3017e102c00a810f01224c4c03490890f6211740ab957a819301240078103019100be01792aa804b021c01240f3a1ea459a070c1630bde22a405140c381861b62069c0f300034b942388415007a02ec00080b7007102ee095845701ed000620a805b08e20ec426a803d25ca0004a5280370b2602ec448800c81774e0c23883b3294a00dc26a92e500024c4c8af901d018e1ec43db85710af6) (q (ReplayFast.packedGroup 4 0x4900800a8003003c000801300450006009801500c2005c0078049082200840008145174601ea000c00908220002010c019240200da00fc411002600540308017001e012400483f7015200060b08000802700f40108019006e037c077800f00160804060400f801e007c0018025007a017c0094025801e007c001803d0043006430d8036803f008400f83f524860c3c042401f802a003c00f808a804300dc00c803d0032002400a802d001e544406c400f801e0094007808700420052007c015000a082400980090c62003a00fc009003d008600481fb00410006000803880430004067401f800221f200ec001012d006e00080208033000408b4017800202da009c0010171004600080b4801f0004057400d800202aa005c00100990016000803080070014000c00300220004005807d0012009a005c00b0012000c00080408017007c062800b0436000c096801506be004400790ab018e023c229803f079200341ca942d06620cdc9a892bf0d22005a007c015003e0304001812d005d002e000801f01c5000600180870022181c059800b0002004c007807e80270f244f7801100d211bca52841100de0d7c1f9805924c6025454080f904f1003e001800b0002529404380b3002a00a400c80be8003181c0378003010e02cc00a835f0052) (ReplayFast.packedGroup 2 0x18035001e004c028801500c2005c9a28003003200ec0038001294a114c1e4801d13de0e543a28cbf0035000e0098005020a000a002c001001e07a4005800d269e005409d8037018e0012000c00106be00240088019001e007c0054009801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36122 : (runProg 6 (evenMask 217) (s36122,get4 s36122 0) p36122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s36122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7685,(R u1 Z3 1)⟩,⟨(R u22 Z1110 22),(R Z4771 u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1959 37),(R Z5783 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u86 86),Z6720,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z191,Z3854,Z7796,Z191⟩,⟨(R u91 Z1378 91),(R Z4892 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),Z6022,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),Z6871,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4208,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1530,Z5169,Z1530,Z1530⟩,⟨Z2376,(R (R Z6370 u82 82) u104 104),Z2376,Z2376⟩,⟨Z3195,Z7022,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4552,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1712,(R Z5555 u56 56),Z1712,Z1712⟩,⟨Z2561,Z6536,Z2561,Z2561⟩,⟨Z3307,(R Z7517 u82 82),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7707 u104 104),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),(R Z4819 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5841,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2841,Z6774,Z2841,Z2841⟩⟩,⟨⟨(R u71 Z343 71),Z3881,Z7846,(R u71 Z343 71)⟩,⟨(R u27 Z1396 27),(R Z5038 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),(R Z6070 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6929,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4284,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1564 27),Z5228,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2414,Z6449,Z2414,Z2414⟩,⟨Z3211,(R Z7317 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,(R Z5649 u56 56),Z1788,Z1788⟩,⟨Z2639,(R Z6569 u104 104),Z2639,Z2639⟩,⟨Z3340,(R Z7538 u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7736,Z88⟩,⟨Z1247,(R (R Z4845 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u108 Z2144 108),(R Z5869 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2909 u104 104),(R Z6821 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4020 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),Z6100,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R Z6974 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4428,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1606,Z5361,Z1606,Z1606⟩,⟨Z2443,Z6482,Z2443,Z2443⟩,⟨Z3262,Z7352,Z3262,Z3262⟩⟩,⟨⟨(R u52 Z1004 52),Z4671,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u52 Z1830 52),(R Z5703 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6600,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3433,Z7634,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7766,Z141⟩,⟨(R Z1328 u10 10),(R Z4867 u8 8),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2188,Z5983,Z2188,Z2188⟩,⟨(R u121 Z2940 121),Z6842,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4108 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1504,(R Z5134 u56 56),Z1504,Z1504⟩,⟨Z2345,Z6273,Z2345,Z2345⟩,⟨Z3172,Z6995,Z3172,Z3172⟩⟩,⟨⟨(R u71 Z764 71),Z4492,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1650,Z5403,Z1650,Z1650⟩,⟨Z2511,Z6512,Z2511,Z2511⟩,⟨Z3291,Z7385,Z3291,Z3291⟩⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),Z4732,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u101 Z1892 101),Z5755,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),Z6656,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3519,Z7655,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R Z7689 u104 104),(R u1 Z10 1)⟩,⟨(R u22 Z1114 22),(R Z4781 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z1970 37),Z5796,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,Z6725,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3861,(R Z7807 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),(R Z4897 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),Z6040,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z6876,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4228,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1538,Z5175,Z1538,Z1538⟩,⟨Z2380,(R Z6378 u82 82),Z2380,Z2380⟩,⟨Z3199,Z7028,Z3199,Z3199⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4568,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1735 u38 38),(R Z5583 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6546,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3311,(R Z7522 u82 82),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7718,(R u1 Z36 1)⟩,⟨Z1206,(R Z4827 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z5849 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2853,(R Z6795 u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3891,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2273 108),Z6081,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3052,(R Z6948 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z670 u69 69),(R Z4300 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1571 27),(R Z5264 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,Z6454,Z2424,Z2424⟩,⟨Z3233,(R Z7335 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z971 91),Z4628,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z5667,Z1812,Z1812⟩,⟨(R Z2645 u116 116),Z6578,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3352,(R (R Z7544 u82 82) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7742 u104 104),(R u1 Z103 1)⟩,⟨(R Z1251 u86 86),(R Z4853 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u74 Z2150 74),(R Z5898 u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2917 57),Z6827,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4032 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1461 21),Z5087,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2313 101),Z6245,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),Z6980,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z706,Z4444,Z706,Z706⟩,⟨Z1621,Z5377,Z1621,Z1621⟩,⟨(R u16 Z2450 16),Z6491,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3267,Z7359,Z3267,Z3267⟩⟩,⟨⟨(R u52 Z1009 52),Z4684,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u108 Z1846 108),Z5715,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2700,(R Z6609 u104 104),Z2700,Z2700⟩,⟨Z3445,Z7640,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z165,Z3799,(R Z7771 u104 104),Z165⟩,⟨(R Z1332 u10 10),(R Z4874 u8 8),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R Z2195 u44 44),Z5993,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2945 121),Z6847,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4124,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1508 22),Z5148,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2355 u38 38),Z6286,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,Z7000,Z3178,Z3178⟩⟩,⟨⟨(R Z773 u80 80),Z4508,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z5409,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2525 121),Z6521,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3295,(R Z7502 u82 82),Z3295,Z3295⟩⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),(R Z4746 u8 8),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u101 Z1898 101),Z5767,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u22 Z2762 22),Z6666,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3539,(R Z7661 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7695,(R u65 Z19 65)⟩,⟨(R u21 Z1150 21),(R Z4787 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5807 u56 56),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2829 u56 56),Z6730,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3868,(R Z7815 u104 104),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1387 91),(R Z4917 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z6048 u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),(R Z6918 u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4248,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1548 u86 86),Z5181,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2389,(R Z6389 u82 82),Z2389,Z2389⟩,⟨Z3203,Z7035,Z3203,Z3203⟩⟩,⟨⟨(R u22 Z894 22),Z4584,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1760,(R Z5594 u56 56),Z1760,Z1760⟩,⟨(R (R Z2593 u82 82) u116 116),Z6558,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3315,(R Z7528 u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7724,(R u1 Z42 1)⟩,⟨Z1233,(R Z4833 u8 8),Z1233,Z1233⟩,⟨Z2117,(R Z5853 u56 56),Z2117,Z2117⟩,⟨Z2857,(R Z6800 u82 82),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z382 71),(R Z3988 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1421 91),Z5072,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),Z6089,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3090 108),(R Z6953 u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z675 16),Z4380,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1585 91),(R Z5294 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,Z6458,Z2431,Z2431⟩,⟨Z3240,Z7341,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,(R Z5689 u56 56),Z1817,Z1817⟩,⟨(R u52 Z2651 52),Z6589,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3372,(R Z7555 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R Z7747 u104 104),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4857 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),Z5965,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2930 121),(R Z6831 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4048 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1494 u85 85),(R Z5111 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z6254,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R Z6984 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4460,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u16 Z1626 16),Z5383,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2464,Z6497,Z2464,Z2464⟩,⟨Z3274,Z7364,Z3274,Z3274⟩⟩,⟨⟨(R Z1036 u82 82),Z4700,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5736,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u37 Z2714 37),(R Z6619 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3469,(R Z7644 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z183,Z3822,Z7782,Z183⟩,⟨(R Z1355 u82 82),(R Z4883 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2201 108),(R Z5998 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z6854,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4160,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u22 Z1514 22),Z5154,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2365,(R Z6357 u82 82),Z2365,Z2365⟩,⟨Z3183,Z7006,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z784 16),Z4524,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5413 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2541,Z6525,Z2541,Z2541⟩,⟨Z3299,(R Z7507 u82 82),Z3299,Z3299⟩⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),(R Z4756 u8 8),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u101 Z1936 101),Z5774,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2781,Z6672,Z2781,Z2781⟩,⟨Z3566,(R Z7666 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7702,(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),(R Z4793 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2016,Z5814,Z2016,Z2016⟩,⟨Z2837,Z6769,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z3876,Z7835,(R u71 Z332 71)⟩,⟨(R u91 Z1391 91),Z4988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),Z6062,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6923,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4268,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1554 27),(R Z5188 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2404,(R Z6393 u82 82),Z2404,Z2404⟩,⟨Z3207,(R Z7311 u82 82),Z3207,Z3207⟩⟩,⟨⟨Z907,Z4596,Z907,Z907⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R u52 Z2600 52),Z6562,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3321,(R Z7533 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,Z7731,(R u65 Z65 65)⟩,⟨Z1237,(R Z4838 u8 8),Z1237,Z1237⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z5857 u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2894,(R Z6805 u82 82),Z2894,Z2894⟩⟩,⟨⟨Z406,(R Z4004 u8 8),Z406,Z406⟩,⟨(R u91 Z1425 91),Z5079,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),Z6094,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,(R Z6958 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z685 16),Z4412,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1592 91),(R Z5309 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2435,Z6469,Z2435,Z2435⟩,⟨Z3251,(R Z7345 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u52 Z996 52),(R Z4659 u56 56),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R u52 Z2661 52),Z6593,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3378,(R Z7560 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,Z7758,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4863 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2161 74),(R Z5974 u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2934 121),Z6837,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4088,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1499 u85 85),(R Z5123 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2336,(R Z6261 u104 104),Z2336,Z2336⟩,⟨Z3155,Z6990,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z728 16),Z4476,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1641,(R Z5393 u56 56),Z1641,Z1641⟩,⟨Z2488,(R Z6503 u104 104),Z2488,Z2488⟩,⟨Z3283,(R Z7374 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z1040 u116 116),(R Z4716 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5748 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2729 101),(R Z6624 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3489,Z7650,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3835,Z7789,Z187⟩,⟨(R u27 Z1368 27),(R Z4887 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2222,Z6007,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z6860 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4180,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1519,(R Z5161 u56 56),Z1519,Z1519⟩,⟨Z2372,(R Z6364 u82 82),Z2372,Z2372⟩,⟨Z3188,(R Z7011 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z793 16),(R Z4539 u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5529,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2554 52),Z6531,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3303,(R Z7512 u82 82),Z3303,Z3303⟩⟩,⟨⟨(R u22 Z1106 22),(R Z4762 u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1940 101),Z5778,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2796,Z6702,Z2796,Z2796⟩,⟨Z3574,Z7677,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7686,(R u1 Z5 1)⟩,⟨(R u22 Z1111 22),(R Z4776 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u37 Z1960 37),(R Z5784 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u86 86),Z6721,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z192,Z3858,(R Z7803 u104 104),Z192⟩,⟨(R u91 Z1379 91),(R Z4893 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),Z6024,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z6872,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4212,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1532,Z5171,Z1532,Z1532⟩,⟨Z2377,(R (R Z6371 u82 82) u104 104),Z2377,Z2377⟩,⟨Z3196,Z7024,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4556,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1726,(R Z5568 u56 56),Z1726,Z1726⟩,⟨Z2573,(R Z6538 u104 104),Z2573,Z2573⟩,⟨Z3308,(R Z7519 u82 82),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7709 u104 104),(R u65 Z33 65)⟩,⟨Z1201,(R Z4821 u8 8),Z1201,Z1201⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5843 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2843,Z6776,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z346 71),Z3882,Z7848,(R u71 Z346 71)⟩,⟨(R u27 Z1397 27),(R Z5053 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),(R Z6072 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6930,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4288,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1565 27),Z5237,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2415,Z6450,Z2415,Z2415⟩,⟨Z3219,Z7332,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1799,Z5656,Z1799,Z1799⟩,⟨(R Z2641 u116 116),(R Z6570 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3341,(R (R Z7540 u82 82) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,Z7738,(R u1 Z90 1)⟩,⟨(R Z1248 u86 86),(R Z4846 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2145 108),(R Z5870 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6823,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4023 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1430 91),(R Z5084 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),(R Z6237 u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3116 57),Z6976,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4432,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u16 Z1614 16),Z5363,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2444 16),Z6488,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3263,Z7353,Z3263,Z3263⟩⟩,⟨⟨(R u52 Z1005 52),Z4672,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1831,(R Z5704 u56 56),Z1831,Z1831⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6605 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3437,(R Z7635 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3773,Z7767,Z161⟩,⟨Z1329,(R Z4869 u8 8),Z1329,Z1329⟩,⟨(R Z2191 u44 44),Z5984,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2941 121),Z6843,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4112,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u22 Z1505 22),Z5135,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2348,Z6274,Z2348,Z2348⟩,⟨Z3173,Z6996,Z3173,Z3173⟩⟩,⟨⟨(R u71 Z765 71),Z4496,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1653 u80 80),(R Z5404 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2516 121),Z6513,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3292,Z7386,Z3292,Z3292⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4738 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1894 101),(R Z5757 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),Z6662,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z7691,(R u1 Z11 1)⟩,⟨(R u22 Z1115 22),(R Z4782 u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u37 Z1972 37),(R Z5798 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,Z6726,Z2821,Z2821⟩⟩,⟨⟨Z288,Z3863,(R Z7809 u104 104),Z288⟩,⟨(R u91 Z1383 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),(R Z6045 u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),Z6881,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4232,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1539,Z5177,Z1539,Z1539⟩,⟨Z2381,(R Z6380 u82 82),Z2381,Z2381⟩,⟨Z3200,Z7029,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z872 65),Z4572,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1737 u38 38),Z5587,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2590 u82 82) u116 116),Z6550,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3312,(R (R Z7523 u82 82) u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7720,(R u1 Z38 1)⟩,⟨(R u22 Z1212 22),(R Z4828 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u121 Z2102 121),Z5850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2854,(R Z6796 u82 82),Z2854,Z2854⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z3976 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6082,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u52 Z3063 52),(R Z6949 u82 82),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R u27 Z1572 27),Z5272,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,Z6455,Z2427,Z2427⟩,⟨Z3234,Z7337,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z973 91),Z4632,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1813,(R Z5668 u56 56),Z1813,Z1813⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,⟨Z3353,(R (R Z7545 u82 82) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7743 u104 104),(R u1 Z104 1)⟩,⟨(R Z1253 u86 86),(R Z4854 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2154 108),Z5946,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2924 57),Z6828,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4036 u8 8) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1467 21),Z5102,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2316 101),Z6246,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z6981,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z707,Z4448,Z707,Z707⟩,⟨(R u16 Z1622 16),(R Z5378 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u16 Z2451 16),Z6492,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3268,Z7360,Z3268,Z3268⟩⟩,⟨⟨Z1010,Z4688,Z1010,Z1010⟩,⟨Z1848,Z5716,Z1848,Z1848⟩,⟨(R u37 Z2703 37),(R Z6612 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,Z7641,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3811,(R Z7773 u104 104),(R Z166 u8 8)⟩,⟨(R u74 Z1345 74),(R Z4876 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2196,Z5994,Z2196,Z2196⟩,⟨Z2946,(R Z6848 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4140,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u22 Z1509 22),Z5150,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2358,Z6288,Z2358,Z2358⟩,⟨Z3180,(R Z7001 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z778 16),Z4512,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1657 u80 80),Z5410,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2529 121),Z6522,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3296,(R Z7503 u82 82),Z3296,Z3296⟩⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),(R Z4748 u8 8),(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u101 Z1899 101),(R Z5770 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u22 Z2771 22),Z6668,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3550,(R Z7662 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7696,(R u65 Z21 65)⟩,⟨(R u21 Z1152 21),(R Z4789 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),(R Z5811 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2830 u56 56),(R Z6765 u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3873,(R Z7816 u104 104),(R (R Z297 u69 69) u86 86)⟩,⟨(R u91 Z1388 91),Z4934,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),Z6054,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),Z6920,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4252,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1550 u86 86),(R Z5183 u56 56),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2392,(R Z6390 u82 82),Z2392,Z2392⟩,⟨Z3204,(R Z7308 u82 82),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z896 22),Z4587,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1761,Z5596,Z1761,Z1761⟩,⟨Z2594,Z6559,Z2594,Z2594⟩,⟨Z3316,(R Z7529 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z7725,(R u1 Z45 1)⟩,⟨Z1234,(R (R Z4834 u8 8) u56 56),Z1234,Z1234⟩,⟨Z2122,Z5854,Z2122,Z2122⟩,⟨Z2858,(R Z6801 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z385 71),(R Z3996 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1422 91),Z5074,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),Z6090,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3094 108),(R Z6954 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z679,Z4384,Z679,Z679⟩,⟨(R u91 Z1586 91),Z5297,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2432,Z6459,Z2432,Z2432⟩,⟨Z3241,Z7342,Z3241,Z3241⟩⟩,⟨⟨(R u91 Z982 91),Z4648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨(R u52 Z2655 52),Z6590,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3373,(R Z7556 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,Z7754,(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4858 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z5966,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2931 121),Z6833,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4052,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1495 u85 85),Z5112,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2325,Z6257,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z6986,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z717,Z4464,Z717,Z717⟩,⟨Z1628,Z5385,Z1628,Z1628⟩,⟨(R u108 Z2467 108),Z6498,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3276,Z7367,Z3276,Z3276⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4704,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),Z5737,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6620 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3470,Z7646,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z184,Z3823,Z7784,Z184⟩,⟨(R u27 Z1362 27),(R Z4884 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2203 108),(R Z6000 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),Z6855,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1515 22),Z5155,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2367,(R Z6358 u82 82),Z2367,Z2367⟩,⟨Z3184,Z7007,Z3184,Z3184⟩⟩,⟨⟨(R u16 Z787 16),Z4528,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5414 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2544 52),Z6526,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3300,(R Z7509 u82 82),Z3300,Z3300⟩⟩,⟨⟨(R u22 (R u21 Z1103 21) 22),(R Z4758 u8 8),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u101 Z1937 101),(R Z5775 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2784,Z6678,Z2784,Z2784⟩,⟨Z3569,Z7673,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7703,(R u65 Z26 65)⟩,⟨(R u71 Z1184 71),(R (R Z4795 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5819 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2838,Z6770,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z334 71),Z3878,Z7836,(R u71 Z334 71)⟩,⟨(R u91 Z1393 91),(R Z5017 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2266 108),Z6064,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,Z4272,Z647,Z647⟩,⟨(R u27 Z1558 27),(R Z5189 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2405,(R Z6394 u82 82),Z2405,Z2405⟩,⟨Z3208,(R (R Z7312 u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨Z1773,Z5616,Z1773,Z1773⟩,⟨(R u52 Z2601 52),Z6564,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3326,(R Z7534 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3696,Z7732,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1244,(R Z4839 u8 8),Z1244,Z1244⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5859 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2900,Z6818,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z417 1),(R Z4008 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1426 91),Z5080,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z6095,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z6971,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4416,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1596 91),Z5312,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2437,Z6470,Z2437,Z2437⟩,⟨Z3258,Z7347,Z3258,Z3258⟩⟩,⟨⟨(R u52 Z999 52),(R Z4660 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1824 52),(R Z5698 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2662 52),Z6594,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3380,(R Z7564 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7760,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4864 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2162 74),(R Z5976 u82 82),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),Z6838,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4096,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1500,Z5128,Z1500,Z1500⟩,⟨Z2339,(R Z6264 u104 104),Z2339,Z2339⟩,⟨Z3158,Z6991,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z734 16),Z4480,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1643,Z5397,Z1643,Z1643⟩,⟨(R u57 Z2490 57),(R Z6504 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3288 u56 56),(R Z7375 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z4720 u56 56),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1889 101),(R Z5749 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2732 101),(R Z6625 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3495,Z7651,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z188,Z3837,Z7790,Z188⟩,⟨(R u27 Z1369 27),(R Z4888 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2250 108),Z6009,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),(R Z6861 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4184,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u22 Z1520 22),Z5162,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2373,(R Z6366 u82 82),Z2373,Z2373⟩,⟨Z3192,(R Z7013 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z796 16),(R Z4540 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5538 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2555 52),Z6532,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3304,(R Z7513 u82 82),Z3304,Z3304⟩⟩,⟨⟨(R u22 Z1107 22),(R (R Z4764 u8 8) u56 56),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1941 101),(R Z5779 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,Z6715,Z2800,Z2800⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7687,(R u1 Z7 1)⟩,⟨(R u22 Z1112 22),(R Z4777 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z1961 37),(R Z5785 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u86 86),Z6722,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z193,Z3859,(R Z7805 u104 104),Z193⟩,⟨(R u91 Z1380 91),(R Z4895 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z6037,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),Z6873,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4216,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1533,Z5172,Z1533,Z1533⟩,⟨Z2378,(R (R Z6372 u82 82) u104 104),Z2378,Z2378⟩,⟨Z3197,Z7025,Z3197,Z3197⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4560,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1733 u38 38),Z5569,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2584,(R Z6540 u104 104),Z2584,Z2584⟩,⟨Z3309,(R Z7520 u82 82),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R Z7710 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u22 Z1202 22),(R Z4823 u8 8),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u57 Z2067 57),(R Z5847 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2845,Z6777,Z2845,Z2845⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3883,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1398 27),Z5057,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2271 108),Z6078,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6931,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4292,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1566 27),Z5251,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2418,Z6451,Z2418,Z2418⟩,⟨Z3220,Z7333,Z3220,Z3220⟩⟩,⟨⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1801,(R Z5659 u56 56),Z1801,Z1801⟩,⟨(R Z2642 u116 116),(R Z6572 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3343,(R (R Z7541 u82 82) u104 104),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7739,(R u1 Z91 1)⟩,⟨(R Z1249 u86 86),(R Z4847 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5871 u56 56),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6824,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4024 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨(R u101 Z2310 101),(R Z6238 u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z6977,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4436,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u16 Z1616 16),Z5375,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2445 16),Z6489,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3264,Z7356,Z3264,Z3264⟩⟩,⟨⟨(R u52 Z1007 52),Z4676,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u52 Z1834 52),Z5711,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6606 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3793,Z7768,(R Z163 u8 8)⟩,⟨(R Z1330 u10 10),(R Z4870 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2193 u44 44),Z5986,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),Z6845,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,(R Z5144 u56 56),Z1506,Z1506⟩,⟨(R Z2351 u38 38),Z6282,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,Z6998,Z3174,Z3174⟩⟩,⟨⟨(R u71 Z768 71),(R Z4500 u56 56),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1654,Z5405,Z1654,Z1654⟩,⟨(R u121 Z2519 121),Z6514,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,Z7387,Z3293,Z3293⟩⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),(R Z4744 u8 8),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u101 Z1895 101),Z5759,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z6664,Z2753,Z2753⟩,⟨Z3524,Z7658,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,Z7692,(R u1 Z16 1)⟩,⟨Z1148,(R Z4783 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z5799,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,Z6728,Z2824,Z2824⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3864,(R Z7810 u104 104),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z1384 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),(R Z6046 u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),Z6882,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,(R Z4240 u56 56),Z618,Z618⟩,⟨Z1542,Z5178,Z1542,Z1542⟩,⟨Z2382,(R Z6382 u82 82),Z2382,Z2382⟩,⟨Z3201,Z7030,Z3201,Z3201⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4576 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1752,Z5590,Z1752,Z1752⟩,⟨(R (R Z2591 u82 82) u116 116),Z6552,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3313,(R Z7525 u82 82),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7721,(R u1 Z39 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4829 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z5851,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2855,(R Z6797 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z3980 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1403 27),(R Z5069 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,Z6083,Z2276,Z2276⟩,⟨(R u52 Z3070 52),(R Z6950 u82 82),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u16 Z673 16),Z4308,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1580 91),(R Z5273 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2429,Z6456,Z2429,Z2429⟩,⟨Z3237,Z7338,Z3237,Z3237⟩⟩,⟨⟨(R u91 Z977 91),(R Z4636 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u52 Z2649 52),Z6582,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3355,(R Z7552 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3724,(R Z7745 u104 104),(R Z113 u7 7)⟩,⟨Z1254,(R (R Z4855 u8 8) u56 56),Z1254,Z1254⟩,⟨(R u108 Z2155 108),Z5954,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2928 57),Z6829,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4040 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1470,Z5105,Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z6249,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z6982,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4452,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u16 Z1623 16),Z5379,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2455 16),Z6494,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3270,Z7361,Z3270,Z3270⟩⟩,⟨⟨Z1021,Z4692,Z1021,Z1021⟩,⟨(R u108 Z1853 108),(R Z5721 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6617 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3449,Z7642,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3816,(R Z7774 u104 104),(R Z167 u8 8)⟩,⟨(R u74 Z1349 74),(R Z4880 u8 8),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2197 108),Z5996,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),Z6850,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4148,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1511 22),Z5151,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2359,(R Z6354 u82 82),Z2359,Z2359⟩,⟨Z3181,Z7003,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z780 16),Z4516,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1658 u80 80),Z5411,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2532 121),Z6523,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3297,(R (R Z7504 u82 82) u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),(R Z4752 u8 8),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u101 Z1901 101),Z5772,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6669,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3563,(R Z7664 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7697 u104 104),(R u65 Z22 65)⟩,⟨(R Z1173 u7 7),(R Z4791 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5812 u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2831 u56 56),Z6767,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3874,(R Z7817 u104 104),(R (R Z298 u69 69) u86 86)⟩,⟨(R u91 Z1389 91),Z4966,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),Z6056,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,Z6921,Z2998,Z2998⟩⟩,⟨⟨(R Z642 u5 5),Z4260,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1551 u86 86),Z5184,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2401,(R Z6391 u82 82),Z2401,Z2401⟩,⟨Z3205,(R Z7309 u82 82),Z3205,Z3205⟩⟩,⟨⟨Z898,Z4588,Z898,Z898⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨(R u52 Z2595 52),Z6560,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3317,(R Z7530 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,Z7726,(R u65 Z62 65)⟩,⟨Z1235,(R Z4835 u8 8),Z1235,Z1235⟩,⟨Z2134,Z5855,Z2134,Z2134⟩,⟨Z2887,(R Z6803 u82 82),Z2887,Z2887⟩⟩,⟨⟨Z391,(R Z4000 u8 8),Z391,Z391⟩,⟨(R u91 Z1423 91),Z5076,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),Z6091,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3097 108),(R Z6956 u82 82),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z680,Z4396,Z680,Z680⟩,⟨(R u91 Z1590 91),(R Z5307 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2433,Z6460,Z2433,Z2433⟩,⟨Z3245,Z7343,Z3245,Z3245⟩⟩,⟨⟨Z985,Z4652,Z985,Z985⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨(R u52 Z2656 52),Z6591,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3375,(R Z7558 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,Z7756,(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4861 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5968,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2932 121),Z6834,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4060,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1496,Z5116,Z1496,Z1496⟩,⟨Z2329,Z6258,Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z6987,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4468,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1634,(R Z5386 u56 56),Z1634,Z1634⟩,⟨(R u108 Z2473 108),(R Z6501 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3277,(R Z7371 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4708,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1880 37),(R Z5739 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6621 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,Z7647,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z185,Z3824,Z7786,Z185⟩,⟨(R u27 Z1365 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2205 108),Z6005,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),(R Z6857 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4168,Z560,Z560⟩,⟨(R u22 Z1517 22),Z5156,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2368,(R Z6360 u82 82),Z2368,Z2368⟩,⟨Z3186,Z7008,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z789 16),Z4532,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5509,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2551,Z6529,Z2551,Z2551⟩,⟨Z3301,(R Z7510 u82 82),Z3301,Z3301⟩⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),(R Z4759 u8 8),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1938 101),Z5776,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2790,Z6681,Z2790,Z2790⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7704,(R u65 Z27 65)⟩,⟨(R u71 Z1193 71),(R Z4796 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5829,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2839,(R Z6771 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z335 71),Z3879,Z7840,(R u71 Z335 71)⟩,⟨Z1394,Z5020,Z1394,Z1394⟩,⟨(R u108 Z2267 108),Z6066,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6926,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z648,Z4276,Z648,Z648⟩,⟨(R u27 Z1559 27),Z5190,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2406,(R Z6396 u82 82),Z2406,Z2406⟩,⟨Z3209,(R Z7314 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,(R Z5634 u56 56),Z1786,Z1786⟩,⟨(R u52 Z2604 52),Z6566,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3337,(R Z7536 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R Z7733 u104 104),(R u65 Z68 65)⟩,⟨Z1245,(R Z4842 u8 8),Z1245,Z1245⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5863 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6819,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4012 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1427 91),Z5081,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),Z6096,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3110 57),Z6972,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4420,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1597 91),Z5353,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,Z6473,Z2438,Z2438⟩,⟨Z3259,Z7350,Z3259,Z3259⟩⟩,⟨⟨Z1001,Z4664,Z1001,Z1001⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u52 Z2663 52),Z6596,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3410,(R Z7565 u82 82),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3755,Z7761,(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4865 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z5981,Z2170,Z2170⟩,⟨(R u121 Z2938 121),Z6839,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4100,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1501,Z5131,Z1501,Z1501⟩,⟨Z2341,Z6269,Z2341,Z2341⟩,⟨Z3161,Z6992,Z3161,Z3161⟩⟩,⟨⟨(R Z750 u7 7),Z4484,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1645,(R Z5399 u56 56),Z1645,Z1645⟩,⟨(R u57 Z2493 57),Z6509,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3289 u56 56),(R Z7376 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z4724,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1890 101),Z5752,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),Z6654,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3509,(R Z7652 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z189,Z3840,Z7794,Z189⟩,⟨(R u27 Z1372 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),Z6010,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),(R Z6862 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4188,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1527,Z5165,Z1527,Z1527⟩,⟨Z2374,(R Z6368 u82 82),Z2374,Z2374⟩,⟨Z3193,(R Z7014 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4544,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5547 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2557 52),Z6533,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3305,(R (R Z7514 u82 82) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u22 Z1108 22),(R Z4765 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1957 u104 104),Z5780,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2801 u86 86),(R Z6717 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,Z7680,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7688,(R u1 Z9 1)⟩,⟨(R u22 Z1113 22),(R Z4778 u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1969 37),Z5788,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R Z6723 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3860,(R Z7806 u104 104),Z247⟩,⟨(R u91 Z1381 91),(R Z4896 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z6038,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z6875,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4220,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1536,(R Z5174 u56 56),Z1536,Z1536⟩,⟨Z2379,(R Z6377 u82 82),Z2379,Z2379⟩,⟨Z3198,Z7026,Z3198,Z3198⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4564,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1734 u38 38),(R Z5582 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2588 u116 116),Z6545,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3310,(R Z7521 u82 82),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7711 u104 104),Z35⟩,⟨(R u22 Z1203 22),(R Z4826 u8 8),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u121 Z2093 121),(R Z5848 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,(R Z6794 u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3885,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1399 27),Z5060,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2272 108),Z6080,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6947 u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4296,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1570 27),Z5257,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2421,Z6452,Z2421,Z2421⟩,⟨Z3225,Z7334,Z3225,Z3225⟩⟩,⟨⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1811,Z5661,Z1811,Z1811⟩,⟨(R Z2644 u116 116),Z6577,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3351,(R (R Z7543 u82 82) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7740,(R u1 Z92 1)⟩,⟨(R Z1250 u86 86),(R Z4852 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2148,Z5878,Z2148,Z2148⟩,⟨(R u57 Z2915 57),Z6826,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4028 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),Z5086,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),(R Z6240 u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z6979,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z705,Z4440,Z705,Z705⟩,⟨(R u16 Z1620 16),Z5376,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2449,Z6490,Z2449,Z2449⟩,⟨Z3265,Z7357,Z3265,Z3265⟩⟩,⟨⟨(R u52 Z1008 52),(R Z4680 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1837 52),(R Z5713 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6608 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3443,Z7638,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3795,(R Z7770 u104 104),(R Z164 u8 8)⟩,⟨(R Z1331 u10 10),(R Z4871 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2194 u44 44),Z5990,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),Z6846,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,Z5147,Z1507,Z1507⟩,⟨(R Z2353 u38 38),Z6285,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,Z6999,Z3175,Z3175⟩⟩,⟨⟨(R u71 Z770 71),Z4504,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1655 u80 80),(R Z5408 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2523 121),Z6516,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3294,(R Z7501 u82 82),Z3294,Z3294⟩⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),(R Z4745 u8 8),(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u101 Z1896 101),Z5760,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,Z6665,Z2758,Z2758⟩,⟨Z3536,Z7659,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,Z7694,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1149 21),(R Z4785 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1996 101),Z5805,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2827 u56 56),Z6729,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z7811 u104 104),(R Z295 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),(R Z6047 u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),Z6883,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4244,Z621,Z621⟩,⟨Z1545,Z5180,Z1545,Z1545⟩,⟨Z2388,(R Z6384 u82 82),Z2388,Z2388⟩,⟨Z3202,Z7034,Z3202,Z3202⟩⟩,⟨⟨Z887,Z4580,Z887,Z887⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨(R Z2592 u82 82),Z6557,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3314,(R Z7526 u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7722,(R u1 Z41 1)⟩,⟨Z1232,(R Z4831 u8 8),Z1232,Z1232⟩,⟨Z2112,Z5852,Z2112,Z2112⟩,⟨Z2856,(R (R Z6798 u82 82) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z380 71),(R Z3984 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1404 27),Z5070,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),Z6084,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3075 u44 44),(R (R Z6951 u82 82) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z674 16),Z4312,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1584 91),Z5276,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2430,Z6457,Z2430,Z2430⟩,⟨Z3239,Z7340,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1815,(R Z5676 u56 56),Z1815,Z1815⟩,⟨(R u52 Z2650 52),Z6584,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3359,(R Z7554 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3742,(R Z7746 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4856 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5956,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2929 57),Z6830,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4044 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1483,Z5108,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z6250,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z6983,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4456 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u16 Z1625 16),Z5381,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u108 Z2462 108),Z6496,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3271,(R Z7362 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z1032,(R Z4696 u56 56),Z1032,Z1032⟩,⟨(R u108 Z1859 108),(R Z5734 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 Z2712 37),(R Z6618 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3463,Z7643,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3820,(R Z7775 u104 104),Z175⟩,⟨(R u74 Z1352 74),(R Z4882 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2198 108),(R Z5997 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z6853,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4152,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,(R Z5153 u56 56),Z1513,Z1513⟩,⟨Z2361,(R Z6356 u82 82),Z2361,Z2361⟩,⟨Z3182,Z7004,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z783 16),Z4520,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1659,(R Z5412 u56 56),Z1659,Z1659⟩,⟨Z2537,Z6524,Z2537,Z2537⟩,⟨Z3298,(R Z7506 u82 82),Z3298,Z3298⟩⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),(R Z4755 u8 8),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5773,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2780,Z6670,Z2780,Z2780⟩,⟨Z3564,(R Z7665 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7700,(R u65 Z23 65)⟩,⟨(R u71 Z1180 71),(R Z4792 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5813 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2834,Z6768,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z331 71),Z3875,Z7834,(R u71 Z331 71)⟩,⟨(R u91 Z1390 91),Z4979,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z6060,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2999,Z6922,Z2999,Z2999⟩⟩,⟨⟨(R Z643 u5 5),Z4264,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1552 u86 86),(R Z5187 u56 56),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2403,(R Z6392 u82 82),Z2403,Z2403⟩,⟨Z3206,(R Z7310 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R u22 Z901 22),Z4592,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨(R u52 Z2597 52),Z6561,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3319,(R (R Z7531 u82 82) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3692,Z7730,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1236,(R Z4837 u8 8),Z1236,Z1236⟩,⟨(R Z2138 u44 44),Z5856,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2889,(R Z6804 u82 82),Z2889,Z2889⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4003 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1424 91),Z5078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2287 37),Z6092,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3100 u116 116),(R Z6957 u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z681,(R Z4408 u56 56),Z681,Z681⟩,⟨(R u91 Z1591 91),(R Z5308 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2434,(R Z6461 u104 104),Z2434,Z2434⟩,⟨Z3246,Z7344,Z3246,Z3246⟩⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨(R u52 Z1821 52),Z5693,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2657 52),Z6592,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3376,(R Z7559 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,Z7757,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4862 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,(R Z5973 u82 82),Z2160,Z2160⟩,⟨(R u121 Z2933 121),Z6836,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4084,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1498 u85 85),Z5120,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2335,Z6260,Z2335,Z2335⟩,⟨(R u121 Z3150 121),Z6989,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨Z1636,Z5388,Z1636,Z1636⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3280,(R Z7372 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z4712 u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),(R Z5747 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6622 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3475,Z7649,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z186,Z3833,Z7788,Z186⟩,⟨(R u27 Z1367 27),(R Z4886 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2207,Z6006,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R Z6858 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,(R Z4176 u56 56),Z565,Z565⟩,⟨(R u22 Z1518 22),Z5159,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2371,(R Z6362 u82 82),Z2371,Z2371⟩,⟨Z3187,(R Z7010 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z790 16),Z4536,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5510,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2553 52),Z6530,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3302,(R Z7511 u82 82),Z3302,Z3302⟩⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),(R Z4761 u8 8),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1939 101),Z5777,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2791,Z6682,Z2791,Z2791⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7706 u104 104),(R u65 Z31 65)⟩,⟨(R u71 Z1194 71),(R Z4813 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5834 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2840,Z6773,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z336 71),Z3880,Z7841,(R u71 Z336 71)⟩,⟨(R u27 Z1395 27),Z5024,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2268 108),Z6068,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6927,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z660,Z4280,Z660,Z660⟩,⟨(R u27 Z1560 27),(R Z5204 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2407,(R Z6400 u82 82),Z2407,Z2407⟩,⟨Z3210,(R Z7315 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u27 Z945 27),(R Z4608 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨Z2632,Z6568,Z2632,Z2632⟩,⟨Z3339,(R Z7537 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3708,Z7735,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1246,(R Z4843 u8 8),Z1246,Z1246⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5864 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6820,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4016 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1428 91),Z5082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z6098,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3111 57),Z6973,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z691,Z4424,Z691,Z691⟩,⟨(R u91 Z1598 91),(R Z5359 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u16 Z2439 16),Z6474,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3260,Z7351,Z3260,Z3260⟩⟩,⟨⟨(R u52 Z1002 52),Z4668,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1828 52),(R Z5702 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2667 52),Z6598,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3432,Z7633,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7762,(R u65 Z130 65)⟩,⟨Z1307,(R Z4866 u8 8),Z1307,Z1307⟩,⟨Z2181,Z5982,Z2181,Z2181⟩,⟨(R u121 Z2939 121),(R Z6840 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4104,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u22 Z1502 22),Z5132,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3170,(R Z6993 u104 104),Z3170,Z3170⟩⟩,⟨⟨(R u71 Z761 71),Z4488,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1647,Z5401,Z1647,Z1647⟩,⟨(R u57 Z2499 57),Z6510,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3290 u56 56),Z7383,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z4728,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u101 Z1891 101),Z5754,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),Z6655,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3514,Z7654,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z190,Z3841,Z7795,Z190⟩,⟨(R u27 Z1377 27),(R Z4891 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),Z6018,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z6869,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4200,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1529,(R Z5168 u56 56),Z1529,Z1529⟩,⟨Z2375,(R (R Z6369 u82 82) u104 104),Z2375,Z2375⟩,⟨Z3194,(R Z7015 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z800 16),Z4548,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5550,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,Z6534,Z2560,Z2560⟩,⟨Z3306,(R Z7516 u82 82),Z3306,Z3306⟩⟩,⟨⟨(R u22 Z1109 22),(R Z4766 u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1958,Z5782,Z1958,Z1958⟩,⟨(R Z2802 u86 86),Z6719,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3579,Z7681,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36122 ok36122)
