import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s15736 : Store4 := (node (node (node (node (node (lf 57349) (lf 9224227824150620029082) (lf 991351) (lf 8265006138411358617658)) (node (lf 5838725143) (lf 745551) (lf 3326217) (lf 135805658841168)) (node (lf 8191210140077751713934) (lf 12839492374438441861148) (lf 3195229) (lf 846754799969337358)) (node (lf 12685025453) (lf 7449960547) (lf 1080956279746527256) (lf 999895880608383024))) (node (node (lf 1105927) (lf 95509714830349899919622172) (lf 16980599003) (lf 4698038280)) (node (lf 17044376608787) (lf 7449731143) (lf 3211553) (lf 999883785980035080)) (node (lf 8265006124671624741008) (lf 9371954918371161129118) (lf 3195245) (lf 792718201510559770)) (node (lf 1450033) (lf 16980484331) (lf 9298023790048298139676) (lf 990895278289190972))) (node (node (lf 11611119761) (lf 12953575583) (lf 9445872513899808129212) (lf 87966299349024)) (node (lf 10805813403) (lf 186924762046546) (lf 3359031) (lf 1062946276330831880)) (node (lf 2751782921) (lf 141302345490653) (lf 3449251) (lf 792721500045443104)) (node (lf 1482805) (lf 8855513644349823500462) (lf 9297933724652820332584) (lf 1062970465587003462))) (node (node (lf 927837191354310790) (lf 96718788228421268288241696) (lf 141304358904001) (lf 135802303070268)) (node (lf 52229017165851) (lf 6241869851) (lf 3162443) (lf 120952453726216)) (node (lf 15772115119) (lf 16376496354) (lf 783713206245113886) (lf 999887084515360800)) (node (lf 4362543157) (lf 2007219) (lf 1135039058768003112) (lf 1071986461069115472)))) (node (node (node (lf 155655) (lf 35738222026781) (lf 2040055) (lf 1135039060378615872)) (node (lf 10671546503) (lf 876635) (lf 3260687) (lf 846754799297871880)) (node (lf 35736342749209) (lf 138553499295900) (lf 3162463) (lf 990869989521670158)) (node (lf 26941189316623) (lf 16846266603) (lf 7084306414808068325404) (lf 8191345257408394657840))) (node (node (lf 2617368583) (lf 139100906021045) (lf 2072701) (lf 12013142024)) (node (lf 85232590957989897410068490) (lf 7449731087) (lf 3178789) (lf 846764694902669320)) (node (lf 1368227) (lf 53332690051153) (lf 3342701) (lf 846761397710192666)) (node (lf 1369129474381414440) (lf 16980484269) (lf 9372062967922403770396) (lf 1153024867290447932))) (node (node (lf 1409180) (lf 12819226783) (lf 70927023726687) (lf 96761721282608)) (node (lf 14832345243) (lf 12618104422856248672278) (lf 3522871) (lf 103359462211592)) (node (lf 3825541129) (lf 141302345490593) (lf 3359103) (lf 9445525687243228184608)) (node (lf 1515699) (lf 141303419363565) (lf 1080966176425066536) (lf 1071978764487606342))) (node (node (lf 96767761850510) (lf 9445602264933595545760) (lf 9482770506747171569856) (lf 120958292295750)) (node (lf 52228882915343) (lf 16846135515) (lf 3178833) (lf 140746078945288)) (node (lf 128655344107682) (lf 6912794663) (lf 864786795630952494) (lf 8707854082677108604960)) (node (lf 8120705081) (lf 9224480056518695862450) (lf 7084360466799689891884) (lf 8120705081)))) (node (node (node (lf 548883) (lf 68723570860085) (lf 2039929) (lf 98417028366344)) (node (lf 1261038683667218440) (lf 1925339) (lf 3424537) (lf 1062927584632881160)) (node (lf 53328528777241) (lf 53332690001951) (lf 3375457) (lf 1152999578522927118)) (node (lf 11142328850567594819598) (lf 1958123) (lf 1080956280014962716) (lf 9445795912016963928112))) (node (node (lf 91269532598407) (lf 4362592303) (lf 70926889361469) (lf 135804450734088)) (node (lf 981886983818403986) (lf 184724396580942) (lf 3178801) (lf 999887084514967560)) (node (lf 1315075283132628996) (lf 70925010329633) (lf 3482023) (lf 1071941381092065306)) (node (lf 434227) (lf 13503584176538450182222) (lf 7084324430306089467934) (lf 8707863105269526151228))) (node (node (lf 9961593105863866925062) (lf 35738356260913) (lf 115457138711701987074490430) (lf 135801497845808)) (node (lf 14832378013) (lf 1761433) (lf 3309885) (lf 1071960072789655560)) (node (lf 3288670217) (lf 17248821409) (lf 756690501989793803) (lf 8707709967489032486944)) (node (lf 1564851) (lf 132507124990128) (lf 131952670310440) (lf 1153052355081388102))) (node (node (lf 1728659) (lf 680003) (lf 3318163) (lf 129750358917190)) (node (lf 122606352326811) (lf 14967070875) (lf 3293521) (lf 693632412638461966)) (node (lf 7315267629) (lf 1108016365720846502) (lf 1035933477075992640) (lf 8707709976285125509168)) (node (lf 16711622837) (lf 8121131061) (lf 8264979109117012951084) (lf 16711622837)))) (node (node (node (lf 1335431) (lf 68723839311925) (lf 8523833435) (lf 103358119960584)) (node (lf 1319065) (lf 6376005711) (lf 3277083) (lf 846761396367736840)) (node (lf 10625756967207516225564) (lf 105785658228184424664121374) (lf 3228009) (lf 1071934784022380558)) (node (lf 12819226767) (lf 200118431989804) (lf 8264979100320919928860) (lf 999902477678067772))) (node (node (lf 1188972293469052934) (lf 4228243487) (lf 141304224719069) (lf 1112510064575086618)) (node (lf 51129505521691) (lf 5839167571) (lf 3309873) (lf 96761721257992)) (node (lf 3154452519) (lf 70925010214945) (lf 3539315) (lf 1071941381092147226)) (node (lf 1482931) (lf 140203907735759) (lf 1080969474288910366) (lf 129749620490310))) (node (node (lf 96216999387271) (lf 70922862567473) (lf 70927023611969) (lf 1153019922709741616)) (node (lf 14832607389) (lf 136354475983000) (lf 3162439) (lf 122052099489800)) (node (lf 12349472937) (lf 1859747) (lf 864776900026302492) (lf 1062937480237989920)) (node (lf 1564823) (lf 958547) (lf 9298167911833444024360) (lf 1153042459476590672))) (node (node (lf 12080873618) (lf 12027736546106338197510) (lf 3211529) (lf 135804450734160)) (node (lf 8191075032088930599054) (lf 53332555767837) (lf 3424597) (lf 792711604440793102)) (node (lf 15906250925) (lf 1925227) (lf 1135030261064368224) (lf 1062946276331012144)) (node (lf 34638710399003) (lf 16712114357) (lf 9298023798844391161900) (lf 34638710399003))))) (node (node (node (node (lf 155653) (lf 1548349) (lf 1040503) (lf 9298167921729048674362)) (node (lf 10671562903) (lf 876623) (lf 3162383) (lf 693632409685573640)) (node (lf 1318945) (lf 123160135155868) (lf 3277149) (lf 846754800640425998)) (node (lf 15906250925) (lf 13355992209000642732130) (lf 6420178592157042720796) (lf 1062946276331094064))) (node (node (lf 1006706695) (lf 95509714816837451367415836) (lf 16980598971) (lf 12013060104)) (node (lf 85232590831888008332066826) (lf 5302181903) (lf 3277089) (lf 1062934181702746120)) (node (lf 1335331) (lf 9371954918370892693662) (lf 3244397) (lf 792718202181648410)) (node (lf 11215908654132681343016) (lf 15906726061) (lf 1080987066340999196) (lf 999902477678149692))) (node (node (lf 11544002704) (lf 12819325103) (lf 9335178535360133824700) (lf 87968916832288)) (node (lf 121506840682651) (lf 186924762103893) (lf 3408183) (lf 1071953475719790600)) (node (lf 26940786663433) (lf 123710025212065) (lf 3187075) (lf 792721500716531744)) (node (lf 11363716799950966136882) (lf 9372026984762365821102) (lf 7084360464600666636328) (lf 1071977664975962182))) (node (node (lf 10805715087) (lf 141300197744801) (lf 141304224751857) (lf 103366106153020)) (node (lf 18144022421519) (lf 6376087579) (lf 3195211) (lf 122052099571720)) (node (lf 102266259734690) (lf 1892455) (lf 864783497096069160) (lf 1062937480238071840)) (node (lf 3825639465) (lf 2056419) (lf 1144046258022760488) (lf 1153051255569743952)))) (node (node (node (lf 286727) (lf 68723839311931) (lf 2089207) (lf 98415820259336)) (node (lf 14429642887) (lf 12175328519692063621130) (lf 3293455) (lf 78070023307272)) (node (lf 53328528793625) (lf 1826911) (lf 3211615) (lf 999877188910628878)) (node (lf 34637904994319) (lf 1941739) (lf 756690504942682140) (lf 8781641067768174051376))) (node (node (lf 4764852231) (lf 139101174472885) (lf 68727732019293) (lf 7986610184)) (node (lf 120409073885339) (lf 16040845519) (lf 3195173) (lf 87965628104712)) (node (lf 1859747) (lf 70925010329693) (lf 3162479) (lf 84667764621338)) (node (lf 106114751783057) (lf 1135039063399415980) (lf 9372080982320913285148) (lf 8191345264005464424508))) (node (node (lf 1171471) (lf 17114325167) (lf 69827243663455) (lf 96765009772592)) (node (lf 1319069) (lf 14967038163) (lf 3522875) (lf 990895278289027080)) (node (lf 466985) (lf 17248821469) (lf 3383707) (lf 846764695573987360)) (node (lf 1564857) (lf 132507192107185) (lf 1080969474959999016) (lf 1153043558988234822))) (node (node (lf 1204243) (lf 9445602264933595480224) (lf 9482770504547611443392) (lf 135804450734150)) (node (lf 52228882882575) (lf 14832853147) (lf 3211601) (lf 999920069864292360)) (node (lf 128655344124066) (lf 108203214782563297027211302) (lf 864790094165835828) (lf 846773491667009584)) (node (lf 8120639513) (lf 2007157) (lf 8264952087519248678956) (lf 8120639513)))) (node (node (node (lf 548899) (lf 68723570860061) (lf 13872528070710259515448) (lf 135800423710728)) (node (lf 10805780631) (lf 15705260238) (lf 3162395) (lf 1152999578522468360)) (node (lf 53330676293657) (lf 69825498701903) (lf 3440993) (lf 990869989521752078)) (node (lf 11879702695) (lf 1925347) (lf 9297915703657241051164) (lf 9445804919216218685488))) (node (node (lf 9740061028098481635332) (lf 8523358271) (lf 68727329366109) (lf 129754385448968)) (node (lf 981886983952621714) (lf 22549241934) (lf 3211569) (lf 1062937480237678600)) (node (lf 1315079681179140100) (lf 70925010313297) (lf 3359091) (lf 990876586591518746)) (node (lf 483379) (lf 13503516619794991923246) (lf 8264916051025648255006) (lf 8781650081564498575420))) (node (node (lf 9961593105864873598986) (lf 35738222010417) (lf 141304358887647) (lf 990888681219186736)) (node (lf 1548445) (lf 16711868569) (lf 3350935) (lf 1153024867290284040)) (node (lf 3825541129) (lf 1153045214564941984) (lf 756690503801831452) (lf 87966299504672)) (node (lf 1466535) (lf 1153054011731837104) (lf 1134999473396285480) (lf 999920069864292432))) (node (node (lf 98966516727954) (lf 811075) (lf 3547567) (lf 135805524607046)) (node (lf 122606352326799) (lf 9224371956933029675162) (lf 3342673) (lf 693632413309550606)) (node (lf 59927477755949) (lf 24160174182) (lf 131954281414720) (lf 96762392526896)) (node (lf 12953526425) (lf 8389566549) (lf 9297996777246626889772) (lf 12953526425)))) (node (node (node (lf 1335443) (lf 68723839311917) (lf 8523833403) (lf 103366105989128)) (node (lf 1515673) (lf 7449747535) (lf 3326235) (lf 84667093172232)) (node (lf 10625756967207516225560) (lf 140202699612319) (lf 3309929) (lf 1152999578523009038)) (node (lf 16040452239) (lf 1639378441399517228) (lf 1080966175619760156) (lf 1062952873400778812))) (node (node (lf 1188972293469052932) (lf 8523341871) (lf 141304224653501) (lf 806241101060374560)) (node (lf 51131384569883) (lf 14430134419) (lf 3326257) (lf 96762392346632)) (node (lf 6912598055) (lf 12987084341976450596896) (lf 3252619) (lf 8191345245313766752282)) (node (lf 1532083) (lf 140203773485231) (lf 7084324435803647606824) (lf 130849266335814))) (node (node (lf 927828394321764486) (lf 70922862567457) (lf 70926889590849) (lf 1153057306105086000)) (node (lf 1302559) (lf 1794139) (lf 3211591) (lf 129749620408328)) (node (lf 15772016813) (lf 15504007331) (lf 131951865495580) (lf 1071944679626948640)) (node (lf 2023615) (lf 111830139851395718072385586) (lf 1080990365681238056) (lf 1062971565098647632))) (node (node (lf 12080873624) (lf 12027736550504384708614) (lf 3227913) (lf 129754385449040)) (node (lf 8191210140627843104918) (lf 68725987057693) (lf 3539285) (lf 792711605111881742)) (node (lf 1548461) (lf 7449976939) (lf 131956831551590) (lf 1071953475719970864)) (node (lf 11585104751533025091634) (lf 2072821) (lf 8264979113515059462196) (lf 11585104751533025091634))))) (node (node (node (node (lf 286725) (lf 35738222026805) (lf 974951) (lf 1080987068756918336)) (node (lf 10671546515) (lf 647179) (lf 3211535) (lf 720654007852449800)) (node (lf 18144022470681) (lf 1135030266232520860) (lf 3293533) (lf 8191201123528620867598)) (node (lf 15906349229) (lf 16040960235) (lf 7895918118056491204636) (lf 1071953475720052784))) (node (node (lf 4764803079) (lf 95509714830349899516968988) (lf 17114816699) (lf 7986528264)) (node (lf 85232590957989897477251082) (lf 7449862223) (lf 3293473) (lf 1071941381091704840)) (node (lf 319523) (lf 9371950412022486253726) (lf 3260781) (lf 9445525683944693301274)) (node (lf 1369121227842879528) (lf 16980517101) (lf 9298167905236374257692) (lf 1062952873400860732))) (node (node (lf 1278096) (lf 12819325087) (lf 9445872510601273245884) (lf 135800424103968)) (node (lf 1286299) (lf 1761367) (lf 3424567) (lf 1153018270220419080)) (node (lf 3288670217) (lf 17248821471) (lf 3219847) (lf 8117360113933724549152)) (node (lf 1098981675520925874) (lf 9372026984762097385646) (lf 1080962877890134056) (lf 1153042459476590662))) (node (node (lf 11879456911) (lf 141300197695649) (lf 141304224751809) (lf 135802303152188)) (node (lf 34636831121423) (lf 14967087323) (lf 3244363) (lf 129749620490248)) (node (lf 128654538801314) (lf 6913024071) (lf 131952670801960) (lf 1071944679627030560)) (node (lf 8120639541) (lf 2056371) (lf 7084333445201925619756) (lf 8707863122861712195676)))) (node (node (node (lf 548871) (lf 33539064504365) (lf 2023655) (lf 98416625664008)) (node (lf 1253401) (lf 1794255) (lf 3326223) (lf 78070694395912)) (node (lf 53330676293663) (lf 53332690001999) (lf 3277151) (lf 1062927584633339918)) (node (lf 61026184060943) (lf 16040943843) (lf 8264898035527627112476) (lf 9445723854422925869104))) (node (node (lf 10134610055) (lf 139101174472877) (lf 70926889492573) (lf 16576544776)) (node (lf 120409073901723) (lf 14966972559) (lf 3227941) (lf 87966299193352)) (node (lf 10773132750418941853700) (lf 53332690051105) (lf 3285391) (lf 999883785980395546)) (node (lf 132503030849681) (lf 1957999) (lf 1080956280149180446) (lf 8707854098070271393852))) (node (node (lf 43433863667727) (lf 17114325151) (lf 115457138711704186634747966) (lf 135801497763888)) (node (lf 14832378013) (lf 1108007568553951382) (lf 3178813) (lf 999902477677985800)) (node (lf 335881) (lf 15101304993) (lf 3441023) (lf 846764696245076000)) (node (lf 1515687) (lf 141303419363505) (lf 1008898681950863400) (lf 1071986461069115462))) (node (node (lf 1812127763) (lf 9445602263833815416992) (lf 3162371) (lf 129749620408371)) (node (lf 86441664369572614550765582) (lf 14967070931) (lf 3244369) (lf 1062970465587003400)) (node (lf 1417261) (lf 135255904018658) (lf 864793392700719162) (lf 846773492338098224)) (node (lf 12953526453) (lf 8389599349) (lf 9297969755648862617644) (lf 12953526453)))) (node (node (node (lf 77978150488493595035746308) (lf 35738221977645) (lf 8389615723) (lf 96760446189576)) (node (lf 1253527) (lf 1695823) (lf 3195163) (lf 720660604922314760)) (node (lf 10625612834976808796184) (lf 69825364451359) (lf 3457383) (lf 999877188910710798)) (node (lf 12819243183) (lf 1941613) (lf 7084333436405832597532) (lf 103359462293564))) (node (node (lf 1188963496369373188) (lf 4228341807) (lf 68726792364093) (lf 130853897093128)) (node (lf 1286173) (lf 184724396580942) (lf 3244337) (lf 1071944679626637320)) (node (lf 1315079681447575556) (lf 53332555735073) (lf 3391859) (lf 999883785980477466)) (node (lf 417827) (lf 13503584176538449985582) (lf 1080958479172468766) (lf 120952453726278))) (node (node (lf 81605370723245044522893318) (lf 35738222010401) (lf 9445881521099733975230) (lf 990890336124108848)) (node (lf 1810589) (lf 2040033) (lf 3440961) (lf 5369282568)) (node (lf 101166882300070) (lf 1892579) (lf 131952669949963) (lf 990879885126320160)) (node (lf 1466519) (lf 140753663541424) (lf 1080981569588084776) (lf 1062970465587003472))) (node (node (lf 10470228114) (lf 12027736550504854511682) (lf 3383707) (lf 130853897093190)) (node (lf 122606218076303) (lf 1810525) (lf 3375445) (lf 720654010402734094)) (node (lf 7315365933) (lf 24160026664) (lf 1135012668878323776) (lf 990888681219342384)) (node (lf 16711622809) (lf 8389566517) (lf 8265006130714777223212) (lf 16711622809)))) (node (node (node (lf 10872832134) (lf 68723570810909) (lf 17114833147) (lf 103362079457288)) (node (lf 12416458905) (lf 5436465167) (lf 3440927) (lf 84667764260872)) (node (lf 8265006124671624773784) (lf 9371954918371161194702) (lf 3441003) (lf 720660607472500762)) (node (lf 131404458745999) (lf 200119438647340) (lf 8265006121918684200988) (lf 1071960072789737532))) (node (node (lf 122891) (lf 12953575611) (lf 141304224522429) (lf 98417028677664)) (node (lf 51131384602653) (lf 119861130453138) (lf 3391797) (lf 990888681219162120)) (node (lf 15503515811) (lf 12987084341976316379168) (lf 3408249) (lf 8707854079378573721626)) (node (lf 1466531) (lf 9372026984762366017742) (lf 8486276985408123666472) (lf 140746078945350))) (node (node (lf 927837190414786694) (lf 35737953509409) (lf 141304359002353) (lf 103366106071100)) (node (lf 18144022454287) (lf 6376104027) (lf 3227975) (lf 130849266253832)) (node (lf 12550774947) (lf 1941731) (lf 1134992877669023772) (lf 1153009474127577120)) (node (lf 2023575) (lf 2056437) (lf 9298194933431208296488) (lf 1071978764487606352))) (node (node (lf 2080579607) (lf 98531217821735768159698950) (lf 3260681) (lf 135805524607056)) (node (lf 8191210140627843104910) (lf 68725718556701) (lf 3539287) (lf 8707655914397899292686)) (node (lf 15906349229) (lf 7315742819) (lf 138554572406908) (lf 1153018270220599344)) (node (lf 12819341499) (lf 16980549813) (lf 8265006135112823734324) (lf 12819341499))))) (node (node (node (node (lf 90119) (lf 35738222026797) (lf 974935) (lf 9298167925027583557696)) (node (lf 14429642899) (lf 876611) (lf 3244303) (lf 792711602964119560)) (node (lf 53328528793629) (lf 138553297944732) (lf 3342685) (lf 78070694854670)) (node (lf 1433647) (lf 15906726115) (lf 8264852999531353325596) (lf 1153018270220681264))) (node (node (lf 1543626759) (lf 106115557187765) (lf 16846119099) (lf 16576462856)) (node (lf 85232590957988797898440714) (lf 6375989263) (lf 3326241) (lf 792721498568917000)) (node (lf 811043) (lf 1843297) (lf 3309933) (lf 846761397039104026)) (node (lf 1369129474381430828) (lf 16175177901) (lf 1144046257217454108) (lf 1071960072789819452))) (node (node (lf 1409168) (lf 17114325179) (lf 2089087) (lf 846775148047990832)) (node (lf 12684861595) (lf 52232641470535) (lf 3473719) (lf 103358791122952)) (node (lf 401449) (lf 15101321377) (lf 3416479) (lf 8191147090228696973344)) (node (lf 93696104730989123072213014) (lf 9372022478413690945710) (lf 7084387486198430908456) (lf 1062971565098647622))) (node (node (lf 11879587985) (lf 7121298999747529801888) (lf 141304224686273) (lf 16576544838)) (node (lf 52229017165839) (lf 14832853203) (lf 3342667) (lf 130849266335752)) (node (lf 128655344124076) (lf 7449927751) (lf 1134999474738790440) (lf 1153009474127659040)) (node (lf 4362543145) (lf 1859763) (lf 6862999537914772619308) (lf 8781713149551467921500)))) (node (node (node (lf 286739) (lf 33539064504349) (lf 2023639) (lf 135800021008392)) (node (lf 1261038684137005078) (lf 1925327) (lf 3375385) (lf 990869989521211400)) (node (lf 35736342732825) (lf 69825498701911) (lf 3318163) (lf 1071934784022298638)) (node (lf 11142328850567662002214) (lf 16846282987) (lf 8486258964412544385052) (lf 9445732861622180626480))) (node (node (lf 11208351879) (lf 139100905971885) (lf 70926889492541) (lf 120958292295688)) (node (lf 981871590655615122) (lf 16040714383) (lf 3440943) (lf 990879885126008840)) (node (lf 1315079681447624738) (lf 53332689952801) (lf 3309935) (lf 1062934181703106586)) (node (lf 132503030833297) (lf 69826438291503) (lf 6420241643651337650206) (lf 8781641074365243818044))) (node (node (lf 9961593097067773902854) (lf 1581121) (lf 115457138711704186634616894) (lf 98418102501424)) (node (lf 12684894365) (lf 1843415) (lf 3277117) (lf 1062952873400696840)) (node (lf 3825606697) (lf 141302345474209) (lf 3539327) (lf 8191201133424225517600)) (node (lf 1515671) (lf 141303419347121) (lf 1035920280117739560) (lf 1153051255569743942))) (node (node (lf 1269907) (lf 581699) (lf 3195139) (lf 129754385449030)) (node (lf 88521357615247) (lf 16846151899) (lf 3260753) (lf 1071977664975962120)) (node (lf 4094042157) (lf 135255434215590) (lf 1008911879311720512) (lf 8191201142220318539824)) (node (lf 12416622745) (lf 8121131093) (lf 7084387488397454164012) (lf 12416622745)))) (node (node (node (lf 1204359) (lf 35738221977629) (lf 8389615675) (lf 96765009592328)) (node (lf 12416458905) (lf 5436465223) (lf 3244315) (lf 792718200033984520)) (node (lf 10625756950164884652056) (lf 105784551419033653416149022) (lf 3211625) (lf 1062927584633421838)) (node (lf 16040468655) (lf 200119438647402) (lf 8264952078723155656732) (lf 990895278289109052))) (node (node (lf 1188972292462395396) (lf 8523341883) (lf 141304224768237) (lf 135799216144398)) (node (lf 33537319477275) (lf 22549364817) (lf 3260721) (lf 846773490995822600)) (node (lf 1315079681447624708) (lf 70925010313249) (lf 3424627) (lf 1062934181703188506)) (node (lf 417811) (lf 140203907735787) (lf 9371720695450234617886) (lf 122052099571782))) (node (node (lf 87420906365063) (lf 35738221944865) (lf 2105473) (lf 999897535378866224)) (node (lf 14832607389) (lf 1843353) (lf 3547567) (lf 120952453644296)) (node (lf 11812544678) (lf 1925347) (lf 131952670171176) (lf 999887084515278880)) (node (lf 1564839) (lf 140753663525040) (lf 1080987067146305576) (lf 1071977664975962192))) (node (node (lf 12080840850) (lf 12027664488512300269574) (lf 3178761) (lf 135805658841158)) (node (lf 7010483411371519295630) (lf 68725987057749) (lf 3391829) (lf 720654011073822734)) (node (lf 1450157) (lf 24160174120) (lf 1144019868133081152) (lf 999895880608301104)) (node (lf 1531963) (lf 7852433461) (lf 1080969475228434476) (lf 1531963)))) (node (node (node (lf 73733) (lf 95509714830349899919687724) (lf 16980599019) (lf 135802302988296)) (node (lf 1269787) (lf 6375989319) (lf 3178785) (lf 990876586591076360)) (node (lf 8265006124671624773776) (lf 9371954918371161194654) (lf 3178861) (lf 720660608143589402)) (node (lf 8781505959783715618958) (lf 16175177963) (lf 1080969474154692636) (lf 1153024867290366012))) (node (node (lf 221195) (lf 12953575599) (lf 9445872513900345131196) (lf 135800424022048)) (node (lf 10805813403) (lf 186923151433810) (lf 3522869) (lf 999895880608120840)) (node (lf 15503581351) (lf 15101321437) (lf 3424633) (lf 8781641055673546145818)) (node (lf 1466515) (lf 9372026984762366017710) (lf 1080958479843557416) (lf 999920069864292422))) (node (node (lf 927837191354318991) (lf 70922862469153) (lf 141304359002305) (lf 103362079539260)) (node (lf 34636831121435) (lf 6241869907) (lf 3293511) (lf 140746078863368)) (node (lf 15772115117) (lf 2007277) (lf 756691608480841758) (lf 990879885126402080)) (node (lf 9076653869361316282518) (lf 2007251) (lf 1117024660258488360) (lf 1153043558988234832))) (node (node (lf 2080563219) (lf 647235) (lf 3293449) (lf 130853897093200)) (node (lf 8191210140627843072142) (lf 12839366271999406669852) (lf 3178845) (lf 9445525677347623534606)) (node (lf 1941677) (lf 8255283307) (lf 7084261376612771282968) (lf 990888681219424304)) (node (lf 16845873339) (lf 2007221) (lf 9298167918430513791028) (lf 16845873339))))))
set_option maxRecDepth 524288 in
private def p15736 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c24172882f016a02dc378806f02b202c438881f70672087c08d81c1011a01ca417c29d0a4a14b4281857d0e120a6438582570a42151425080db02320ce40ac87108123111406d82990536024407980ef0f921e64417872d0a3e150c2498295050a0a040318757014a02ec40587be8eaf07dc0cd839102d6006402e4091888a036c2bc829901221e643cd874b01ea1c9c141839b0a4a14b428185210a8a13ac25082990f321d5c05c879702b221143cf475785321e643ab879702b21e7c19c825f02311d5e14083350601056617280d506820c0a048c29901221b6404882990eae20bc12b857910a902460ac8090894714b425144ef894a143c25c883e89230b9442c40918af2111406d80f50d561a6c05b828301220e6c36d409184ae0a6c14e82850502147c29085250a8615142968493094212cc26780a5014604540d381a9044a07e4036813903c606440488491095d0566277815904ae15e4141885f07361f0441f857d096620c62a2850082b3111406d8285050220c40ac87550a3e148405d85430a8a124c23c80a30006002424c44ef888a03d42bc80db109a13ba427c391078521361728675852a2162277c29b050a0a0c14087cd0eb6216c398839b04ae02dc28f85210a86151424984a101460454035808d01aa01d2222c29d053615e414c829505061114277870f0e1a1c2c38887011076114c1cd87090a4214942a2852d0966145c281857d0dea0d241908291052a1a2c4038187078e0d8c0a883748afb0a0442e44ef853615e42228299052a0a0c27787990f3e1e6c3ce86610cba20d41cd883b0a4a1e5c29685030cea1d2c1a4857c8ceb0a643cc8281066a0c0405a80b910721c9a2bec321063e0bbc031805b00be0b4e017802d033a098c16944ef89de0a6c14c82950afa19d43e4880580c619de0cd805e8afb20cc0d0844100c60f5c2be4675853613bc14a834900c6016c02f802f005a066c33a42d3881e0484169809d08d2077c1f084428ceb19dc33a8263023f032c08f44ef853615e42228299052a0a0c14084ef0d561b6c427839b100a1b5a277c5790532214412b84ef10aa20ba277c851109a0a0c2bc84ef10be0e6a277c7c1066a13ba42fc25710a9217619a884289df13bc3e0485b85360a0c14087cd0f860e6c402c335017a14944028300909b214414d8579088a0a54172884d0fa221661c88292909b0a5412b8283109a114c3e68857873621562908545096620fa428c29b0af2111414c82950eba1d5c3ad845310a2214e1a2832090a30a5414c875705361d6c229863f0522066c03083c7005e170a427c6d90dba1b7c41dc2e508a620ea426c2e510770d04190457982de05c43cd4445850620ec1cd829d0342111438082590af121261a188488af30a7414c870b0a4215142758579068e2124384884b86660ada424c0d1108f0b94181457988ae1bd41358069067215d42b7833f08811116141883b0736149429685030a421514259845703420a542bc86c704b2069c0c3805f00c609ac25981a1052a0a0412c81a7030e017c03080170d560ce422286d7108702f418044458d560ce414c86d908ae0a5419f84448af30a0c41d839b0a421514259845705320a54421806300be061c41981a7088209643cc8797068e0ccc2bc4843850620ec1cd85210a8a13ac421874b108b0ce415b4843850620ec1cd85210a8a12cc420c259107f05440d444458bea01042ce8445107e1d5c05b872c90770a74386883b10661f0419984ee90771e6c12c829510760a643e38457034209ac3ac833909de1f0441fc2e50c0920f61c8816a90770a643e3832709de0cfc3e044ef8f360a643e384ef016a02ec397883980de0bc405744ef85020c04281852d09de0ada41bc5f9008215d241ac79f08a61e72417c2830f8e20bc3cc483380c62032418c2830eb21d2c417c173073518161908605076f0edc1e9482d856e20ae0d488298a4e13c224cc145006d056607980f50e3903b6296849880ff0294053807f02b203b2413c45306412096037807484cb0c8c282426384c609940ef4823837e06f400e4821828a04b240fc429073520760cd805c8a4f143c25c43b9866a0ada191c50f0a4d0c7e191828d063d0ede1dc83b70525115620584548907120c2a184769037073c0e5810089cf139c14548198a7611ea40bc5450a4120560e781cb01ed204e17180e90145171e26e853b090d12fe284854309d1127604c80728497092c1e04159838e056424e447388e612fa0e1c1b1038513de2a384f68a6710342e144d589aa07662a0853e81fb12f429e40f981f2076407e41af835e0f5a298c545094112462a084908a2b14c428a447588ea14cc1ed45c386aa0dba25ec5470979130623a84c1038d07160dc81c4882f105c0fdc1b303f5111617580ae888311141ee84408b1316242e1820f0b8d0f8e1fd844304db0f8c1b0426b84da072c1354811819a0c0a407c06f015d203606880448a37032c022447188e2146a405c0d50089202625781598a8213120abc157039a0562403c1510349201629685029007007c0a6803690030e1414947ff831a01423fec2f105251fee012803680a300f402847f98a8613623fbc131006e1fd625587f38a8a11e23f8c02b00a11fbe2a184828fdb150c24947eb892a151424247e98a7612b2212c2b90591091e12384250401) (q (ReplayFast.packedGroup 6 0x4e612b8297034e06a40a2862b02721a7211ac25702e60a541428281085e10d43ec873308a60b4c05284930a8612c411a42d38cf2094e0fb819b0722094211ac1a902a21b82111c25702e60a8414b828505060a043eb8739086a20bc1cd403b84ae05cc15082a3052e0a541418281046a088c31b87130e3210d41cd85210a4a151429684b3099e140c110830103ee0c9c19b871b08a60c84148803b04a30f1c0b5812b02520dba11ac0b5016e02f441c873284470a5412b817305420a5c141825104460a5c21a82350dc1094612b817305061f5c373843510ad088e1cd85250a5a133c111423584ae05cc083c28310e901fe0b9804d00720a841518297052a0a1414182810ebe1bdc3b284350736147c29085230a4a150c2a2853b0a5a124c23c84ad099e140c03f80db01ea1c7c05d80a5014607dc035800f0006066c1c8816702d60064356805d028a010442e812c80ff00e414b82a10eca0a8c37b804d0ebe0a54083807f044708840acc1f70287066c1c887f2820f02d405d88390e3d01fe01c829705421d9412c876708a609441298643009a1d7c14f829505020c04193832105220bc4177807f0676144c28885410a9614fc2a484510b56169c23184430b520fac209407f852e1c7c1288253052a0a8c37b86ad004a0a843b286410c860a7c1428281020e088c03f80a70382050c035800310ca01da083c1f70336059c020805e809b00e414f829705060564083833f009905661a5804d807201340ac41e3853e0a5c151871505ca0a8433a871882b30a7c14b828302b2041e3ef87db0ec210bc0b9839b0a42151425981068323088405287ed09990246190809107760a4a0acc2e501aa0c0a048c32100be18141db8090827304e415082a3050a0a0411082250366078c11a80a300da0562026c03905420a7c14b8295009a1f6c24887e082b3071c4048190809b00e4026828302e60e6c290854509660a7c14b81590ec2041e12b883f0dc502462dc85f7020e01042cf404d88520354184403981221e6c026879505321e6401c8797085a1e7c1a282d2862720c427542d381221e5414d82990f321e6c02680390f2e10b441a879f053a1c043ce85790cba198414a831300c603cc438805f00b60c7c17782d286271e5c3a5830d0a8a13ac1dc430d8506214a131c0f5107107d6290854509d500ee0c381a6807302443ca829d0e020a643cc8579009a10a4419833f0e960b940d0830506821e7c135825f067217d4020856e800300ec0008038833b06a423d853b096902460268429033a1ee44368173085e1ef40fa87b7054e1c1c419842901221f2c06d875304ae215436a80d5061a0c22048c7cb052a1edc15387070daa1d4c12b80910cce215439580e10336017c030802d04c60c3619384ef108d098e1318041060a161c173830d059a1612131c5b10b6616d418984610b6d07d61a087bc833b013414a829d05360a6425c886b10521294437842900c603cc02f805b005e00b40fa84350ce619bc3e6819d0f9d07d607986690cd61f0c3e2819d84c606741a4845308d204840fa81de90531efc21a87c6894b013425c85791052036c43b87590f82095c19a80bd094921de14184350eaa095c36b887582a206a4259854510a714841cc4829809a0a7425c886b10de15e442987590f821b6c12b882890c7066c427482982a206a441483b890a710d43e2829b0f86114c335829503360184017834506420a442e1c5c3078d1f46229885289730a6402687d109721f1a3e5c0c905d60d2c18244b9853210bc3e5842901aa0d2c18444a789a6129a252c847094a143c25c8863035121ce172838f81aa0c1a1a0c2e506810e361c7838d07d11f46026842905361f44217884d0f991f46172867505360b943e8834186820354182487181e6209a437c42f08621f02436c7b9086a1ed2435c70d086a1c22423c25702311fce0b5801900c115f60fb816a854b00640b5409181221eec15287b681230a6c14c87c8809b02443ca80910afa013210fc7f30a41046e060880e809b0a0c04887b9073614842a284b308f2147c2a1849302361c1c15387b705521eec10f82950daa211c3da8391009a1ff4395404d80460a1414080bb028a069402680a300d6000c01980cb10d3023403a48478122046c383821f054e21243db43438686211a433c12b02d5209e1a4882690cb02340194863828a1b6a428c0c100891d5e1318120823702443ca8851023602d40318044823702442be885100c6046c06d80f301de0a54142828305021ee43db872b07360a9428f87bb023f150c24987570149046e0488851106615f4031828305021ee408d87b50736093c292852d0a060c04193811e90c3093c0d3485f803220f242ec1c100f1216e06482eb0605046e2be811a90ab1d4c05b872a90a3024410f8794908b061c403482f8a3e148429285430a8a14b424984a1099e028c08a822500d60234222c1c100ed087e048857d043e095c222457d82e61ee2222c09102371b5414188550235087e048875282370e6c3dc409185060a742bc844501221c34380839b0a42151423c851f0a86124c14e82990e16046c37a80f10de2087c05d88490e11087e14e82990e1603c437880db050a0a04051806b00060024065868b00ea023401a411b8a4a14b428184cf0a421514250829d05321c2c06d82570afa) (ReplayFast.packedGroup 6 0x10a26bc06709a705dc02344d186f60e6218fc0230ffd0b16293880684fb0f1c18f8363058a09f2267c2e101491336248854e89970e6c1448300817f02fc41244c58fda0b8426280a289930edc2a644c78fda0b8405384c580220eea261c36704f1025e011804e8127024c04b81de897706341b744b981d21254256c009009d12ae1bd818d07691296157814289370a5c1594495807e204a1b5c40506d50b2620382c8884b101c21244138802104a227c403089d1136201844c84fb09bc13e40a9807e02a2053c03f014d029601f80a484eb09bc13a427984de09e2051c03f0145014e01e805280ab00f402a404f807a013a13bc26f04ed124e15788628923135c26544118a8210421dbc541076d12362a084f88903134c24d447b89a612321f5c54507d500562a2801488df1514255404d8a8e0132236c50f09a111a629d851888c714ec26e43bb8a860eea1b8c54306e111862a1852a88a3150c28443db8a720f6a208c53707b50e0e28e83828517139414543eb89c60a2a1ddc4e10515071e26381c6876f13140e343738986071a00ac46f00290dc6236801486df0a8c01e87f086db10341b74349881a0dc21a1c40d06d90b3620782cc868314b4286433f80360574058433b85d60c6e1a6830284470ba4111430d851a0c0a169c50f0a5d0a562118168850b10a41ce428186ce0dca13fc067101909ee0e384c50a8212bc0c7425389a61202128c14d0ff5093e20f83fb087d091e1c8819702c9089621a830084470b9c1f44201838e135c26441e38a8a12520e7c1cf017602f438f41cf8ebe02dc39941918726219a0acc5310a0104e612f842d0ae904860dd8246823f06ec1228200821b090413381cf01f503c625981a881df06ec100409d83360e440b2403b84ae069a01cc039052e027414a803b05461c0c14f87a301e60a8440287a6813b00ec01c82a3053e0a5c04e87150e2e03bc07886f3021a02d405d83430e25043614b82a3053e1c5407886f301b605cc14282830502078c38984350736147c29185430a76124c25680a300d6003c00180cb00f20704410868c81df00e41518297013a0a7c38a803b01de02d44248713017620e437940ef80720a8c14b809d0e2e05cc14f871500760a0c14088490e2610d41cd851f0a4214942a185450a5a1364259850306020c9c14b82a30d1a03bc420871a81df0a5c151868d004a0a8438c829f0e2a0a5413f8453104e0c7c14882c5108a0f1c1b1827a813b00ec01c829f052e027408680f301de1cd441980bb0fa5043614a8039052e00ec03188330542027442886770fae02ec39c409d8076018c01c82a1053e0a5c14a828505060a0404e80db01e603bc3ee87db0e6a20cc0b787d3086a0e6c08f851e813b00ec031803905420a5c14a805f03360a54031805b00be061c016802f10660a0c14087e10cfe1a043eb8173086a0e6c29085250a8a14b4259850306020c9c0cc81df10c2027409040918722059a03fc4d3097500ee01c829700761e940b88039052e0a8c01d87030e9a0a7c3d1807f016a02443d082e5020f0cfc1814091816a02e4131872880ff00e414b803b053e1e8c151870300fe036c07a8091021a0a5c3648297020e1e92086c2970f421ca43a687a5050a0a0c140810d0736147c29085250a861514296849308f2140c05183010006002408986c902a200ca086c2970e9a1e94364842905420a5c3d3829f0f46097c3d48453049e05441868545068a145c234841106ed024601d8039052e0a7c3d182a1109a1e9a03fc039052e00ec3a682a10f4e1e9414f87a3052a0a0c140807f0f420244178810d07361494296850306020c9c19b832108a61ea2086c29f052e1e8c04882f1052a0a843d3842d0fa21ea2048c2970e9a1b2414182810e5202441cd851f0a4214942a185450a5a124c23c84b30a060c0409c810d107d04e614b86c9050a0a04051800301ef05443fd4091852e10b43d482a1052e1e9c14f87a308a60a5415187030cca0244030802f0722170a048c29705421e9c151819b0e0501fe14b829505461c0c3a682a10f4e0a7c3d181a105ca20ec3d4826b04be0cfc048404d8a6a0f6a01dc03905420a8c14f8297052a0a0c026803b0fa61f743ed87150ec210d405e817304ae0e6c28f85210a4a150c2a2852d092612cc2678225044207040ac80db046a04e201dc04d00720a841518297052a00ec3ea87170fc21d8c05e825702de03dc06d80f50e6e01fc0c888590636088a0c8c2850502064203fc039052e00ec1518717009a03dc07a873705421f840b7876304ae1f5405e829508621f8c229807f044719f4129407f852e01fa07bc29702de1d8c12b87d5017a068407b82f1044609ac22087e3086220dc2d04223852e0a843f082950fa103de14a829705461c5c15087e102b21d8c12b80bd052e1cdc03fc6e502a20a1414081a9096612d42a2853b092a11ec05380030ff500ee026803905420a8c14b8283050205cc03f82570076088c3898719086a02f41cd851f0a4a150c2968493099e140c11282210602070419b871b08a603dc11ac0c500de01e207bc1f705420a8c14b87190c6e036c14a828505021bcc051806b072201dc1288083049203da111c03b052e03d411180b7017a1cca111c03b01ea036c0b982970506088c11a839b0a3e148429285430a8a14b424984b3099e))) (q (q (ReplayFast.packedGroup 6 0x19c032874b0e020a7419084e90fde025c06e80c50e4d157e14d82b2851709bc1454553870e0dba2a8c2ef001d153e00f832100d609422a5c177092d152629f831e8a8f0dd423884de8a7f093c24d450186f210a41d544f986060c2416d842909e70eec28f839a816302c440744e585220c0a24bc0d500910c76155831c850f0a1c23b405b855a03cc02d447b81aa031436586990642037414384e8888b0cd406e829d06760ac21c3c47b09e50cee27487ef012d0c9606e804e86430cd4158428b863e0dec14542ef803e0944129c49b00d7094c279401588de0054099806b0889093e23184ec81530b841f5400f801e1b22009c47b09cd003e3ca800f016a13943948013001e02d4022824f00d20534012804902da1d3405c87a1020e1e8c17180e1003e094423c847703c611bc3fc849102620c7c05481230f4e07dc1c88500849f003c05a8524801f003c36442018262005e0058036801f14fc00b804500ca1db40a2801f0f2a009401b84770ff211fc293847908de078c100826f009205b40ab82ef063e15440d2800f0f4e0cec0c3839109f21ca2100c0170092011429f82db04021ca4037880f067e015c00e42018a7e198c33282e105c61e843d182ad049d005e3ca80c50e52004c3a680170f46038406a87a105c21b24012820102da05dc3b6801f028a125c051800f05df007c12882a58fea04c2100c7950d920094062872900261d3400b87a301c203543d082e10a7e08043d2838b003e094423c847703c61fe4052831f03ee1e9c0cd81668403011c00b87a3053e09bc062872900261d3407080d50f420b8401f853f054a006402c816502c60de410042a58d92011c06a87a10a7e01943b68025002e1e8c062872900261d3407082e1003e051424b80a300d600740a28025054908060fb84e70902029200bc53f055a198c33280170f4a05861af8143052608041c3414385de0bb429c40178d92053400b8161072a1e54012853f055a03543d080c50e520b8401f806500821db401c82a5003a015c02c814302ca04841488325059e0c82152c123003e05c43fb41618a7e0314394803f01aa1e8417082ad0d9205340238161072a1e54012826f02ee055c3b6801f0abe00e401b82a504a6139a0b0c0db00b600bc299805f072a1e540cd81770f4e0f441b3857a802f14fc0a68795004a03543d080c50e520b84035801701b6028c00f8496802f006c00b83950f2a0ab4394803f00b6018403280410eda00e40cc814302c203bc1778292828709bc0a181690f4e0de4145831e8a8300ac151804e8517118c145410785ca0354083453f8a821e8c38186c90a7e1ca42a2c0c509cb01bc27282348a7f004c3a68795054e039c04b8487103212140f1853f0929150600987030a8a01a402280c50a8115162a08543818a14922a0c7290d92008c009874d01ba198c33287950546025c243881908c60c7c3d382ab049e1e8404d853f80060942127c2e501aa093a29dc2a90ffd09160c6836f090e118c18f40b1848a02c2297c52f009114e61ae835f07d114de23b87f9063d14d623d85068a630b4c245452f82ee01a2127c29306060c1c1a583a1049d14b6151852b81ba025a292c177009114861ab851d87f60d8227ec06f01611246035800f00f2070409a442580d621a21edc49107b50b7e07082e301450b261c38292840301c415e41df840213f4164842505be0bfa04dc2e101ba03b40514095813602540ef45198946122228bc2a701ce013a15ec2cb057900d601180348a2b09e42e3804e8a130e442844013819601240bf80128a2305fc024419383260592281c2a701d2014a1c4c2af103909d6150836704e90e1e1c4838707d10d8e13c818706c60f02280c19b02d5138e17482eb01dd13761c5817902c90e861ae835f04460c1c1d08292882305fc0234383882a10441c144d980ce130e0c18046863f0a8426141c78a2a071a141c2a9063d029e17080a68487090c07740138026146c03380630d921c0c26e80230eda0a0c3d2801f028a0e642818522863b114c18e40138026138a152c37906f61e9c157819b05260174152811f884e047a24ec08501120072162c02309310a1e3f7804e81db03b4244804e8143019c26c403382ee091a009c7a5006602d4022804900ce05b43b686c9003e05140508013050e04c43f485230731028605a804500ce1db4364804902da008c0a2801f058a0284394803708f211bc19dc137038208d2050c01f0722008c01e809f006e11fc23b84710fde0144027818701d21e8c155833b01420484280812310790cee1e3836306e900ce065804500ce1db436481450066055c2a9403381960114024816d00ce1db43648023028a007c19d872900de00cc23c846f026e070424e4033803e21a4019450985561ff219dc0cb008a019c3b686c9067601240b68023028a0b1428481870a1f0144286c48b0a4e0692284c023003e0b8424b8391007a13e400787f689f3140427c80a6892f125c281c819006d140600f837108ee00da27cc1230af90cee3d086c910661c0c01188490f46034427c804f01d20cea27cc80b00ce1db436488330e06008c24384ef9032126600f849886770cec39444e580ea0ffc0f7c1ef03890b1616284e38e061386031851a858b1e9c26b876d09ba0634364831f058a122a26ec4d70f4a05c43b644d982ee) (ReplayFast.packedGroup 6 0x74c0ea803089ab06f40dd817909a908562dc821483bb03540ee4215842a0b5c3b54215842a18ec1f283e103a207242a382670c8e202c32a833509be104422145478086085610a80d303b913d60c28048842b18ec10a83350caa0cbc083865689bf06ec0dc84df09ea180c10285fe89eb06ec0dc820b043217ea26fc1bb037217f430082110c0d085632381d10392099c0dd81b9042a17f4300820f041a16d42ce4215837606e426f85fb042e08542cc80410be1137e0dc82050412081c2f580410b2d11d605c8702800f001c00685a681f711d427a82c080f303ec26f407180e201e2115c4d1064608aa264c025063d12b61c5829285170a8414543b186ce05342a385f484ab095426442d383ea134207dc2d30761020e04180fa8587037425682c2852b0e442b74243852a090a3d0c17907551d5e1488306894b03741614437886e0fa2235c0e70a81102e2298197109d08ae278855e819b026406687a104551026204840b08d5100e201840507610ff609084a483b70cb41fe40d781ae076a115c34d0611047604c834d019a0c2408e822b00f514de0a885368333032c03940938332024c1a887568f3f05cc3cf45c380c6066c2e147a786ce0dd23d2c43501760c023d1c1f507391e860e2807a8f3f10d41ce479584b21d9a08ac0e1016e0452332c37b05420faa279c173086a13ca21cc4390cc91a0607082e306310af603882bc8bdb0abc0cd84930bda0182096c497071e05b440f4017802e04b218ec17307b10b7e05c82de821f043c2c842cb85960c72181c34b0d020c0a1cdc173086a0dec1cd478982e610d405e84ca89fb031427e404382f6010a2fcc19b0bf11db614b82990eed1dae0df81b900ed1d3619a87888087034c021403b82e600ea1f6c0e10e9903f607e83ec8e9b02dc42342ff85c20bfa279c37b09e512460f1846f09220b7a339c235018a0bac24b867303dd1b26364839c85ff02e417f42e985d213fc1124729807e0b8419085a709d11c0e19084c509d10c5e07082e3062d1b2636481a88da705ec06380488d93205c259458585e2161235bc24104cd056605e832d044a05644234681861210e4111467f866e19f612d81188cf30a6c14b86dc8cef0a5c14c86d88ceb0a6c14b875a8ccf0b8416e87348bdb036c2238318848705a412181648b870ab4079805e8b0b01bc0594013854e004a04dc0b90135131e01f84c6898b00fc26243f9854e170a114c0b90bd902161a7808483fb05f40fe41cb8452072a15ec2ed057908ae11583f8833f08fc0cf44bf897e0c62195c32b0b0906ce0db81b3014d092e12583bc8a73053409944cd819a0c2213cc29704f107f61c581fd02cd0916015824484a7094c369444d8046145a1fec2dd060107be06a806f05d608d403a830707fa07ba131c0c504c510f606288248637007c0a285ee85d309bc16e829f0775094e3cf82510f3e094c00742e785d20b9c29c40c385d6030c18d441b865e0ada1e2c38b02c90cee0a68666823f0a7419d8320815b02b408f43bf853a0c8211bc2a7009d07ee11b841b03f61334226428f878a0a3c1df41eb83d610021fac3f503850fe60f681c587fa07121f6c3f107f10ed615483b484c30fb413043b7887a0c12013c02700520eda1b1c2a306c519ce11783068aa7154c24d41e7834a079c0d3466f818a0112334c16f07b11436141818d0a1906463f781908b530a9c2d44667803e17ca332c38d0add198e06c863782f601222f7c0250bde126a315c1450be5181600581308bf30e441e343b5876a0142189c313060116e60bb85b88bef009c071804e876b122c16983b484a3007c12845f5854209e21a1c355068517ce14e8023056617be03580368bdb0b8406e80a48a6f009429b87fa8bd3002405145e785561f422e3c32905320ad2116c22d0881170e07382868a9b0a6c15a444f8a9a113a1b1c02b0fde1fe41b180508b73019402343d984ae06a2161c2e10172028a112c0bd065a0b741124279804a09e215fc2c307b20afa2dbc2f707e60b0a1fcc1e5082507c61fc81f1038916d602085f483e707cc1344277854609da2d4c0e9012d10061f7841280fb10040f5807d076d0a1e0118287006d15e62bc85f90bda08142f945798af217bc10885e88af3082c10c85e6897304841e3440f82f6003a206c29d00a1092601c82b283bb06e40df8078810b026404241db887a0c220c8c4e9056504063f687ef054e12e2044c3c90af102160668084810f103c20482d8803b021c00e408590660b94175840d061210f421c811f032204040ea81dd011202142d4419183b609240c845b3853a0aca2d5c02b00461ae22bdc023006d1256011857a881b103418444658a06117e3f58494832320f40c881bd0445103608e8291051a10e4232845f08ce0ef416c840d05ce0b9416681d50116021c2d4c223025600722d3c37b05360eea2c3c4ad01451616224831884ef00ac13b457d82fe13561c5816888b712042834421804a09da02ec2af00b9107e20f84210525108e11d844c81df08f407741cb87fa108c07781cb0389098622d81e908261354130457b853a0acc1c380508af30e141d5441d883a1152009c03d01d20b8c009804e8adf0b942a8c2ab052511ee2a886b70d8e003c0bb82970092011c03380650d521a24015847a8aa3003c2a8876b0a961e5c0bb8049008e)) (q (ReplayFast.packedGroup 6 0x8bc0e240af81aa125c17580ae8163018c17d40af80de02bc05880ff067e127213dc323049e154c040823904f50fd60f083f4870f05d41c341bf81b206fa200c6a30dda1acc1618690839f073c007423382e608ca1fac21907e907a60f4840087ef0fdc0e1441984de1992201c0bd0cfd09a607481b8844f07b411e822704d10f160bd812087870a7c01580e7009e146442343bd87a613aa09fc13f0a660ef2182c8150d6d04fe1de813f078501e61b38079099105f60428304811310ec0be8088872f050c2554289847a08fc41e406185120e5a00cc17f07160abc0cd83c502ce006403080ad09590fae0a2801f00fd0f96062866f077601a21f0c297064109860638181009108c6118826087a720c41f5850106010eee0c18048875704f425c439f80ca130a1c3c17108f5090e12183aa8693031428843238a820e1c24d431588be16a2119c4db037b05bc1d941bb82a214320dcc71f0d2a0bbc38e41a7830e043e0bf83c480ff008c2bd84830a75001e0c6851f0a520c8c003846100fe13c41e981a708b21532026c3ef05720132045c10f0b010076045801c82c70dec15484e680af015c11983e507c206f40dd81b909aa05dc26983bb02c606ac0ee84db08860c54007423389ae00c202bc05704650c560ba8578846700c432741e780ce011a013c18d0552143a003c29b06f6147c23084030a5201fc3f7818d07a614ec02981a703ce08cc0038315004e106422742fb819e01120ccc35f03310be63a3843f0e890bde1cf834884ef0be413b82fb05ee162a17cc5d30bb20be42c9427784ee163221fc32d06521d0a13bc5cd05fa1762127c49b049e09da20fc14d05910c7e0158453063d10360cb8090826f0abc4004017803e12cc25a846f1032005a097c38b02cd001609b8005025d0f760a3814d0d7909b61ee826c87d320c440b84ca877f034c27a435782fe125a164c0e9050d06660a182c880e31e1c0cc878f00e20d5c3c680d505ca0e4a1abc07102fe01240658749066a0adc062872501961d2416186ff0d8a06643c782ad05c200fc03886590cb613ac2768819028612ac14988030f260de4006829b07d50b0e14e82c3077d01c63c880710dfe12c43c68357009202d406980c50196094c3928749086a0b8419a8313077d0d5e0b684b10f1a01c437f829d0f220acc2758817073a10d420640718f2206643c786590cb60ab4268878d092e03541728293060e0d5c20f83fb087e0fa4117807089a313843a481990f1e098c39280b905c20cd426884eb10620c0421a825309b7034c31b44d189c20ee43a443a382860e8c14944b18332041c3c744ab870a15420ccc1990ef907562d381d487430a341d04199895613ac26d84850f0e1b1414f842108360ac43a4831109c2066437f44ab88de1b1425884ab0e9112c60658099009201ec0b681c1003e053409b44ab8d8a00943c384df0835114e12785b288270b4c2a6440d82f6094a205c41b070e145a1f3c17f0a22011c068806881ef007c07b43d3855212aa058c06f01610eee059867a84fb0aac13e43b3801e0ecc3a886cf0f36135c18d877087671e6c36782970a9e1e6c3d683b3065e041c02e40f585e203d42f340bf813202fa1d9c00f004a137c15b43af854e00f43f783bb001a145a161c4eb058613a202ec00f0d9a01741e9870500c601943a7876f0f32009414b83af0f560c8427784ec875f125c1d783b287a71b3419d800e875f003c02e83d30e9e019c1d743d387a601740818069034211ea1e9c00f00ba01941d7c76f072a092436684ed103209443cc42a5803e0a942bd4109855e0eba02ec05d09a61dba02ec6cd02a2017401086cd0f32137c24d800e80bb146c3a7804702da003c36687990936003c14b802509e213a427685270fde1fe440c883f034a0c7c0008109030e1ecc04b805d0e090f060b88130876f097c12943b382fe1ec21d7c3890722066c00c829300be02b441e43a5874a14721d4c36706f60a841d9439380920ea4183436d85560f1c1e0845307ad0d6e06585108587078c3f782c286930e4c1b042918556102a11bc335064213ac41888170f11082e08c820b03b5074e2c980410acd04f609e835b06d9074606e85408393032c03441bf86960eda0ccc023046d05a629f827882b706e40df819882ab157c1c38282816700c402bc0990ed500ee29e8412806300c40d08057007501662c180410ac1015e0bd8058807715f40188547034207440e48267007605a4018825707220a440d081d3039201640b6815b02aa158c0598057028a18ca059c1450c69015e018825702da07240e981a102aa158c02b80690ad206340a2860a80af095c0d083e703a606ec0dc834900ae15a42b5856d0ae615c410883d3075e15d422e857680af095c0b681c903a606840aa85631046103413781bb037e015c059829b028a183439481dd0c5d10360a2862280b3208c0de81bb008e058c02c8068807715f40188547034207440e48267007605a6018861b028a007c2f7865c807706f40dd816902da208c0d081d30392095c0aa8563037a06ec0b5818700420514319803b096612c440b87ef09a2103430544d1837606f40b4816d02d6066c26886348afb06f40dd857c8ac706ec0dc85bb0b1201042b145478c22007c01881450bde18f226fc4ed042b206440141d589d21532018c2151046) (ReplayFast.packedGroup 6 0x212411186be80770004339831b052e000401a803b00d6022414b82b309e211c429384eb08de000424b816d009901ae24b816d10661a4415984eb102e0e741608429085e13341a786928077012c0d08001101601a4018c663006100d61ab80008063212408e881b0199000601885b90062000407e85b9026e01ac14b84d701120c84276881909d6205c418809f007600d209bc18101a6012204fc2510d2101ae14b84d701120c84276881909d60cd413783bf0776130c0c180b5018a019401a825110621a0c01f82e106020f4c21883cf0d2500d61288688806304dc2708089006a0f74018806b05de1af2035c06b0cd2136c1d98171013d00c601a83dd026e13840188089077e052c35e83b105e5052e0a580190cd21b2c1d887ae829712d4293881908d213c43d382b7065e094431886ef072e1baa09bc035000203f6177868e80d7149c10c403b866a018201ac001006a0a5c01d806b09c2022419084ed103206240b6804901a60e1c12886c080d70bbc343403b80761384044806b02da012406980f782e206f2035c49b09e211c429384eb08de01360a383d9000a0ddc0d483f103ca070c12f80fc8077126c2768819052e03dc01d80cb011208dc13d82c08077126c275881709e211c42938049008a05b4034839d020610d4160815106ee06a411881a4806b00041df835b0112144405a80c5006a11ec14b832109da206427487f909e211c42758831066a09bc12886870c2a185c34b82e101520bfc180841507e610c400c86c304ea1e9c14083810296013401d4035852e0c84274845109e211c429384eb10620cd41ca80b304de051c13d86690f4e0dd430e86d10c3e186434c8365072e0b8417f805d06020fcc18b82c70471000600080350646135c04480dd0a4a03140b54001806a04dc0258001019603140698069008e01ac0b5c2ef0d3d000601a8137009205b426d800100d6027c09b80350a8a1cf2035c3dd00d6000632980010d7901ae0b6802b052e143c0c3806b013f126c17784eb09e21b2c40b846f0a4e06da035c245013e05b401582970dda1f9c00f8803054a01ac1c8828708ee048c15b80db01d21fe40b583270fca0f1413e4137806a0c7c1dd84c309ae031409b80b3052e085c0c881d0842f1a7c1d88216849f065c2068121051d085e34f873f0c72007c1cb814d07f21cea0d8c14d050d020626d83b2806b020419f804b052e135c044833506420b0c01a84eb0a4a031406981b081030cfc02582970102032c06280d301120cd419082c3006a13ac0d8c699020a1002040c157067e0a5c040804902da0acc0c4c4eb09da205c40c82510d820e7421a82e681030cfc24d8147049e154c27584f109d2101c0c5818908de149c23887ef0a820204024816d000a0ddc0d481b107e207941b984bd03860fd4101821703a70f8c0e9433f80561524059831f0776130c26b80c5026e102c16180350d421a943078396863f012c121c5110196090a179c0190f1503de37e80f70d210b9e26d847a8583136c344429187de14f427b82c080c310d403082d281f70ae418083f301f509e6157885884c31244275412d892e05b406a837b052e09bc27c8327056a13ac40b841905b604b20efc0b70b3d06d60a2866882770a44038825b08f5047e17282ad052504160ba8435017a0fa2010c0210bd9039605b805c818f098406380690089038e2358535044900d61f084e90fde0dbc3fc82790276101414b842109da20642758831023e038c072802b081600f419a826f003e15ec01a81b5029204140ef42d3886a210a148c257076d09ee1f0806b80d603da121c069082108e641880b905c202a41c18300815300fc0544089826e202c0444185879a0a42044c13701121aac357804702da1044359818502f61aa20c2c43503f904de09b854b030904de26d80890d5e1aac35481370d6610d40ba81fd8f46126a09bc18501121abc355826f026e1a1414e803d0c2600c40c18049016a0c7c35a83cb072e07f4358422381d20c8a10cc4f10935061609b806882d30e6c0b9800681db03b426741378b7202240c286630d5202243558297030a00c40b48613026e1acc35382b309e2149c275846f102e07fe0b981b7828e06da09bc2e7026d061604481690d56136c35782970d52006435983870309063e0b9822a82d3022435386b50d56051c24d836709e211c41ba41538716090a03ec3110841000624a8323047205a41b480250a92126c276881909e211c4202827b031e054c257800100fa0dda0fec2dd0b8e0ca41de41c583a617020b2c0d507420e4a044c2ef0111043e03585c6811302242dc833b0de902263a08145003e02242f986f50e821d640b8810f055e066c1c8829302ca198c3a58039056613ac278881708de149c0dbc39d000a08640d441658eb21d040b8810f0eaa05940bd874b0072061621a87a3056505961c8804902ce059421380ab06b204f41b0836d07be0bca087c6750eb60b4c1594089836e1d0431f803102ae02241af835d044604dc1f34089828a007c3aa862b0dea02240b681850e96043c3ae83c90aca01042c880bb0a8a06e2087c84b04b220aa044c63f00620abc1c2819b0032024408781fd011207fc09e83c7072e11520dbc7410eb6007c0a2855f09d613b423788191006002c0db816f026106de1df874a836b06d40db837081ff)))) (q (q (q (ReplayFast.packedGroup 6 0x224324864b005211ec36981d0821701f401080850e861dfc37d810b0ee5014e369847a80530a9c19682dd044a00a427f837b075d00a607382dd044a02f427f85070fde11441d784a70a2e17dc029831906fe0464014842304760952085c0e7007a0a7c19682dd0a821214244883108320d041128319001e07ec369816b0e4501f6010807100fa021207ec5c709d6205c418832905ba0c0405a804902da0e7203ec07d06a203f414c800101b61dd207ec4e100fa071c00086f90b56043a061c6bb100611e440b80d680fb00ec28d83510d76018c37d82a700fa030c39180e9025a02b600f828680fb018c37d877308f61dfc21a82a70d76055c096825108ee01f41f185d88123048407e819b04f20104056809081cb01a4405404f8362013a041c2d304ca1e7a010c021010a020c07280010f9e000436d8145003e0a641a5810b10b60cbc397808910660b2438640e58042021404182990226138404480e5021600043e086db0642043c16b84eb001210f40f182df0e5d044e00086db02230cec38640278046051407b80268217055c0a385d681cb0ca419787688043020c042802101ca022420d800109d613c440b846f0a4e042c086c66303fe1b1a085c41b09e2149c197815702a2175c18e86630696094a072c29910660344024816d02ae000407282b5082613ac40b839d0852042c36f86dd069e05f2085c00102a2175c1a7833b0e21039614c832701b70344024816d056607d406b40d980761b1a010c0850106055c00080d901120cbc20d84eb1062205c01086d700c205c40a382310d8d00860ab8089065e106c274845109e2149c0008151063a15942ab855500d2136c3cb800105320b740ea879d0042043a06cc083000202140ab803b01b2171c275881708de1e7c0a586c702e2043c00f860481b3000436b80d900c6085a06cc6d706761c2206bc2850611022e0a383c08107020c04287e301161b9400f87630f72036c3ea834b10b6094439b8479092e035406b816d01b1036e3dc86e5065a094423e84a309b6003c2a283ed0e6d022e04180850f721b941d882510fc211dc01a87ef0e2e16a439b839101b5020e09681570106040c045810b05ea03441a683090ba20394214833d0d920e74289852303b211a40f48376821704b40ab810b0fb200ec0078441086a1782085c35101ca00ec007812d02ae040c2e883e30bc210d419e8513091a16da072c157025a175a06cc00f016e1242041c08301b21d7c3b3834b0d5a05440ab85d70ba20cf4289848d057d03660ee86ad02a2055c0b882510b7e11e440b817b0f3e003a041c0850236055c09680e5029e216c04185810222044c08585910b9616b406c810c81070b442ea830f0622178c2d6824d0105046e042811b065a053e0ab812d01ca175a08dc7b50dc205440ab85d102e2094415f847908fe13ec40b846f0a4e11cc00281b702360fda072c5d1059e0b5c16a85d50b0203942ef40ef81ce0562072c2b9052207aa057c15102ae1592045c16d02e60644024401d80360072042c085011600043bb408b810a000404580af00c61b6400f81ec8117021400087c7010a0224042800102ae051c2b2808b064e0cd43df81710b7e216c020817b0e5a03942c8408b8bae15940b8882d0b7e0b5c020808a815f055c0a74085846e1e043ed80850fba198c02e8173015e1d8412b814701e21e040a38173102e11bc1ce8005043a03540ab8590815f20cc38a81bb0dc5021611b87810fbe198c0ae80af069e021440840af8fb6051c02e81730ec2095c0d484b3102e11bc1ce80050422087406a80af0b36167c13680ee82bb1e040a387db00ba05cc15788330ec2055c12b85bf01fe172c0ae828909c6216211cc08510b108de11b84db07c508de3e987810fb608dc02e8435028e055c2f042378fb61e040a3817102ae08c60bd85be84470aa429541bd81ce113428c81bc838f000435c40eb81d6071a109c345059505ae05c816a80f30a8403c420f80320db20b1c03d02c5070e0e187b7054e1c1a0eec0890ea5007615d801d0599072617c832f0e9900661df817f00320d240e4804682cb07740b2420984ae0cbc41641ed8e1618ac3bb41c9879602c6058824681ff15942df85c9008216441078209042617142e585e103da03fa023c0490392011a10cc0c50091085e0a8856483fb0a6425f82b0821f043c40141e58942127c0f187ef0b0d075e1a48726839b073413341d18eea0b0c390406b830e01aa0e1c299053a1c2a090c19b09260e24090885e837b0cc433e416b854600ac0b541b181ce09a20c8c0cf001d062600f81b0830303a4076416b81ba03b20a7c1470ac9052e0a3847a8277003c09d87950e8504b60a681470d7504760eb85330495036e3f783630a820a3406d40fb81720bfc17081b301f5046e0a7825d0351042617087a480fb1fbc3fc807d0a8103f61fe849281b7036c08d40cd85ba0ca418985c68183030405040b1827a093a035c1f7025d013619a80888077033c31b403580c602c40844001800219cc177806b009a00ec000880b019a019434b803f025a1b0c1578089007600d4000849702da035414b849b03fa13a4214810708a21d5c184838f0d7e0c9c1a582db01c20c641eb8447027d0336000809f81aa14bc405406b807600d400080d50a4a1b02026c03b000209fc41986870d2e) (ReplayFast.packedGroup 6 0x16c193805f011220cc068868b009205b400380d680bf016c0208001005e1b5c36e8029000a0cbc19c86d90dbe0b940df818f0d8d016e02080010dba001401786d70052198c3638173082500be00080410dba1884014800501020ca4199804d0db21b7c016868b02d20362016c6270c46016c0798063055a00b4017809300bd020600080410dba19e43128005056a01fc27584e90d8e078c01d86d30d561a6c05c8080815f00ec021408185360dec01f81b3021e037c2624041808200a400283950cc600e40574041867601040148005072a020401d8248808300040ee80410052000400281a1072a02cc040841b05661efc01c817b0e1202761c8819b041e04f404e40b38052001404083b8808701a402140af85660206276881909d611bc0a88171003e0802020c04100520014040800106761c3a020c029000a0104040c171045501060148005072a06841e880af02a2055c00080b3106607740b885bf008205ec040879d04121f22059c00501660dec014855f09d6205c0b88398816700a400081510f8600141ca81a107a2055c057806302e207742df812102f61e72040c2e5023e1484183407f800a00a415a805d89d600d640b879e800b00140728001000a189c01a81650dad00d601481a102fe011c00284110052051c31380b30226018c36c80890b8e13c42938669077e1b1a002c0290002017401a866d0ce2068400f814502ae01fc386829d07d60b1414387cd08f211fc1c8866308de149c238856f01ee04c400281a503520dd43e38127024a07840c580eb06d501fe00081451066022403f87cd00020e44331811f076603dc10487c680ff00040a281a1075a0f4433183b301ee08242df80ff0f8e057c08f40358052000402e87c100fe00040a887cd067604bc01a8089077213c42938669010101fe014805d000205542af870d09e2149c04081b5020901761ab80290002006402e87c3067604bc0828145003200041dc84f10a4e19a41df879c80bb00a40008151022201743df801f00fe1044384806301120cbc15b84f10a4e0efc066405d80520324208806301120a6c19084f10a4e06d400083bf0cbe017406081d6822300a4059815100020444335801f00fe044c3844111805202cc08880c882270ab40b04111855a0a6c0008411095a018c176808903320c842788527036a0efc330410589c2022202dc06300b503260648028815f068405740cd800206d43cb40c98342090a03ec4dd035a054a030c3d1004100a6014807d038d00a603e80c900c200a400c8833011200043bc801f072209e4331811f05d611ec1c3876d0eee1c8415980d5016e0982030c07d005200043bd864d02ca01843bc402980fa00a400087748193033403ec07d0052152c06440e580021b6a064c0010dad01f62dc80290a960cec03e4061892e05b4115405381921492009c3150022004a014c029038e00a40728053000200643bc803501120484173405380520394000864b0c921dec14d80530e4200fc082877906f61384044804d00c202e409941058002014c39082e1007e1934325805709c2022402680c101721ddc156835f02860a4c1d182f70225014e00083490ef2014c131877681cb00a4066c00106761be2060c0e105ba0ca414d855f03fa13ac2748475089620c40f1845107020392053c0bd017606e2014c0a70b720414000868b00521a6c06081370d8d030617080190db605dc20681e703ee0224026822908b60b4a014c68b00321b6c31286210182031c04486c70052142436c4029817a033401441058002041436e868b0d36134c033804d02961b6c2a682c309d60224418811102121b1a0a5c4d905860222082c0010182013404480c70dba1b1c0a586db020a1532030c2b509d620c440b8061021206e20a5c4d907c9046e1c587a0814f029c08d413388ea037c08740a78b720a6c05384d701120134190800109d620c440b833b00c204dc380411180ce0bea053c4d702220cec1dd80b50002157c276881909d611bc0f1801f100605340058009077e0f94380814b026204cc10680a682230004088414b86761bc208dc5b90235033621680cc8237135c08d814b01120b0c000812e8297046c0a584450111052e0448001026e0484380411b8236150c000873100020064397412f8e1e0064386411b8a8606e4090811a815705dc206852501562162090c3350772041608284ea8237000409b8726821f0dec170829b0a9a075427584e904e609c441884c70602105c219810e82270a6c2af84eb09da0f4c40c800d1005043e21583da821705e409740fd8bca1654020856881f708f412085848187051c364409187ae00641ea407d80021c22010c07d004202163c180010ef101f6042802100fa024403880c300e200041a5808910b60cbc390866301aa168c05b847a81870d2c35d8773004a035424b816d0185024603e8021010a02440e4800105321dd4044864b00a61c84070832109d613a407e84751062078c228842b06fa039607d831680a703f421a8052812300843bf807d0e86039404286bb02161c8c01f8773004a0b741458785055e043c02480d30121043e3b9816d081e02e401f829f065a10d417483e906f2142c09f84470d01042e0628235087a1514024822f05ae055c096827681cb01f40728021021600043ba8085004201f408580010df2)) (q (ReplayFast.packedGroup 6 0x23c2bf4007804e001c00986d3013e003a013c007002601243698349004e0552003c01309b6003c04f804709b6003c015804900260634002804b029e03940bf85110196064407c812504ae05bc2d880fd000d00ae00980490056121440b831f008a03cc1cd8192808b001418f830b0092004c015848906820aa4074808700c100ae0c682830a06036a009c4db0096003c00982430109004e022804b0026035c05f8068802701241bd80bb0136017401580230026043a04dc04b00d1011602482a90822021402280c50196035c086809b00130b841bd82a90152058c00484810949027e024839b0a3e1fbc14184bb0181026e00680518022026a024c005009205a4028834901d501260028049023e014407580ab02c2027c2a181468157001402880bf01d5027e002805101d603bc0bc4051800a012408f82a701d206240894049800a012402880ea811304dc0074051800a00ac0b080dd019a044c151818880931b4c2a24047808e054c0238155000a011c1d88168808f012404f8349004600ac1df838b02fe0aa417a817d008e059c0fb818101da037400e404782fe012c01583bf008e104403e812b057a008c007857d0552061c0d581ad00a2046c243848907f6118c251801d0156132404440ab868a102421b408981b2022406e8402813f00ac02483bf05520d2415e82f5009610440be800f02fe15f40b2805f01b6011c17080dd00fa0794201812b00fe0f3c08d83fb086d01261df800500560584089817f001e02f410c80eb05c2037406682a300aa06c2015c09f068e01241ca82f500550126002804902d2136418f404980920d6c26b8084809306ec0b68049019e05bc007409f8096027c0aa81290485027e06080050226135c096805c8133008c0c683b4810f0b74195407b8736099416940758246069a00ec3b103b9005e0a2801f10321fa43028498800b001400c8017003a0d1c42481330057026406584d7009201ec000815700e900760158019002e053c1538155003e063a00bc019000a027c00e834710920af404c80cb02b6021c024807b02ae00040b681c107fe0d841c68355041e061c00b807584ee08bc1f140178002050c040801703490076002809f0032026428d80cb00ea012403d80ab02ae000400e80ad001e0f8c0f882d906a206bc09785e0815b00ec00240ab869a034418684e5061208e4048811c813f135c002402b817e001604f800500960064055814b021a0774015805f015e02b2055c019013e001402580ab012603040a98023008602b609f800e8157031c025800500d2006404f82f50546055c00080ab001e0f8c2b3843501e6055406e80ac8157012c057409f8162027c0838104813f02ac04f80b28157031c071800f0032001404f81430102037c12b852d09160544293813302e606a2002c0b1055602ac00280e38096010a055c0b1055602aa063c04b018d02c6025809f018e010c0be80b10372077402f81250056040423b88028163012c021817d032206cc09380b10192048401581b7012d02c60078019065a038c0a98155078606f404280b10299038e11284ff0fde113407180c0808704dc02141278166049c040802b037d031e0638544813f012c04f41bf889a06de10a848681630f3405840d381a6003a0dac2a3005614520d9c04b0546070a061c257086a030a0d8c47704a100161c8819702ee0012058c17701610646073819081e30204007843502ae00040e94035806a0964078412f885e10d4097413f8932087c3cf411d827e047420e419f886a0fa20cdc069101602020c9c4db001d039e06e80e683030ec406c41798da6003a02ac7ed0bd20152054c0a9090a0c92094c1a109b2017203ec17900f9030e0b880c2809f0a9c02740a58252064a035c2a7030101563f787ed00aa01ac0524191836204920c7c14f083e03ca07ec19f047e0732003c2030206037405b8007060a03f2073c0e701c904b60c684bb0a620ea2000c001025904ee000813a83170004333417d8002073a0b5c0010c5105a600087e082cb0004316400f8002003a0b0c0010ec9057e000864082bb00043214159800219120aac0010dc9054e00087b8829f00043ed414d80021f8a0a5c0010ec5051e0008784828700043bf413d80021942099c0010fa904be00087d8824f00043e9412580021d82090c0010dc5047e00087dc82270004373411180021f5a087c0010f0104360008742820b00043af40ff80021bca079c0010e6d03ae000873881cb000439a40df80021cca06dc0010d390366000872a81af000439140cd80021eea064c0010f6d030600086d4816700043da409380021dca044c0010f79020600086e080ff0004374405f80021ab202ec0010d75016e000871880b3000437b404d80021c52020c0010e2500e6000870680670004346402f80021c5a016c0010e3500a600086fa800f01642d7400580660eac2064001808200140008007005a1b5c0148327005e0224424867701b500be02086270c460cbc19c86d90dbe0b944398213087100a60028029008200bc33b82b509e2149c275846f102e0004016810d0dad00be0208001005a1b5c14a8006805b01040008005005200bc1948333009a1b6436f802d0d160a7401d86c700ba0aca017c4db000201040028029072a1b1c01c807e800f01040008621000a00a436e802f0dae) (ReplayFast.packedGroup 5 0x11fc12b816f08de149c0d180750261002600480810022000c2dc80328023000c09082dd00660174008801902aa138402f832d0106064a008c121022600440aa800300ba0b7401984e109b6017c007832d00f50046060811300ba055c000835d06860d9c2ed83a50b9e0e9c2ee85bd05fa05bc069858e8013000c019816502d602041568009022616e415e801103320552008c05d01820a84137801101b600fc17084f3032500460018263006500260018033001216e402e4009800600cc00485c300bd0026001801902aa06840198081001203d406d80b9013a05ec078400982aa05c40d0800102ae0204048807f0b7e097c21685cb045a1782002c0410007000c083800500120482002c009000a047c1f580130022002408740138022000c00982a9001200541a681250242006c04b805301cd006e00880130012006a00ac0110026000c004885b0242039400a8067024a088c00dc48708c6132406440159016000a009c009000a047c008c107000700140018111000600441d880b28023000c040400980220684002800300960024088800d9016004c0344009802a0044004837b013211240d0830b0019004600180110286006c2a180de80370014001811101d202cc1b381b4802300542a58010802b0054001808101aa149402e40158342000c02580810336004e339803080230c2c0048005028e00441bd844900f2024a008c009001b00141ca8060801300241ab80030166000c1ab8081000a0ec40884009801205dc042816d000a05a40dd81548013000c24b8132800f0efc0074003800e135c00380890406000c2a280a680070124001801d00bd000e0018525000d000e06280030092004c06d8155001200340084013818a000c02482a90046004c079804705c20374111814f03ca03b4242832d1062082a009c023018a01240c08011855201440044003800e130c1df800f030608641dd80b50716029403e801b024600441ca80490552004c00a80db008e0b8406e81e500aa048420184a9065a01fc08b83cf011a046c03b81cb0382042c09a81870006119200ac0490302007c011839500920aa402582e101ba015407684a903ee042c0d58135040a16c402380f88027001c26183bf001e060c10c83bb016a0e2c052807d0036048c0088395008e0124154818b0322004c3f78055012e036a009c049055212a400980e50242008c00f80ed041a14e2009c4ff093e0cb408c821b03b500461ca81a100ae00f4025815d02be056402f81b9008e008c00f8125032203e4027806b02020c5424281f703f212a4008806d021606540d5809500ee00540e08149028204d42608207091e))) (q (q (ReplayFast.packedGroup 4 0xe001801b030a009a005c525001e002c01580bd004e006400e84350006006c00a806904ae15742ac84670ab5002e0138019003a003c21a8023003e05d40508015073a148c40c87e90116002c24c4003804e006400e8003002a05c40118145015e00d40074003800600c626b802a8007040c0218457004e006417a84410006009c00c845705ea1104081801d002a01a41358138805b00640ba801c8007003c12d80bd066e040c0138019003a10b422b82f5005a000c03780c50b4a16841a982f101f613f40f9822700e500b605e802700320074084850508da05dc1c8819702ce07dc0ba8220804f00dc016401384ae1b22004c0230012018c017805e8013202c004401184a2009a003c039000e13840188039073e004c01c84e1002100c6018805e807300dc00c802c806f008c1d880268067007c0128257033a00da017c009005e00c600480230406035424b880b03de041c0b6806501b6048402e82570062017400081a8806302dc07082e3096612dc0f184a30146109408a402f8cc6003a001c00301fd00b6001805a8057000c02c402980060132013c0030071008e0018032803b000c017401b800600b200ac0030051004e00c81470762024a008c151077e003c00881dd04ae05bc0d480170969004600f8025003214dc01b816108f2) (ReplayFast.packedGroup 3 0x3540ef8018804b000c00d802f000e136c000800f01ee00ca00dc01b000e136c00782330296002401280170932148c25a847908de07fa002c00500c10086002802080030014000402d800a04ea001c4e1000500ae0028070805320cc0014027800a0212011c0050121007e0028142803b001409e401b800a043200cc00501ad0056002826a80230014049400d800a055a005c5f9000500162dc80038016000c00680048017000c2a580048007002c01d80028017010c001c0150062008c013800f005a002c05a8019003a000c014832d033e11e400840038006005600a802700320074007801b018600aa00dc0cb0015)) (q (ReplayFast.packedGroup 2 0x2400280110166054c0a88173086a000c00981dc800b000c00d802509b6003c002801f017a001c013801f001e10d41f18387001a00040e24005802a115c0128007003a015c06a8303020e0d2c1aa800500420c34184845d00150056001801b004a136c0078007004e008c015802d002a10bc304844103de) (ReplayFast.packedGroup 1 0x5000600a40ee80050022000c24b800102da002400b84b50cc6125c0b683d9001d000e00384db001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15736 : (runProg 6 (evenMask 217) (s15736,get4 s15736 0) p15736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h56 h70 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u100 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102) u106 106)
  have u114 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u106 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u50 := (R u114 Z2541 114)
  have good : Claims4 f s15736 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1496,(R u57 (R u27 Z3003 27) 57),Z5656⟩,⟨(R u27 Z531 27),(R u37 Z1879 37),Z3359,(R Z6624 u104 104)⟩,⟨Z776,(R Z2353 u38 38),Z3743,(R Z7119 u99 99)⟩,⟨(R u70 Z1135 70),(R u37 Z2712 37),(R Z4948 u56 56),(R Z7662 u104 104)⟩⟩,⟨⟨Z88,Z1524,(R u121 Z3137 121),(R (R Z5993 u68 68) u99 99)⟩,⟨Z619,(R u37 Z1970 37),Z3470,(R Z6774 u68 68)⟩,⟨Z828,Z2432,Z3811,(R Z7334 u99 99)⟩,⟨Z1201,(R u114 Z2784 114),Z5146,(R Z7706 u104 104)⟩⟩,⟨⟨(R u70 Z287 70),(R u91 Z1585 91),Z3208,(R Z6317 u104 104)⟩,⟨(R u70 Z699 70),(R (R (R Z2141 u10 10) u34 34) u44 44),Z3572,(R Z6826 u68 68)⟩,⟨(R u18 Z992 18),Z2464,Z3861,(R Z7425 u99 99)⟩,⟨Z1307,Z2855,Z5325,(R Z7784 u99 99)⟩⟩,⟨⟨(R Z352 u69 69),Z1629,Z3299,(R Z6500 u99 99)⟩,⟨Z728,(R u37 Z2285 37),Z3661,(R (R Z6857 u68 68) u104 104)⟩,⟨(R u85 Z1083 85),(R (R u114 (R Z2589 u82 82) 114) u116 116),(R Z4770 u8 8),(R Z7463 u104 104)⟩,⟨(R u27 Z1395 27),(R u121 Z2934 121),(R Z5413 u56 56),(R Z7815 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z1503,(R u121 (R u91 Z3029 91) 121),(R Z5748 u56 56)⟩,⟨(R u91 Z555 91),(R u37 Z1885 37),Z3386,(R Z6737 u68 68)⟩,⟨Z783,(R (R Z2381 u102 102) u106 106),Z3750,(R Z7139 u99 99)⟩,⟨Z1154,(R u101 Z2734 101),Z5077,Z7673⟩⟩,⟨⟨(R u1 Z100 1),Z1533,Z3158,(R (R Z5998 u68 68) u104 104)⟩,⟨Z644,(R u37 Z1974 37),Z3488,(R Z6782 u68 68)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2437,Z3817,(R Z7345 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R u114 Z2797 114),Z5191,(R Z7711 u104 104)⟩⟩,⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),(R u91 Z1596 91),Z3219,(R Z6457 u99 99)⟩,⟨(R u70 Z706 70),(R Z2193 u44 44),Z3579,(R (R Z6831 u68 68) u104 104)⟩,⟨(R u18 Z1003 18),Z2471,Z3880,Z7433⟩,⟨(R u91 Z1378 91),Z2887,(R Z5359 u56 56),(R Z7789 u99 99)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z1655,Z3313,(R Z6578 u99 99)⟩,⟨Z739,(R u101 Z2310 101),Z3689,(R (R Z6862 u68 68) u104 104)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R u52 Z2604 52),(R Z4815 u8 8),Z7476⟩,⟨(R u27 Z1401 27),(R u121 Z2945 121),Z5432,(R u27 Z1401 27)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1507,Z3052,(R Z5970 u68 68)⟩,⟨(R (R Z589 u10 10) u44 44),(R u101 Z1901 101),Z3434,(R Z6745 u68 68)⟩,⟨Z790,Z2389,Z3758,(R Z7144 u99 99)⟩,⟨(R Z1174 u21 21),(R u101 (R u85 Z2742 85) 101),(R Z5084 u56 56),Z7686⟩⟩,⟨⟨(R (R Z139 u68 68) u99 99),(R u27 Z1558 27),Z3174,(R Z6008 u68 68)⟩,⟨(R Z669 u69 69),(R (R (R Z2033 u8 8) u36 36) u38 38),Z3545,(R Z6788 u68 68)⟩,⟨(R (R u18 Z906 18) u50 50),Z2445,Z3830,(R Z7368 u99 99)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z2827 u56 56),Z5211,Z7724⟩⟩,⟨⟨(R Z323 u8 8),Z1608,Z3236,(R Z6464 u104 104)⟩,⟨(R u70 Z712 70),(R u108 (R u100 Z2258 100) 108),Z3603,(R Z6837 u68 68)⟩,⟨(R u52 Z1008 52),(R u108 Z2480 108),Z4125,Z7441⟩,⟨(R u91 Z1383 91),(R (R Z2908 u104 104) u116 116),(R (R Z5386 u56 56) u106 106),(R Z7796 u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u37 (R u1 Z1677 1) 37),Z3326,(R Z6591 u99 99)⟩,⟨Z754,(R u101 Z2317 101),Z3694,(R Z7059 u99 99)⟩,⟨(R u18 Z1108 18),(R Z2646 u99 99),(R Z4854 u8 8),Z7640⟩,⟨(R u91 Z1424 91),(R u57 Z2950 57),Z5447,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1513,(R u57 Z3117 57),(R Z5985 u68 68)⟩,⟨(R u108 (R u74 Z604 74) 108),(R u37 Z1960 37),Z3446,(R Z6768 u68 68)⟩,⟨(R Z801 u8 8),Z2406,Z3795,(R Z7150 u104 104)⟩,⟨(R u85 Z1188 85),(R (R (R Z2776 u38 38) u50 50) u56 56),Z5131,(R Z7700 u99 99)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R u27 Z1570 27),Z3196,Z6272⟩,⟨Z675,(R u57 Z2067 57),Z3550,(R (R Z6820 u68 68) u99 99)⟩,⟨(R u27 Z941 27),Z2455,Z3841,(R Z7375 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2840,(R Z5264 u56 56),(R (R Z7773 u99 99) u104 104)⟩⟩,⟨⟨Z332,Z1621,Z3274,Z6490⟩,⟨(R u70 Z717 70),(R u108 (R Z2272 u106 106) 108),Z3642,(R (R Z6851 u68 68) u99 99)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R u121 (R u114 Z2523 114) 121),(R Z4757 u8 8),(R Z7458 u99 99)⟩,⟨(R u91 Z1388 91),(R u57 Z2917 57),Z5401,(R Z7807 u104 104)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),(R Z1788 u36 36),Z3352,(R Z6608 u104 104)⟩,⟨Z772,Z2342,Z3710,(R Z7109 u99 99)⟩,⟨(R u85 Z1125 85),Z2700,(R Z4887 u8 8),(R Z7657 u99 99)⟩,⟨Z1450,(R u121 Z2976 121),Z5462,Z1450⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1500,(R u57 (R u27 Z3012 27) 57),Z5691⟩,⟨(R u91 Z544 91),(R u37 Z1880 37),Z3382,(R Z6732 u68 68)⟩,⟨Z777,(R (R Z2377 u102 102) u106 106),Z3746,(R Z7120 u104 104)⟩,⟨(R u70 Z1137 70),(R Z2722 u21 21),Z5059,(R Z7664 u104 104)⟩⟩,⟨⟨(R u1 Z89 1),Z1525,(R u121 Z3138 121),(R (R Z5994 u68 68) u99 99)⟩,⟨Z640,(R u37 Z1971 37),Z3472,(R Z6776 u68 68)⟩,⟨Z830,Z2433,Z3813,(R Z7335 u104 104)⟩,⟨(R Z1222 u8 8),(R u114 Z2786 114),(R Z5174 u56 56),(R Z7707 u104 104)⟩⟩,⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R u91 Z1590 91),Z3209,(R Z6319 u104 104)⟩,⟨Z701,(R (R (R Z2143 u10 10) u34 34) u44 44),Z3574,(R Z6827 u68 68)⟩,⟨Z995,Z2465,Z3866,(R Z7426 u104 104)⟩,⟨(R Z1330 u10 10),Z2856,Z5341,(R Z7785 u99 99)⟩⟩,⟨⟨(R u70 Z381 70),Z1642,Z3301,(R Z6502 u104 104)⟩,⟨Z729,(R u37 Z2291 37),Z3663,(R (R Z6858 u68 68) u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2594,(R Z4788 u8 8),(R Z7465 u104 104)⟩,⟨(R u27 Z1396 27),(R u121 Z2939 121),(R Z5414 u56 56),(R Z7816 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1504,(R u121 (R u91 Z3038 91) 121),(R Z5958 u68 68)⟩,⟨(R u91 Z558 91),(R (R u37 Z1888 37) u38 38),Z3388,(R (R Z6739 u68 68) u99 99)⟩,⟨Z784,Z2382,Z3752,(R Z7140 u99 99)⟩,⟨Z1156,(R u101 (R u85 Z2736 85) 101),(R Z5079 u106 106),Z7676⟩⟩,⟨⟨(R u1 Z101 1),Z1539,Z3166,(R (R Z5999 u68 68) u104 104)⟩,⟨Z654,(R u101 Z1998 101),Z3489,(R (R Z6784 u68 68) u99 99)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2438,Z3818,(R (R Z7362 u99 99) u104 104)⟩,⟨Z1235,(R Z2803 u102 102),Z5192,Z7718⟩⟩,⟨⟨Z300,(R u91 Z1597 91),Z3225,(R Z6459 u99 99)⟩,⟨(R u74 (R u70 Z708 70) 74),(R u108 Z2197 108),Z3596,(R Z6833 u68 68)⟩,⟨(R u52 (R u18 Z1004 18) 52),(R u108 Z2473 108),Z3881,(R Z7435 u99 99)⟩,⟨(R u91 Z1379 91),Z2889,(R Z5369 u56 56),(R Z7790 u99 99)⟩⟩,⟨⟨Z406,Z1656,Z3315,(R Z6580 u99 99)⟩,⟨Z742,(R u101 Z2311 101),Z3690,(R Z6869 u68 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2620,(R Z4827 u8 8),(R Z7634 u99 99)⟩,⟨(R u27 Z1404 27),Z2946,Z5436,(R u27 Z1404 27)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1510,(R Z3075 u44 44),(R Z5972 u68 68)⟩,⟨(R u74 Z592 74),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3441,(R Z6747 u68 68)⟩,⟨Z796,Z2390,Z3760,(R Z7146 u104 104)⟩,⟨(R u85 Z1175 85),(R u101 (R u85 Z2745 85) 101),Z5086,Z7687⟩⟩,⟨⟨(R Z162 u8 8),(R u27 Z1560 27),Z3175,(R Z6018 u68 68)⟩,⟨(R Z670 u69 69),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3546,(R Z6790 u68 68)⟩,⟨(R (R u18 Z907 18) u50 50),Z2449,Z3833,(R Z7371 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2829 u56 56),Z5215,Z7725⟩⟩,⟨⟨(R Z324 u8 8),Z1617,Z3245,Z6469⟩,⟨(R u74 (R u70 Z714 70) 74),(R u108 Z2259 108),Z3613,(R Z6838 u68 68)⟩,⟨(R u52 Z1009 52),(R Z2485 u104 104),Z4127,(R (R Z7453 u99 99) u104 104)⟩,⟨(R u91 Z1384 91),(R Z2909 u104 104),(R Z5388 u106 106),(R Z7803 u104 104)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R u37 (R u1 Z1678 1) 37),Z3339,(R Z6592 u99 99)⟩,⟨Z759,Z2325,Z3696,(R Z7060 u104 104)⟩,⟨Z1110,(R (R u52 (R (R Z2668 u36 36) u50 50) 52) u56 56),(R (R Z4855 u8 8) u56 56),(R (R Z7652 u99 99) u104 104)⟩,⟨(R u91 Z1426 91),(R u57 Z2952 57),Z5452,(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1515,(R u57 Z3118 57),(R Z5986 u68 68)⟩,⟨(R u108 (R u74 Z607 74) 108),(R u37 Z1961 37),Z3449,(R (R Z6770 u68 68) u99 99)⟩,⟨(R Z802 u8 8),Z2424,Z3799,(R Z7151 u104 104)⟩,⟨(R u85 Z1190 85),(R (R Z2777 u38 38) u56 56),(R Z5134 u56 56),(R Z7702 u99 99)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u27 Z1571 27),Z3199,Z6302⟩,⟨Z681,(R u121 Z2106 121),Z3551,(R (R Z6821 u68 68) u104 104)⟩,⟨(R u27 Z954 27),(R Z2460 u44 44),Z3854,Z7383⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2847,Z5316,(R (R Z7774 u99 99) u104 104)⟩⟩,⟨⟨(R Z348 u69 69),Z1622,Z3277,Z6492⟩,⟨Z724,Z2276,Z3644,(R (R Z6853 u68 68) u99 99)⟩,⟨(R u85 Z1072 85),(R u121 Z2529 121),(R (R Z4764 u8 8) u56 56),(R Z7459 u99 99)⟩,⟨(R u91 Z1389 91),(R u57 Z2929 57),(R Z5408 u56 56),(R Z7809 u104 104)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),(R Z1789 u36 36),Z3353,(R Z6618 u104 104)⟩,⟨Z773,Z2345,Z3715,(R Z7110 u104 104)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R u37 Z2703 37),(R (R Z4894 u8 8) u56 56),(R Z7658 u99 99)⟩,⟨(R Z1469 u21 21),(R u121 (R u114 Z2977 114) 121),Z5591,(R Z1469 u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1501,(R u57 (R u27 Z3014 27) 57),(R Z5734 u56 56)⟩,⟨(R u91 Z550 91),(R u37 Z1881 37),Z3384,(R Z6733 u68 68)⟩,⟨Z778,(R Z2379 u102 102),Z3747,Z7123⟩,⟨(R u70 Z1141 70),(R u101 Z2729 101),Z5065,(R Z7665 u104 104)⟩⟩,⟨⟨(R u1 Z92 1),Z1526,(R u121 Z3144 121),(R (R Z5995 u68 68) u99 99)⟩,⟨Z642,(R u37 Z1972 37),Z3473,(R Z6777 u68 68)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2434,Z3814,Z7342⟩,⟨(R (R Z1224 u8 8) u56 56),(R u114 Z2790 114),Z5176,(R Z7709 u104 104)⟩⟩,⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u102 102),(R u91 Z1591 91),Z3210,(R Z6320 u104 104)⟩,⟨(R u74 (R u70 Z702 70) 74),Z2170,Z3575,(R Z6828 u68 68)⟩,⟨(R u18 Z1001 18),(R u108 Z2467 108),Z3868,Z7428⟩,⟨(R Z1355 u82 82),Z2857,(R Z5348 u56 56),(R Z7786 u99 99)⟩⟩,⟨⟨(R u70 Z382 70),Z1651,Z3303,(R Z6504 u104 104)⟩,⟨Z732,(R u101 Z2304 101),Z3665,(R (R Z6860 u68 68) u104 104)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u52 Z2597 52),(R (R Z4795 u8 8) u56 56),(R Z7466 u104 104)⟩,⟨(R u27 Z1398 27),(R u121 Z2941 121),Z5420,Z7834⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1505,(R u121 (R u91 Z3040 91) 121),(R Z5966 u68 68)⟩,⟨Z565,(R u101 Z1895 101),Z3390,(R (R Z6740 u68 68) u104 104)⟩,⟨Z787,Z2387,Z3754,(R Z7142 u99 99)⟩,⟨Z1158,(R u101 Z2738 101),Z5081,Z7677⟩⟩,⟨⟨(R u65 Z125 65),Z1541,Z3172,(R (R Z6000 u68 68) u104 104)⟩,⟨Z660,(R u101 Z1999 101),Z3491,(R (R Z6785 u68 68) u104 104)⟩,⟨(R u18 Z904 18),Z2439,Z3823,(R Z7365 u99 99)⟩,⟨Z1237,Z2806,(R Z5204 u56 56),Z7720⟩⟩,⟨⟨Z320,(R u91 Z1598 91),Z3233,(R Z6460 u99 99)⟩,⟨(R u74 Z710 74),(R Z2222 u99 99),Z3598,(R Z6834 u68 68)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R u108 Z2474 108),Z3883,(R Z7436 u104 104)⟩,⟨(R u91 Z1380 91),Z2894,(R Z5383 u106 106),(R Z7794 u99 99)⟩⟩,⟨⟨(R u1 Z417 1),Z1658,Z3317,(R Z6589 u99 99)⟩,⟨Z749,(R u101 Z2313 101),Z3691,(R Z6871 u68 68)⟩,⟨Z1095,(R (R Z2641 u99 99) u116 116),(R Z4838 u8 8),(R Z7635 u104 104)⟩,⟨(R u91 Z1421 91),(R u57 Z2947 57),Z5441,(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1511,(R u57 Z3110 57),(R Z5981 u68 68)⟩,⟨(R u108 (R u74 Z595 74) 108),Z1958,Z3443,(R Z6764 u68 68)⟩,⟨(R Z798 u8 8),Z2398,Z3789,(R Z7147 u104 104)⟩,⟨(R u85 Z1176 85),Z2753,Z5104,(R (R Z7697 u99 99) u104 104)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u27 Z1564 27),Z3178,(R Z6022 u68 68)⟩,⟨Z671,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3547,(R Z6791 u68 68)⟩,⟨(R (R u18 Z908 18) u50 50),Z2450,Z3835,(R Z7372 u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z2830 u56 56),(R Z5218 u56 56),(R (R Z7770 u99 99) u104 104)⟩⟩,⟨⟨Z326,Z1618,Z3260,Z6470⟩,⟨(R u74 (R u70 Z715 70) 74),(R u108 (R u100 Z2266 100) 108),Z3616,(R (R (R Z6848 u68 68) u99 99) u104 104)⟩,⟨(R (R Z1036 u68 68) u82 82),(R u121 (R u114 Z2516 114) 121),(R Z4297 u56 56),(R Z7455 u99 99)⟩,⟨(R u91 Z1385 91),(R (R Z2910 u104 104) u116 116),(R Z5393 u56 56),(R Z7805 u104 104)⟩⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u106 106),(R Z1786 u36 36),Z3341,(R Z6594 u99 99)⟩,⟨Z765,Z2329,Z3707,(R Z7073 u99 99)⟩,⟨(R u18 Z1113 18),(R (R u52 (R (R Z2670 u36 36) u50 50) 52) u56 56),(R Z4857 u8 8),(R Z7654 u99 99)⟩,⟨(R u91 Z1430 91),(R u57 Z2953 57),Z5457,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z1519,(R u121 Z3132 121),(R Z5987 u68 68)⟩,⟨(R u108 Z610 108),(R u37 Z1962 37),Z3463,(R (R Z6771 u68 68) u104 104)⟩,⟨Z826,Z2429,Z3805,(R Z7298 u99 99)⟩,⟨Z1194,(R (R (R Z2779 u38 38) u50 50) u56 56),Z5141,(R Z7703 u99 99)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1580 91),Z3200,(R Z6314 u99 99)⟩,⟨Z687,(R (R Z2112 u97 97) u106 106),Z3564,(R Z6823 u68 68)⟩,⟨(R u91 Z977 91),(R Z2461 u44 44),Z3859,Z7385⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2853,Z5322,(R (R Z7775 u99 99) u104 104)⟩⟩,⟨⟨(R Z349 u69 69),Z1623,Z3292,(R Z6498 u99 99)⟩,⟨Z726,(R u37 Z2278 37),Z3645,(R (R Z6854 u68 68) u99 99)⟩,⟨(R u85 Z1073 85),(R u114 (R u98 Z2573 98) 114),(R Z4766 u8 8),(R Z7460 u99 99)⟩,⟨(R u91 Z1392 91),(R u121 Z2931 121),Z5410,(R Z7810 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),Z1791,Z3355,(R Z6620 u104 104)⟩,⟨Z774,Z2348,Z3724,Z7115⟩,⟨(R u85 Z1130 85),(R u37 Z2706 37),(R (R Z4899 u8 8) u56 56),(R Z7659 u99 99)⟩,⟨(R u85 Z1475 85),(R u121 Z2979 121),Z5601,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1502,(R u57 (R u27 Z3015 27) 57),Z5736⟩,⟨(R u91 Z554 91),(R u37 Z1883 37),Z3385,(R Z6736 u68 68)⟩,⟨Z781,(R (R Z2380 u102 102) u106 106),Z3749,(R (R Z7137 u99 99) u104 104)⟩,⟨Z1148,(R u101 Z2732 101),Z5066,(R Z7666 u104 104)⟩⟩,⟨⟨(R u1 Z99 1),Z1527,(R u121 Z3150 121),(R (R Z5996 u68 68) u99 99)⟩,⟨Z643,(R u37 Z1973 37),Z3475,(R Z6781 u68 68)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2435,Z3816,(R Z7344 u99 99)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u114 Z2792 114),(R Z5189 u56 56),(R Z7710 u104 104)⟩⟩,⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R u91 Z1592 91),Z3211,Z6450⟩,⟨(R u70 Z705 70),Z2181,Z3577,(R (R Z6830 u68 68) u99 99)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R u108 Z2468 108),Z3875,Z7429⟩,⟨(R u27 Z1377 27),Z2858,Z5352,(R Z7788 u99 99)⟩⟩,⟨⟨(R u70 Z393 70),Z1653,Z3305,(R (R Z6572 u99 99) u104 104)⟩,⟨Z733,(R u101 Z2307 101),Z3670,(R (R Z6861 u68 68) u104 104)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R u52 Z2600 52),(R Z4797 u8 8),(R Z7467 u104 104)⟩,⟨(R u27 Z1399 27),(R u121 Z2943 121),Z5431,Z7840⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1506,(R u121 (R u91 Z3041 91) 121),(R Z5968 u68 68)⟩,⟨(R (R Z588 u10 10) u44 44),(R u101 Z1896 101),Z3432,(R Z6742 u68 68)⟩,⟨Z789,Z2388,Z3756,(R Z7143 u99 99)⟩,⟨(R Z1170 u21 21),(R u101 Z2740 101),Z5083,Z7681⟩⟩,⟨⟨(R u65 Z126 65),Z1544,Z3173,(R Z6006 u68 68)⟩,⟨(R Z666 u69 69),(R u101 Z2000 101),Z3539,(R Z6787 u68 68)⟩,⟨(R (R u18 Z905 18) u50 50),Z2444,Z3824,(R Z7367 u99 99)⟩,⟨Z1243,Z2824,Z5208,Z7721⟩⟩,⟨⟨(R Z322 u8 8),Z1606,Z3234,(R Z6462 u104 104)⟩,⟨(R u70 Z711 70),(R u108 (R u100 Z2254 100) 108),Z3602,(R Z6836 u68 68)⟩,⟨(R u52 Z1007 52),Z2477,Z3886,Z7439⟩,⟨(R u91 Z1381 91),Z2900,(R Z5385 u106 106),(R Z7795 u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u37 (R u1 Z1672 1) 37),Z3319,(R Z6590 u99 99)⟩,⟨Z752,(R u101 Z2316 101),Z3692,(R Z6872 u68 68)⟩,⟨(R u18 Z1106 18),(R (R Z2644 u99 99) u116 116),(R Z4852 u8 8),Z7638⟩,⟨(R u91 Z1423 91),(R u57 Z2949 57),Z5443,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1512,(R u57 Z3112 57),(R Z5983 u68 68)⟩,⟨(R u74 Z603 74),(R u37 Z1959 37),Z3445,(R Z6767 u68 68)⟩,⟨(R Z799 u8 8),Z2404,Z3794,(R Z7149 u104 104)⟩,⟨(R u85 Z1178 85),(R (R (R Z2774 u38 38) u50 50) u56 56),Z5120,(R Z7699 u99 99)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u27 Z1566 27),Z3186,(R Z6140 u104 104)⟩,⟨Z674,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3548,(R Z6818 u68 68)⟩,⟨(R (R u18 Z909 18) u50 50),Z2451,Z3837,(R Z7374 u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2834,Z5221,(R (R Z7771 u99 99) u104 104)⟩⟩,⟨⟨Z331,Z1620,Z3264,Z6474⟩,⟨(R u74 Z716 74),(R u108 (R u100 Z2267 100) 108),Z3620,(R (R Z6850 u68 68) u99 99)⟩,⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R u121 (R u114 Z2519 114) 121),(R Z4299 u56 56),(R Z7456 u99 99)⟩,⟨(R u91 Z1387 91),(R (R Z2911 u104 104) u116 116),(R Z5399 u56 56),(R Z7806 u104 104)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z1787 u36 36),Z3351,(R Z6596 u99 99)⟩,⟨Z771,Z2341,Z3708,(R Z7074 u104 104)⟩,⟨(R u85 (R u70 Z1124 70) 85),(R (R u52 (R (R Z2673 u36 36) u50 50) 52) u56 56),(R Z4858 u8 8),(R Z7655 u99 99)⟩,⟨Z1447,(R u57 Z2956 57),(R Z5460 u56 56),Z1447⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z1522,(R u121 Z3136 121),(R Z5988 u68 68)⟩,⟨Z618,(R u37 Z1969 37),Z3469,(R Z6773 u68 68)⟩,⟨Z827,Z2431,Z3810,(R Z7299 u104 104)⟩,⟨Z1199,(R u114 Z2780 114),(R Z5144 u56 56),(R Z7704 u99 99)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1584 91),Z3206,(R Z6316 u99 99)⟩,⟨(R u74 Z698 74),(R (R (R Z2139 u10 10) u34 34) u44 44),Z3570,(R Z6824 u68 68)⟩,⟨(R u91 Z980 91),(R u108 Z2462 108),Z3860,Z7386⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2854,(R Z5323 u56 56),(R Z7782 u99 99)⟩⟩,⟨⟨(R Z350 u69 69),Z1626,Z3294,(R Z6499 u99 99)⟩,⟨Z727,(R u37 Z2281 37),Z3649,(R (R Z6855 u68 68) u99 99)⟩,⟨(R u85 Z1077 85),(R u114 (R u98 Z2584 98) 114),(R Z4768 u8 8),(R Z7462 u104 104)⟩,⟨(R u91 Z1393 91),(R u121 Z2933 121),(R Z5412 u56 56),(R Z7811 u104 104)⟩⟩,⟨⟨(R u27 Z524 27),(R u37 Z1878 37),Z3357,(R Z6622 u104 104)⟩,⟨Z775,(R Z2351 u38 38),Z3742,Z7117⟩,⟨(R u85 (R u70 Z1131 70) 85),(R u37 Z2708 37),Z4926,(R Z7661 u104 104)⟩,⟨(R u85 Z1482 85),(R u121 (R u114 Z2981 114) 121),Z5636,(R u85 Z1482 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15736 ok15736)
