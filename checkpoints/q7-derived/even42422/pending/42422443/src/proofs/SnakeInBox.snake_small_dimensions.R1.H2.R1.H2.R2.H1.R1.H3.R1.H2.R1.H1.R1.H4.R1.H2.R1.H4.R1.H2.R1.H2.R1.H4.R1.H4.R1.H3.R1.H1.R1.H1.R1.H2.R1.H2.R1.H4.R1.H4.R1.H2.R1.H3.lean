import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s34137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 1026922979286351930) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 1071971072536854608) (lf 35738221977645) (lf 35738221977645)) (lf 2007269)) (node (node (lf 1122313) (lf 85771571191836) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 98417297514532) (lf 1384489) (lf 1384489)) (node (lf 1581245) (lf 8781289767206029213708) (lf 1581245) (lf 1581245)) (lf 1144045712696983758)) (node (node (lf 11879456909) (lf 878304193193394216) (lf 11879456909) (lf 11879456909)) (node (lf 4228243471) (lf 1071933685114978316) (lf 4228243471) (lf 4228243471)) (node (lf 1794253) (lf 7305793436785970806798) (lf 1794253) (lf 1794253)) (lf 16846119099)) (node (node (lf 1261021641035644936) (lf 1135017070347386952) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9002857884217955877012) (lf 846775147242684452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 7674728330355460833316) (lf 7852433429) (lf 7852433429)) (lf 3522841))) (node (node (node (lf 1138823) (lf 3277151) (lf 1138823) (lf 1138823)) (node (lf 105563720712336) (lf 9371657643955939688476) (lf 105563720712336) (lf 105563720712336)) (node (lf 139100906021037) (lf 6493893499862860808200) (lf 139100906021037) (lf 139100906021037)) (lf 16040911047)) (node (node (lf 6198790635083801870468) (lf 105562781081664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 806229004821676040) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 6493992581253686394892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007251)) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 891790799531458574) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 7305649324896429572116) (lf 13758931085) (lf 13758931085)) (lf 17114833089)) (node (node (lf 1515673) (lf 125353654681700) (lf 1515673) (lf 1515673)) (node (lf 1466535) (lf 1071946879254511652) (lf 1466535) (lf 1466535)) (node (lf 118211661586583) (lf 7674728343549600366652) (lf 118211661586583) (lf 118211661586583)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 6641602578033813061672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 6936669400828223897608) (lf 1564735) (lf 1564735)) (lf 7449960547)) (node (node (lf 6346382602072256233604) (lf 138551552508028) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1342130966160048162) (lf 936823494652878856) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1646665) (lf 8781532961585907662860) (lf 1646665) (lf 1646665)) (lf 8389566517)) (node (node (lf 83418980840616371656237074) (lf 107214464090164) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318524493969) (lf 846758101792555028) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714439) (lf 8781541973183208931348) (lf 16040714439) (lf 16040714439)) (lf 3383707)) (node (node (lf 1286173) (lf 954848892573876252) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 1071953476324278320) (lf 8120639529) (lf 8120639529)) (lf 191323345518676) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 7084387492795500675124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 7231970428395444469768) (lf 12819226783) (lf 12819226783)) (lf 138554170245292)) (node (node (lf 7600842263877932630150) (lf 900805696709787676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390243469) (lf 1112485874379390988) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 8781343811501069385742) (lf 14027399365) (lf 14027399365)) (lf 2023639)) (node (node (lf 2080563219) (lf 1135014320964337722) (lf 2080563219) (lf 2080563219)) (node (lf 1466531) (lf 792718200235491354) (lf 1466531) (lf 1466531)) (node (lf 114912656949392) (lf 7305793443383040573466) (lf 114912656949392) (lf 114912656949392)) (lf 3260687)) (node (node (lf 103914386186381) (lf 94567664582700) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 936856480001851443) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369789603) (lf 3195205)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 10671595665) (lf 109960827240520) (lf 10671595665) (lf 10671595665)) (node (lf 33538661785629) (lf 5460866824533992112136) (lf 33538661785629) (lf 33538661785629)) (lf 16443547813)) (node (node (lf 9740205143286557491204) (lf 107213659177000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 135803645329459) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581233) (lf 6936642381429482881036) (lf 1581233) (lf 1581233)) (lf 1144045712428351662)) (node (node (lf 14026940553) (lf 1026913083346157608) (lf 14026940553) (lf 14026940553)) (node (lf 131403519221927) (lf 693632411363393550) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794255) (lf 8781541969884674048014) (lf 1794255) (lf 1794255)) (lf 16980598973)) (node (node (lf 10268893333) (lf 116561319690324) (lf 10268893333) (lf 10268893333)) (node (lf 516147) (lf 882803944261713956) (lf 516147) (lf 516147)) (node (lf 117112149942421) (lf 8781587017975575740452) (lf 117112149942421) (lf 117112149942421)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 7084324429206577840156) (lf 319523) (lf 319523)) (node (lf 139101174472885) (lf 7674485120582419595272) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694)) (node (node (lf 7379454317793767399558) (lf 116561319952468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416589993) (lf 792708304630841352) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172895966150788) (lf 8781388846397831544844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 837765197531136046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 936826795805245454) (lf 62125695688745) (lf 62125695688745)) (node (lf 663631) (lf 7231916391796985692180) (lf 663631) (lf 663631)) (lf 2080960)) (node (node (lf 32437539397651) (lf 1135033563021803622) (lf 32437539397651) (lf 32437539397651)) (node (lf 2023615) (lf 882803945067020336) (lf 2023615) (lf 2023615)) (node (lf 14363033800) (lf 8781587031169715273788) (lf 14363033800) (lf 14363033800)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 954855486422417448) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 8781343808202534502408) (lf 4228341807) (lf 4228341807)) (lf 1007723)) (node (node (lf 7527046286980775231620) (lf 878296495538143256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1071931485487259656) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 5682263785514463297550) (lf 44535120437257) (lf 44535120437257)) (lf 16980549845)) (node (node (lf 117110136316053) (lf 107214464221236) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 891811142442729492) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 7305649328194964455450) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 33537051025421) (lf 774711504548495400) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 1112496872717058108) (lf 12416622745) (lf 12416622745)) (lf 8523620439) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113757855876) (lf 1135006070466150452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779568176) (lf 7305793433487435923464) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826572574827)) (node (node (lf 9731956877) (lf 1026906486276390940) (lf 9731956877) (lf 9731956877)) (node (lf 11879686285) (lf 882782500765073420) (lf 11879686285) (lf 11879686285)) (node (lf 13490495625) (lf 7305649321597894688782) (lf 13490495625) (lf 13490495625)) (lf 2056315)) (node (node (lf 10671562903) (lf 107215269396544) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 882803943590625306) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 8781541976481743814682) (lf 14430150867) (lf 14430150867)) (lf 3391763)) (node (node (lf 103914386137229) (lf 1026916382216585262) (lf 103914386137229) (lf 103914386137229)) (node (lf 1126004372998078618) (lf 1071964470836232243) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876069) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 10537345169) (lf 1144024266179592264) (lf 10537345169) (lf 10537345169)) (node (lf 95509714830349899919622172) (lf 6936606350433440595976) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15369543845)) (node (node (lf 9740205152083657170948) (lf 95667176431662) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318121824421) (lf 806221308240166920) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 8781316788803793485836) (lf 1614019) (lf 1614019)) (lf 202317723467824)) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 792711603165724686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 6936669407425293664276) (lf 1925315) (lf 1925315)) (lf 2072765)) (node (node (lf 10268876937) (lf 1144031966183538774) (lf 10268876937) (lf 10268876937)) (node (lf 974871) (lf 891811143516471332) (lf 974871) (lf 974871)) (node (lf 134704470204565) (lf 8781496952580097933360) (lf 134704470204565) (lf 134704470204565)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 783712103512260636) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971885) (lf 6493920521460625080328) (lf 139100905971885) (lf 139100905971885)) (lf 15369576617)) (node (node (lf 1269899) (lf 13087408224) (lf 1269899) (lf 1269899)) (node (lf 7181033517) (lf 846775145363636232) (lf 7181033517) (lf 7181033517)) (node (lf 98530627489893313900199942) (lf 7674638245168773726220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691)) (node (node (lf 46730922074131) (lf 900827139535339566) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446953) (lf 693635709898276884) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 7231970434992514236436) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 1270046982634954770) (lf 138551552344184) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1515577) (lf 891809491229130800) (lf 1515577) (lf 1515577)) (node (lf 14228717720) (lf 8781587036667273412678) (lf 14228717720) (lf 14228717720)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 7305649318299359805448) (lf 8523341871) (lf 8523341871)) (lf 16040943843)) (node (node (lf 1216014783430770703) (lf 900827138058944536) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094009381) (lf 806225706555179020) (lf 4094009381) (lf 4094009381)) (node (lf 13490512069) (lf 7231790287708884205582) (lf 13490512069) (lf 13490512069)) (lf 16443416757)) (node (node (lf 7822122132367603810436) (lf 900827140340645946) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446778294416) (lf 936847138716516372) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1513271052884099144) (lf 7231916395095520575514) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3195149)) (node (node (lf 1946329101) (lf 900812294115098664) (lf 1946329101) (lf 1946329101)) (node (lf 1531963) (lf 936852081955274803) (lf 1531963) (lf 1531963)) (lf 1576329145255379022) (lf 3309885))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 1135012667535917120) (lf 6912598055) (lf 6912598055)) (node (lf 1441187618913452080) (lf 8781541966586139164680) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 69826572574767)) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 97316511015049) (lf 97316511015049)) (node (lf 846773498580074636) (lf 891789700019830796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399305) (lf 7231916388498450808846) (lf 14027399305) (lf 14027399305)) (lf 8523833403)) (node (node (lf 14429642899) (lf 107215269527616) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 936847139119169562) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 7305703376888051138596) (lf 14430134419) (lf 14430134419)) (lf 3227925)) (node (node (lf 2080595983) (lf 900818891184865332) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026781) (lf 936857586157355078) (lf 35738222026781) (lf 35738222026781)) (lf 1603345245797105700) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3293533) (lf 1138821) (lf 1138821)) (node (lf 864778000343957648) (lf 138548129792096) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 139101174472891) (lf 8781280757807751200776) (lf 139101174472891) (lf 139101174472891)) (lf 13208400238163494748198)) (node (node (lf 110510650499205) (lf 107214464483380) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766217) (lf 806222407751811080) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 7231817308207136849932) (lf 1613893) (lf 1613893)) (lf 811059)) (node (node (lf 5570256915) (lf 878304193461829676) (lf 5570256915) (lf 5570256915)) (node (lf 1071953480082833550) (lf 1112492471583473678) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432133) (lf 8781343814799604269076) (lf 14027432133) (lf 14027432133)) (lf 17114816751)) (node (node (lf 10268876937) (lf 138551552344160) (lf 10268876937) (lf 10268876937)) (node (lf 1515687) (lf 936838890433151012) (lf 1515687) (lf 1515687)) (node (lf 5839052823) (lf 7674737344151785357360) (lf 5839052823) (lf 5839052823)) (lf 3408169))) (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 963856088607408156) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 7674512142180183867400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 126459139653800)) (node (node (lf 147337511141389) (lf 9664815216) (lf 147337511141389) (lf 147337511141389)) (node (lf 7181033507) (lf 882780301741817864) (lf 7181033507) (lf 7181033507)) (node (lf 7896134315035445444742) (lf 7674692288364302270476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121131093)) (node (node (lf 46732801155093) (lf 1135014320159031342) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 806241100255068180) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449731087) (lf 7305793440084505690132) (lf 7449731087) (lf 7449731087)) (lf 3326211)) (node (node (lf 6862900449933387776138) (lf 774704907478728732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 936845487502917680) (lf 4362543145) (lf 4362543145)) (lf 8389402709) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 810742497369554988) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 7231916385199915925512) (lf 17114341567) (lf 17114341567)) (lf 16980222125)) (node (node (lf 113810124972175) (lf 783712101566103580) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055082509) (lf 806234502648332300) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 6051225688587089690638) (lf 114912455614601) (lf 114912455614601)) (lf 974951)) (node (node (lf 7822230220957885309060) (lf 1026927929907249210) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 1071955127537877012) (lf 417827) (lf 417827)) (node (lf 941365585509941392) (lf 7231970438291049119770) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221)) (node (node (lf 10537361549) (lf 864785696119324716) (lf 10537361549) (lf 10537361549)) (node (lf 4228341787) (lf 1071960072789655603) (lf 4228341787) (lf 4228341787)) (lf 6913040483) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 15503515811) (lf 98415418466312) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171377) (lf 6936615359831718608908) (lf 106115557171377) (lf 106115557171377)) (lf 110621361578709332567638062)) (node (node (lf 114910844559503) (lf 1144021518340046878) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719375) (lf 936825696293617676) (lf 3288719375) (lf 3288719375)) (node (lf 876611) (lf 7231970431693979353102) (lf 876611) (lf 876611)) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 109964249792584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 792723697793630244) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933445) (lf 7305757420083579682852) (lf 5704933445) (lf 5704933445)) (lf 3408153)) (node (node (lf 10671579279) (lf 864793392700719162) (lf 10671579279) (lf 10671579279)) (node (lf 68723570860085) (lf 1071965574978715718) (lf 68723570860085) (lf 68723570860085)) (lf 15369789605) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 105014032031887) (lf 102264245977146) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 1071971068510322768) (lf 35738221977629) (lf 35738221977629)) (lf 1876165)) (node (node (lf 22541666164743) (lf 107212853870620) (lf 22541666164743) (lf 22541666164743)) (node (lf 22542605918217) (lf 135801497608240) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526449) (lf 5682263784414951669772) (lf 12953526449) (lf 12953526449)) (lf 1144045712696983726)) (node (node (lf 14026940557) (lf 878307491728326696) (lf 14026940557) (lf 14026940557)) (node (lf 7449468943) (lf 1112519959240359948) (lf 7449468943) (lf 7449468943)) (node (lf 1925325) (lf 7674728318260832927758) (lf 1925325) (lf 1925325)) (lf 2072701)) (node (node (lf 1261038683667218452) (lf 1144024269602144328) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 466995) (lf 846766897885577252) (lf 466995) (lf 466995)) (node (lf 64327135043605) (lf 8781532974780047196196) (lf 64327135043605) (lf 64327135043605)) (lf 3162395))) (node (node (node (lf 1204359) (lf 3293535) (lf 1204359) (lf 1204359)) (node (lf 105563586494608) (lf 6420241642551826022428) (lf 105563586494608) (lf 105563586494608)) (node (lf 139100906021021) (lf 6936615357632695353352) (lf 139100906021021) (lf 139100906021021)) (lf 16040911015)) (node (node (lf 7379382255801213173892) (lf 105562780491840) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524453) (lf 738665109102297096) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167502018) (lf 7231862344203410636812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007219)) (node (node (lf 10403111059) (lf 1026927928967725100) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 1112497969141694478) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679501) (lf 7674584206371291693076) (lf 1679501) (lf 1679501)) (lf 2081020)) (node (node (lf 1269787) (lf 1135032459752079460) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 846773490995847216) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 8781532987974186729532) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 6862963506918730334248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592315) (lf 7231817306008113594376) (lf 4362592315) (lf 4362592315)) (lf 8255299691)) (node (node (lf 7526974222789667537028) (lf 139651064135806) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1342130966965370924) (lf 936847137911209992) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 7852564565)) (node (node (lf 83418980840616371454885892) (lf 1026919680415924276) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 882803943187972116) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 8781587009179482718228) (lf 13893165199) (lf 13893165199)) (lf 3490055)) (node (node (lf 15944730714125) (lf 85771571429404) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 882808885621522483) (lf 8120639513) (lf 8120639513)) (lf 191321466372124) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 837768493180338228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 7305757404690416893960) (lf 17114325167) (lf 17114325167)) (lf 1135035764260307116)) (node (node (lf 7600842271574581174410) (lf 900827138327379996) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879686309) (lf 846775145632071692) (lf 11879686309) (lf 11879686309)) (node (lf 14027399365) (lf 6493992582353198022670) (lf 14027399365) (lf 14027399365)) (lf 206716307161204)) (node (node (lf 5838659603) (lf 900827140743299136) (lf 5838659603) (lf 5838659603)) (node (lf 1466515) (lf 806241100657721370) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 7674728324857902694426) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 10537312397) (lf 94567664648236) (lf 10537312397) (lf 10537312397)) (node (lf 1126004373065261234) (lf 936856486645727300) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504007331) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 12953313437) (lf 1035937875122503752) (lf 12953313437) (lf 12953313437)) (node (lf 68723570810925) (lf 5682227753418909384712) (lf 68723570810925) (lf 68723570810925)) (lf 15369543845)) (node (node (lf 9740205152082650513412) (lf 94567664803884) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 114361222750288) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 7231790286609372577804) (lf 1597507) (lf 1597507)) (lf 62129856716849)) (node (node (lf 114910844559497) (lf 1026927928699289640) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015240155279) (lf 806229005224329230) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 8781587005880947834894) (lf 1925327) (lf 1925327)) (lf 16980598973)) (node (node (lf 84122774184073) (lf 1135023667417153620) (lf 84122774184073) (lf 84122774184073)) (node (lf 417831) (lf 882795694904606756) (lf 417831) (lf 417831)) (node (lf 16443416773) (lf 7231970450385677025328) (lf 16443416773) (lf 16443416773)) (lf 3293467))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 8412490002516081475612) (lf 811043) (lf 811043)) (node (lf 106115557073053) (lf 8781289765007005958152) (lf 106115557073053) (lf 106115557073053)) (lf 15504023753)) (node (node (lf 7379454317793767399556) (lf 117660831580246) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653513) (lf 806241099449761800) (lf 11879653513) (lf 11879653513)) (node (lf 1630279) (lf 6936768482219049484300) (lf 1630279) (lf 1630279)) (lf 2056371)) (node (node (lf 1220629) (lf 878304193596047406) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 1112503466699915278) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 7305703368091958116372) (lf 7449747535) (lf 7449747535)) (lf 2064576)) (node (node (lf 32437673615379) (lf 1144040762276560998) (lf 32437673615379) (lf 32437673615379)) (node (lf 1368215) (lf 1112496871911751728) (lf 1368215) (lf 1368215)) (node (lf 117661972889752) (lf 7674737355146901635140) (lf 117661972889752) (lf 117661972889752)) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 6641611587432091074604) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 6493992579054663139336) (lf 4228341791) (lf 4228341791)) (lf 1958123)) (node (node (lf 1171471) (lf 783709907374686232) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 1071955126732570632) (lf 3288703013) (lf 3288703013)) (node (lf 1477224663142154248) (lf 6051198666989325418510) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16980549813)) (node (node (lf 99516339626117) (lf 107214464286772) (lf 99516339626117) (lf 99516339626117)) (node (lf 797232803100295312) (lf 891794098066341908) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192777) (lf 7674584209669826576410) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 1946378253) (lf 783718703803252776) (lf 1946378253) (lf 1946378253)) (node (lf 12953526441) (lf 891816085010481203) (lf 12953526441) (lf 12953526441)) (lf 6510272543) (lf 3391803))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368103) (lf 864793389479493690) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 7674728314962298044424) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129856929839)) (node (node (lf 97316511015053) (lf 1026927927893983260) (lf 97316511015053) (lf 97316511015053)) (node (lf 12684992677) (lf 1112496869495832588) (lf 12684992677) (lf 12684992677)) (node (lf 13490495625) (lf 7674584203072756809742) (lf 13490495625) (lf 13490495625)) (lf 8523849851)) (node (node (lf 10268893319) (lf 1026926277485690944) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299813) (lf 891797393312735258) (lf 64325524299813) (lf 64325524299813)) (node (lf 14698586323) (lf 8781587012478017601562) (lf 14698586323) (lf 14698586323)) (lf 3424531)) (node (node (lf 846763051944411276) (lf 95667176210478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 1071964475467087940) (lf 1548349) (lf 1548349)) (lf 55531981545509) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (node (lf 12953297049) (lf 116557897007188) (lf 12953297049) (lf 12953297049)) (node (lf 95509714816837451367415836) (lf 7231754255613330292744) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 134705543946405)) (node (node (lf 110510650499207) (lf 95667175841838) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766245) (lf 630578722608611336) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 6051225687487578062860) (lf 1630403) (lf 1630403)) (lf 958515)) (node (node (lf 1812111379) (lf 783720902490964012) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 806241099852414990) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 7231817312605183361044) (lf 1925339) (lf 1925339)) (lf 16980549821)) (node (node (lf 12416393365) (lf 125357412614240) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123072213014) (lf 1112497970618089508) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098995421161226388) (lf 7305793455477668479024) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 1017911383462019235) (lf 6862999529118679597084) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905971869) (lf 6936642379230459625480) (lf 139100905971869) (lf 139100905971869)) (lf 15436906696)) (node (node (lf 1155085) (lf 125353990381668) (lf 1155085) (lf 1155085)) (node (lf 3959791651) (lf 846751504722788360) (lf 3959791651) (lf 3959791651)) (node (lf 98531217785703672605851654) (lf 8781442889593360089100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224480056518695862450)) (node (node (lf 46732801122323) (lf 1026916381881040942) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681343016) (lf 806229005626982420) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 7305757411287486660628) (lf 5302181903) (lf 5302181903)) (lf 3260675)) (node (node (lf 1270046982769172498) (lf 900803498022076440) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4362543157) (lf 1112497971423395888) (lf 4362543157) (lf 4362543157)) (lf 14698569883) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 7084360466799689891884) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 7674584199774221926408) (lf 12953575611) (lf 12953575611)) (lf 16846282987)) (node (node (lf 9961593105864873598982) (lf 954870333587488792) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3020201997) (lf 806229005090111500) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 7305577264003856629774) (lf 110514274869385) (lf 110514274869385)) (lf 1135041811574325428)) (node (node (lf 7822230220957885309074) (lf 954870335869190202) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466419) (lf 936830094340128788) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756686) (lf 7305703371390492999706) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3244301)) (node (node (lf 4093878293) (lf 783720902826508332) (lf 4093878293) (lf 4093878293)) (node (lf 4228358203) (lf 936852088599216188) (lf 4228358203) (lf 4228358203)) (lf 1576312651909808158) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 109958679756872) (lf 11745435815) (lf 11745435815)) (node (lf 12953575601) (lf 8781587002582412951560) (lf 12953575601) (lf 12953575601)) (lf 61030076833839)) (node (node (lf 114908697059465) (lf 963877533244899358) (lf 114908697059465) (lf 114908697059465)) (node (lf 1433647) (lf 1112497969007476748) (lf 1433647) (lf 1433647)) (node (lf 1646729) (lf 7305703364793423233038) (lf 1646729) (lf 1646729)) (lf 17114833147)) (node (node (lf 10671546503) (lf 107215269593152) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447573) (lf 1071941381091909658) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 7674638258362913259556) (lf 14698569875) (lf 14698569875)) (lf 3277077)) (node (node (lf 2080563215) (lf 954862086713409588) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311931) (lf 936857582130823238) (lf 68723839311931) (lf 68723839311931)) (lf 13134604253569890156580) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 86871888822416) (lf 6420169582758764707864) (lf 86871888822416) (lf 86871888822416)) (node (lf 103916399665325) (lf 5460875831733246869512) (lf 103916399665325) (lf 103916399665325)) (lf 13208400242012120989734)) (node (node (lf 92919001391241) (lf 102264246198330) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222821) (lf 666607515064238088) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 7305604284502109274124) (lf 55531042054213) (lf 55531042054213)) (lf 111830139851395718072385586)) (node (node (lf 82814444134824463330082835) (lf 878307491996762156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176731410574) (lf 882803942785318926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712333) (lf 6493992585651732906004) (lf 1712333) (lf 1712333)) (lf 17114816703)) (node (node (lf 12416393365) (lf 139651063988320) (lf 12416393365) (lf 12416393365)) (node (lf 1515671) (lf 1112503468176310308) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 8781541988576371720240) (lf 14430134471) (lf 14430134471)) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 9371909845535072895004) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 8781316786604770230280) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15436677288)) (node (node (lf 1206988891270258692) (lf 13087408240) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7181131823) (lf 1112496869227397128) (lf 7181131823) (lf 7181131823)) (node (lf 8486430125394151096454) (lf 8781496932788888633356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131061)) (node (node (lf 46732801187861) (lf 878304193998700596) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 792714906264010772) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 7674728321559367811092) (lf 14027448519) (lf 14027448519)) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 810733704497758236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 1112503468981616688) (lf 4362543129) (lf 4362543129)) (lf 6510256157) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 7084387488397454164012) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325103) (lf 7305703361494888349704) (lf 12819325103) (lf 12819325103)) (lf 138554170441932)) (node (node (lf 96217938911367) (lf 810733699330375708) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538393350157) (lf 738667312688955404) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646791) (lf 7231817309306648477710) (lf 1646791) (lf 1646791)) (lf 974935)) (node (node (lf 1677910035) (lf 1035935129162006586) (lf 1677910035) (lf 1677910035)) (node (lf 417811) (lf 1071938083161489428) (lf 417811) (lf 417811)) (node (lf 941365585509941392) (lf 7305757414586021543962) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 12684861595) (lf 900814493138354220) (lf 12684861595) (lf 12684861595)) (node (lf 8254873627) (lf 1071960077420576828) (lf 8254873627) (lf 8254873627)) (lf 7181475939) (lf 3522881))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 98416223772692) (lf 11745419399) (lf 11745419399)) (node (lf 12953559225) (lf 7231763265011608305676) (lf 12953559225) (lf 12953559225)) (lf 110621361574202983892762670)) (node (node (lf 9731940489) (lf 878296496611885096) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1112503466565697548) (lf 7449485359) (lf 7449485359)) (node (lf 181426532761666) (lf 7305757407988951777294) (lf 181426532761666) (lf 181426532761666)) (lf 17114816731)) (node (node (lf 1253401) (lf 1035937878545055816) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 806241101328810020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933397) (lf 7674692301558441803812) (lf 5704933397) (lf 5704933397)) (lf 3424537)) (node (node (lf 12819095707) (lf 900822189719748666) (lf 12819095707) (lf 12819095707)) (node (lf 33539064438813) (lf 1071965570952183878) (lf 33539064438813) (lf 33539064438813)) (lf 15369789637) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 855771350710796430) (lf 1135009370343440442) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311925) (lf 1112519963803762768) (lf 68723839311925) (lf 68723839311925)) (lf 1876133)) (node (node (lf 40134926082057) (lf 107212988088350) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 135802302988339) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526449) (lf 6051198665889813790732) (lf 12953526449) (lf 12953526449)) (lf 1076488969238724782)) (node (node (lf 114910844559501) (lf 954870334661230632) (lf 114910844559501) (lf 114910844559501)) (node (lf 91277957943850287122137102) (lf 666610813599121422) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679499) (lf 8781532962685419290638) (lf 1679499) (lf 1679499)) (lf 1711436586065756220)) (node (node (lf 1261038683667218440) (lf 116561319559252) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516153) (lf 1112492473059868708) (lf 516153) (lf 516153)) (node (lf 14295916741) (lf 7674737337554715590692) (lf 14295916741) (lf 14295916741)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 7231763262812585050120) (lf 106115557138605) (lf 106115557138605)) (lf 15503777959)) (node (node (lf 7379454313395251101828) (lf 107215269789760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342749833) (lf 806234502379896840) (lf 11342749833) (lf 11342749833)) (node (lf 7822338331541218279556) (lf 7305649320498383061004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023603)) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 936826793187762190) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 8781388850795878055956) (lf 1695823) (lf 1695823)) (lf 17047716032)) (node (node (lf 17044376608787) (lf 1144039659006836836) (lf 17044376608787) (lf 17044376608787)) (node (lf 1564839) (lf 846775148047990832) (lf 1564839) (lf 1564839)) (node (lf 14430052505) (lf 7674737350748855124028) (lf 14430052505) (lf 14430052505)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7379508369780556333096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 7305604282303086018568) (lf 4362592303) (lf 4362592303)) (lf 909419)) (node (node (lf 7527046280383705464964) (lf 878287699444989976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1342130966965354530) (lf 936823497270362120) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 40136939708425) (lf 8781541968785162420236) (lf 40136939708425) (lf 40136939708425)) (lf 7852564533)) (node (node (lf 83418980840616371656237060) (lf 1026927929504596020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751766673) (lf 1112496870032703508) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714383) (lf 6936714446720102334490) (lf 16040714383) (lf 16040714383)) (lf 3178761)) (node (node (lf 33537051025429) (lf 1134992877669023772) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 882808893070671932) (lf 12953526453) (lf 12953526453)) (lf 191323345518620) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 864790090944610356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 7674692286165279014920) (lf 17114325151) (lf 17114325151)) (lf 138553767592108)) (node (node (lf 7600842271574514024582) (lf 954870333855924252) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 882782497342382092) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 6936714440123032567822) (lf 114912455598217) (lf 114912455598217)) (lf 1693419988264583224)) (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 846761396367941658) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 8781532969282489057306) (lf 5839151123) (lf 5839151123)) (lf 3326223)) (node (node (lf 12684861589) (lf 810743600102408238) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 936856482619195460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15772442787) (lf 3260741)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 12953313433) (lf 109960827371592) (lf 12953313433) (lf 12953313433)) (node (lf 68723570810909) (lf 6051162634893771505672) (lf 68723570810909) (lf 68723570810909)) (lf 16443547845)) (node (node (lf 79791760605869319544422404) (lf 94567664214060) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920724719606218145828) (lf 135805658841139) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 565315) (lf 7305577262904345001996) (lf 565315) (lf 565315)) (lf 202317723713616)) (node (node (lf 14027202705) (lf 107213658914856) (lf 14027202705) (lf 14027202705)) (node (lf 131404458762415) (lf 738668407637180430) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695883) (lf 6051225691885624573972) (lf 1695883) (lf 1695883)) (lf 2072821)) (node (node (lf 10268893321) (lf 117660831187030) (lf 10268893321) (lf 10268893321)) (node (lf 417815) (lf 1112496871106445348) (lf 417815) (lf 417815)) (node (lf 14295802005) (lf 7305757426680649449520) (lf 14295802005) (lf 14295802005)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 774704905331245084) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 5682263782215928414216) (lf 139101174472877) (lf 139101174472877)) (lf 15504023721)) (node (node (lf 1155211) (lf 9664815200) (lf 1155211) (lf 1155211)) (node (lf 12416524425) (lf 1112485874110955528) (lf 12416524425) (lf 12416524425)) (node (lf 56630687899719) (lf 7231916387398939181068) (lf 56630687899719) (lf 56630687899719)) (lf 1859795)) (node (node (lf 15944596496403) (lf 878307492130979886) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672361) (lf 1071934784022142990) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436465167) (lf 7674638249566820237332) (lf 5436465167) (lf 5436465167)) (lf 3162371)) (node (node (lf 1270031589472165906) (lf 13087211632) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 2023591) (lf 891809487940640816) (lf 2023591) (lf 2023591)) (node (lf 14363033752) (lf 8781541999571487998020) (lf 14363033752) (lf 14363033752)) (lf 3440943))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 6862972516317008347180) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 6936714436824497684488) (lf 8523341883) (lf 8523341883)) (lf 1925347)) (node (node (lf 1216014782356905990) (lf 878297595049787416) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094042157) (lf 1112519958971924488) (lf 4094042157) (lf 4094042157)) (node (lf 114912455614661) (lf 6493920524759159963662) (lf 114912455614661) (lf 114912455614661)) (lf 16443547861)) (node (node (lf 117110136348821) (lf 1135014320561684532) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446912544912) (lf 1112497969544347668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396716473473078771784) (lf 8781388854094412939290) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3326217)) (node (node (lf 4093878299) (lf 810740301567524904) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 891816092325429308) (lf 12953526425) (lf 12953526425)) (lf 8523620383) (lf 3195197))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1135009369001033786) (lf 3154452519) (lf 3154452519)) (node (lf 1441187619047702576) (lf 8781532959386884407304) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 69826572574823)) (node (node (lf 114908697059469) (lf 1135014318951071772) (lf 114908697059469) (lf 114908697059469)) (node (lf 11611185293) (lf 891789696731340812) (lf 11611185293) (lf 11611185293)) (node (lf 1712329) (lf 8781388847497343172622) (lf 1712329) (lf 1712329)) (lf 8389615723)) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 891811142845382682) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 6936768495413189017636) (lf 14295916691) (lf 14295916691)) (lf 3490067)) (node (node (lf 1302559) (lf 837768496401563700) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 1112519962998456388) (lf 35738222026805) (lf 35738222026805)) (lf 64328208785445) (lf 3211591)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12953297041) (lf 1135023663994601556) (lf 12953297041) (lf 12953297041)) (node (lf 95509714830349899516968988) (lf 7305541231908302716936) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1892455)) (node (node (lf 92919001325703) (lf 107214061830190) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824393) (lf 1112466082901360648) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 6493947545257412608012) (lf 1728707) (lf 1728707)) (lf 1007715)) (node (node (lf 5570207763) (lf 878297596391964716) (lf 5570207763) (lf 5570207763)) (node (lf 855780697969049742) (lf 846754799298174990) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925259) (lf 7305604288900155785236) (lf 1925259) (lf 1925259)) (lf 2089087)) (node (node (lf 1253525) (lf 126456924258400) (lf 1253525) (lf 1253525)) (node (lf 1515699) (lf 936838887815667748) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 7674728336952530599984) (lf 1761367) (lf 1761367)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7822230220953321111580) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 7231790284410349322248) (lf 139100905906333) (lf 139100905906333)) (lf 15436906664)) (node (node (lf 147336437276676) (lf 125357412974692) (lf 147336437276676) (lf 147336437276676)) (node (lf 7181131821) (lf 1112492471180820488) (lf 7181131821) (lf 7181131821)) (node (lf 98531217821735768159698950) (lf 7231970430594467725324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389599349)) (node (node (lf 29139004497941) (lf 107214061568046) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126824) (lf 806234503185203220) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 909391) (lf 7674692292762348781588) (lf 909391) (lf 909391)) (lf 3293443)) (node (node (lf 102815008792731) (lf 83572548173848) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 936845484885434416) (lf 3825639449) (lf 3825639449)) (lf 16846119067) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 7379508371979579588652) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 8781388844198808289288) (lf 12953575599) (lf 12953575599)) (lf 16980418733)) (node (node (lf 96216999387271) (lf 1026904287253135384) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094009357) (lf 1112473779751305228) (lf 4094009357) (lf 4094009357)) (node (lf 14027399367) (lf 7674512145478718750734) (lf 14027399367) (lf 14027399367)) (lf 991351)) (node (node (lf 7822230218758660702340) (lf 102263910301754) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 1112503467102568468) (lf 434227) (lf 434227)) (node (lf 114912858284177) (lf 7674638252865355120666) (lf 114912858284177) (lf 114912858284177)) (lf 3260685)) (node (node (lf 4093878285) (lf 810742500590780460) (lf 4093878285) (lf 4093878285)) (node (lf 34638710399003) (lf 936852084572684348) (lf 34638710399003) (lf 34638710399003)) (lf 1576329145255313438) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 15503532199) (lf 125352379547748) (lf 15503532199) (lf 15503532199)) (node (lf 12953575601) (lf 6051171644292049518604) (lf 12953575601) (lf 12953575601)) (lf 69826438291503)) (node (node (lf 11879456911) (lf 107212987695134) (lf 11879456911) (lf 11879456911)) (node (lf 3288719399) (lf 936825693676134412) (lf 3288719399) (lf 3288719399)) (node (lf 647235) (lf 7674638246268285353998) (lf 647235) (lf 647235)) (lf 16980599019)) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1071955127940530202) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 8781442902787499622436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293461)) (node (node (lf 4228112399) (lf 98965711093812) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504365) (lf 1112503470458011718) (lf 33539064504365) (lf 33539064504365)) (lf 1876195) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 105563720745112) (lf 7895918118056491204636) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100906021045) (lf 5682236760618164142088) (lf 139100906021045) (lf 139100906021045)) (lf 16040911075)) (node (node (lf 110511187435657) (lf 102264245608506) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 806225706286743560) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953868501719538221060) (lf 7674539165976971395084) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023669)) (node (node (lf 10134659219) (lf 900827139401121836) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 891790796242968590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 6936714443421567451156) (lf 14027432077) (lf 14027432077)) (lf 17114718399)) (node (node (lf 12416393353) (lf 125353654616164) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 1071946878650048548) (lf 2023609) (lf 2023609)) (node (lf 14430134423) (lf 8781587024572645507120) (lf 14430134423) (lf 14430134423)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3506535) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 1144000075715575836) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 6051225685288554807304) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15302459560)) (node (node (lf 86321394720901) (lf 9664815224) (lf 86321394720901) (lf 86321394720901)) (node (lf 7181131811) (lf 891787497708085256) (lf 7181131811) (lf 7181131811)) (node (lf 8486466154191170060422) (lf 7305793435686459179020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389566565)) (node (node (lf 83417800140907063963435012) (lf 878307492533633076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526737) (lf 846758097833058324) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730831) (lf 8781532965983954173972) (lf 16040730831) (lf 16040730831)) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 837755302262030364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 1071953475719815216) (lf 8120705081) (lf 8120705081)) (lf 8389402653) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 837764095133827116) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 7674638242969750470664) (lf 12819325087) (lf 12819325087)) (lf 138554170441900)) (node (node (lf 6420178585566483398790) (lf 878300893853155356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538124849165) (lf 1112479277309526028) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 7305604285601620901902) (lf 13490512009) (lf 13490512009)) (lf 2089207)) (node (node (lf 2080579607) (lf 107214866874426) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 738675004706947098) (lf 1482931) (lf 1482931)) (node (lf 114912791199888) (lf 7674692296060883664922) (lf 114912791199888) (lf 114912791199888)) (lf 3211535)) (node (node (lf 86322065875085) (lf 94567664451628) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 891820490371940420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7181492323) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 135800021213210) (lf 15503581351) (lf 15503581351)) (node (lf 12953559217) (lf 7305550241306580729868) (lf 12953559217) (lf 12953559217)) (lf 140203773452495)) (node (node (lf 97316510998665) (lf 878297596123529256) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060943) (lf 1071933684510515212) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695949) (lf 7674692289463813898254) (lf 1695949) (lf 1695949)) (lf 17114816699)) (node (node (lf 13745439023113) (lf 109964249923656) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 792723702357032996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 8781496945983028166692) (lf 7852433477) (lf 7852433477)) (lf 3473689)) (node (node (lf 10671546511) (lf 954865385248292922) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860077) (lf 1112519963132674118) (lf 68723570860077) (lf 68723570860077)) (lf 15369789605) (lf 3260747))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 10671595673) (lf 105562780729408) (lf 10671595673) (lf 10671595673)) (node (lf 35738221912093) (lf 5239505895649074839560) (lf 35738221912093) (lf 35738221912093)) (lf 16443547845)) (node (node (lf 9740061028098481635332) (lf 92368641548328) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 108863664611398) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581241) (lf 6493920523659648335884) (lf 1581241) (lf 1581241)) (lf 1144045712696787118)) (node (node (lf 11879456905) (lf 963877533915988008) (lf 11879456905) (lf 11879456905)) (node (lf 97318524477583) (lf 806225706689396750) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695939) (lf 7674737325460087685134) (lf 1695939) (lf 1695939)) (lf 2072827)) (node (node (lf 1261038683667202056) (lf 1026937272601968724) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 466967) (lf 882795691481915428) (lf 466967) (lf 466967)) (node (lf 14295916693) (lf 8781541981979301953572) (lf 14295916693) (lf 14295916693)) (lf 3244315))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 6862963500321660567580) (lf 303139) (lf 303139)) (node (lf 106115557138589) (lf 7305550239107557474312) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526599)) (node (node (lf 7379454317793297612932) (lf 109964250185800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 1112479277041090568) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 7674584201973245181964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056419)) (node (node (lf 14161240211) (lf 878300895061114926) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 936847138313863182) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 6936768486617095995412) (lf 5436465223) (lf 5436465223)) (lf 17047716032)) (node (node (lf 32437673631771) (lf 126456924405862) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 846773494955343920) (lf 1564823) (lf 1564823)) (node (lf 14295834777) (lf 8781541995173441486908) (lf 14295834777) (lf 14295834777)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 810740299420041256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 7674539163777948139528) (lf 4362592287) (lf 4362592287)) (lf 876643)) (node (node (lf 7527046286980976582794) (lf 878294296514854936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1342130966965370914) (lf 1112503466297262088) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 44535120453641) (lf 8781587004781436207116) (lf 44535120453641) (lf 44535120453641)) (lf 16980549861)) (node (node (lf 99516339658901) (lf 1035935128759353396) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751733905) (lf 891794094777851924) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071971074416623758) (lf 7231862351899992031258) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3211529)) (node (node (lf 1946378261) (lf 1144000076923781148) (lf 1946378261) (lf 1946378261)) (node (lf 12416622761) (lf 882808889044140092) (lf 12416622761) (lf 12416622761)) (lf 191323345420316) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 900818887963639860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (lf 1957999)) (node (node (lf 79724190736521) (lf 107212853477404) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685025453) (lf 882803942651101196) (lf 12685025453) (lf 12685025453)) (node (lf 1646789) (lf 7231862345302922264590) (lf 1646789) (lf 1646789)) (lf 206716307161144)) (node (node (lf 10268893331) (lf 963877535526600768) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286629) (lf 846775146571595802) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470386349580669698066) (lf 7674737332057157451802) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3358995)) (node (node (lf 12684861581) (lf 837765197866680366) (lf 12684861581) (lf 12684861581)) (node (lf 1126003273486450842) (lf 1112503470323793988) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8634112179769926238370) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3342675) (lf 286739) (lf 286739)) (node (lf 12953313425) (lf 109960827437128) (lf 12953313425) (lf 12953313425)) (node (lf 95507501207548606221221916) (lf 6493884492663606050824) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16443547813)) (node (node (lf 9740205152083657170950) (lf 107213927612460) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920724719606218145800) (lf 630578718045208584) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 7674512144379207122956) (lf 581699) (lf 581699)) (lf 202317723713584)) (node (node (lf 7674638247921714299016) (lf 107213658980392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403519221903) (lf 806234502782550030) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794243) (lf 6493947549655459119124) (lf 1794243) (lf 1794243)) (lf 16980549821)) (node (node (lf 1253527) (lf 1035945575126450262) (lf 1253527) (lf 1253527)) (node (lf 516135) (lf 891802890870874148) (lf 516135) (lf 516135)) (node (lf 16443416725) (lf 7674692308155511570480) (lf 16443416725) (lf 16443416725)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 774704905868115996) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 6051198663690790535176) (lf 103915996946589) (lf 103915996946589)) (lf 15503794345)) (node (node (lf 1171595) (lf 9664462915) (lf 1171595) (lf 1171595)) (node (lf 6789194545579406164104) (lf 846751500763291656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768226848834) (lf 7305703363693911605260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1859763)) (node (node (lf 29138736029715) (lf 900815592314437678) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 1071955127135223822) (lf 62126769446957) (lf 62126769446957)) (node (lf 647239) (lf 8781442893991406600212) (lf 647239) (lf 647239)) (lf 3195139)) (node (node (lf 1270046982769180699) (lf 138551552344176) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9076653869361316282518) (lf 891811144321777712) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14362935448) (lf 8781587035567761784900) (lf 14362935448) (lf 14362935448)) (lf 3522863))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 7379481350381815316524) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228243487) (lf 7231862342004387381256) (lf 4228243487) (lf 4228243487)) (lf 2056427)) (node (node (lf 1216014783430647814) (lf 878300893584719896) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288702989) (lf 806222408020246540) (lf 3288702989) (lf 3288702989)) (node (lf 13490512069) (lf 6936642382528994508814) (lf 13490512069) (lf 13490512069)) (lf 16443547829)) (node (node (lf 6641530511650192507012) (lf 878307492936286266) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864788446912512144) (lf 936830091722645524) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1513262256791076936) (lf 6936768489915630878746) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3178765)) (node (node (lf 33537050976269) (lf 837761899331797032) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 891816088298897468) (lf 12416524441) (lf 12416524441)) (lf 8523538463) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 900825485033406528) (lf 6912548903) (lf 6912548903)) (node (lf 1441187619047669808) (lf 7674737322161552801800) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 62129856897071)) (node (node (lf 9731956873) (lf 878307491057238046) (lf 9731956873) (lf 9731956873)) (node (lf 12684992653) (lf 891811141905858572) (lf 12684992653) (lf 12684992653)) (node (lf 14027399305) (lf 6936768483318561112078) (lf 14027399305) (lf 14027399305)) (lf 8389615675)) (node (node (lf 10671546515) (lf 1035935129564659776) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 936833390257528858) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 7231916400593078714404) (lf 14698602707) (lf 14698602707)) (lf 3178773)) (node (node (lf 2080595991) (lf 864790094165835828) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 936857579513495603) (lf 35738222026797) (lf 35738222026797)) (lf 1603345245797105732) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 12953264273) (lf 9664659552) (lf 12953264273) (lf 12953264273)) (node (lf 106115557187757) (lf 7674476113383164837896) (lf 106115557187757) (lf 106115557187757)) (lf 13208400242012121219110)) (node (node (lf 110512261111943) (lf 98965711314996) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653543) (lf 639585917299965960) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 6936669403027247153164) (lf 1859779) (lf 1859779)) (lf 811091)) (node (node (lf 1812127763) (lf 878300894926897196) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410598) (lf 846775145766289422) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8634058124478226382986) (lf 7674539170375017906196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 14093884496544902529086)) (node (node (lf 101715094446217) (lf 13087211616) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 936847139790258212) (lf 1564857) (lf 1564857)) (node (lf 5839151175) (lf 8781532981377116962864) (lf 5839151175) (lf 5839151175)) (lf 3375401))) (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 837755300114546716) (lf 55528088969251) (lf 55528088969251)) (node (lf 7084401006900703232156) (lf 7305577260705321746440) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 126459139653800)) (node (node (lf 147337511018500) (lf 126456924602470) (lf 147337511018500) (lf 147337511018500)) (node (lf 3959808035) (lf 882803942382665736) (lf 3959808035) (lf 3959808035)) (node (lf 8486466157489772093634) (lf 7305757406889440149516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8121131109)) (node (node (lf 46731190542357) (lf 107214061633582) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661736) (lf 792714901700608020) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 647183) (lf 8781496937186935144468) (lf 647183) (lf 647183)) (lf 3318163)) (node (node (lf 120407194837147) (lf 711654512695427100) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 936847140595564592) (lf 8120639541) (lf 8120639541)) (lf 137453652033690) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 7822230229749414133804) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 6936768480020026228744) (lf 12953575583) (lf 12953575583)) (lf 15369609389)) (node (node (lf 96217938927759) (lf 878294296783290396) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538393350181) (lf 738667308125552652) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 8781316789903305113614) (lf 14027399367) (lf 14027399367)) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 1026922978950807610) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 1071938082557026324) (lf 483379) (lf 483379)) (node (lf 114912791199944) (lf 8781442897289941483546) (lf 114912791199944) (lf 114912791199944)) (lf 3293453)) (node (node (lf 10537361557) (lf 837764098355052588) (lf 10537361557) (lf 10537361557)) (node (lf 4094124059) (lf 1112503469786923068) (lf 4094124059) (lf 4094124059)) (lf 794705) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 11745419427) (lf 135798813253640) (lf 11745419427) (lf 11745419427)) (node (lf 1581247) (lf 6493893502061884063756) (lf 1581247) (lf 1581247)) (lf 110620845065368920025317422)) (node (node (lf 14026940559) (lf 1026907585788018718) (lf 14026940559) (lf 14026940559)) (node (lf 4228259887) (lf 936847138179645452) (lf 4228259887) (lf 4228259887)) (node (lf 876623) (lf 8781442890692871716878) (lf 876623) (lf 876623)) (lf 16980599003)) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 103915996881045) (lf 1071941381696372762) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 7231970443788607258660) (lf 1744981) (lf 1744981)) (lf 3375385)) (node (node (lf 10671579287) (lf 1144013271063314484) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 1071965570347876403) (lf 33539064504349) (lf 33539064504349)) (lf 15369789637) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 105563720745104) (lf 711654509474201628) (lf 105563720745104) (lf 105563720745104)) (node (lf 103916399599773) (lf 6051171642093026263048) (lf 103916399599773) (lf 103916399599773)) (lf 15504007367)) (node (node (lf 110512261177481) (lf 107214867136570) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653541) (lf 693629112828510216) (lf 11879653541) (lf 11879653541)) (node (lf 11953940559313576148996) (lf 8781343810401557757964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056437)) (node (node (lf 10403094675) (lf 954870334929666092) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 891811142040076302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679557) (lf 7231862348601457147924) (lf 1679557) (lf 1679557)) (lf 1148555360443678910)) (node (node (lf 1253513) (lf 125357412712548) (lf 1253513) (lf 1253513)) (node (lf 1564851) (lf 1071955128611618852) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 7305793462074738245692) (lf 14430036119) (lf 14430036119)) (lf 3506473))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 6420241649148895789096) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 6493947543058389352456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1925227)) (node (node (lf 95118293082253) (lf 13087408248) (lf 95118293082253) (lf 95118293082253)) (node (lf 1342104577880981538) (lf 891811141637423112) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466157489704943750) (lf 7674728317161321299980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389566549)) (node (node (lf 83418980732527781374738436) (lf 954870335466537012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 846775146168942612) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448463) (lf 7674737328758622568468) (lf 14027448463) (lf 14027448463)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 864776900026302492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 1071955129416925232) (lf 3825541145) (lf 3825541145)) (lf 8389304349) (lf 3359031))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 837764096207568940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 8781442887394336833544) (lf 17114325179) (lf 17114325179)) (lf 128658162942124)) (node (node (lf 7600770206283894702214) (lf 878307490923020316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 806241099718197260) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512009) (lf 7674539167076483022862) (lf 13490512009) (lf 13490512009)) (lf 2023655)) (node (node (lf 5838675991) (lf 107214866939962) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 806234503587856410) (lf 1532083) (lf 1532083)) (node (lf 114912791167120) (lf 8781496940485470027802) (lf 114912791167120) (lf 114912791167120)) (lf 3244303)) (node (node (lf 103914386186389) (lf 1026915282704957484) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 1112497972765573188) (lf 105016045559963) (lf 105016045559963)) (lf 15504023779) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 107212585435160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 135800692301860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559217) (lf 7674485122781442850828) (lf 12953559217) (lf 12953559217)) (lf 140203773452463)) (node (node (lf 114908697043081) (lf 878300894658461736) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154436111) (lf 1071955127001006092) (lf 3154436111) (lf 3154436111)) (node (lf 1679555) (lf 8781496933888400261134) (lf 1679555) (lf 1679555)) (lf 16846250171)) (node (node (lf 31337759285257) (lf 109964249989192) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 846766893926080548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 7305793448880598712356) (lf 5704818709) (lf 5704818709)) (lf 3490073)) (node (node (lf 12819095695) (lf 102264245846074) (lf 12819095695) (lf 12819095695)) (node (lf 68723570860061) (lf 1071971067906097203) (lf 68723570860061) (lf 68723570860061)) (lf 125909316706469) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p34137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124c25c45e7892e179a251c491094512a624884a8894f1244253423386c208ca071c0af01c5037e05780de8ac302bc2b040c5815a0312061c0ad0185168e37085a281c3151407047c389221f0a410c8431041395e0e181131cae02ea77fc3af03260dd40a74efd8fc21d1a77dc5410a2d3be60f880cc9def0c1c1d74845904a2112303c5f70c0e1aca774c1911dd13bd624180709dc3041c2798ee09de701a424787470eba1fb4044808b019a033c258815f089e09b47754ef18e8e1d7404480cd02f607b410d407180de01c2777c473061a0d3a776c6150c6d01c603883ae9dd33ba40a84eeb9d1602246f6c3bf1bd93ba601180a09dcf15dc7734ee5806a3b923a6c7d30e993b967728ee29dcf16540bd85aa9dcb20143a880b49dc7131c2a84ee1833e02ae15580a98152005c0554edf80ce3a2a6f7c3930d3637bc3e0426985460eba130c269003a0982070c0af00ee0c440704edd878a0f340a74edb801e06c2753c52f1d4d3b6627980a29daf0ab41d74ed58e6e1e2a3e3c3930fba1f1a3c2c86d0f093b4e2c3858f0d653b4631e863b0bbe18a2767c04d054a09a252ec3d714b93b363a3875190da1d42765c49100b6129a6e4c35f1b913b261078728902f205c42187e487c70d7c2da83e29d8f01b402580a09d8b1c7418986869d871c0c20843e586be0f92760c19504353afe0d082209073219441c4ebd8ad21aca429c8530d353aee0d8800f05893ae602881dd023e055a75bc02504c50246260863c811f0244000808e9d6b13b42af4eb382861dc642e87709d63044c0d847838f0621ac3ef4eaf84e60c5a756c35f07c53aae03680e71c253aa6743872a9d4f14a429a8db09d4b05ec0a84ea38df20f8a750c4970d651f3643687cc9d3f0dd40aa4e9d8322028a74dc5770b8d1f3e42187ce8eb31f4c3ac4e998e321a1a3d0c7a110d61ec2409c86d10253a5e056806d01ce037a74ac4910a42015430584a69d2702bc03680ef01bd3a4601a80b69d1f18843424deb89fe13f46f54e8d8386396a745c03501151e2642187888e1f0f5c0d747098e121c3c3594e89832a163408f805902a13a1e23b8487075d3a161b1836100613a0e14382409d0339e46e34e7f8c42134425d4deb89b637aa3dbc8250f6d394e0208e52805300a400d8523019139f673d8299075d39ee1568197014d39e60fe81ff075d39de1378db49ceb1484064414786ba051c1e4837e87c30d7c1f04e73832a0872738c2271b9d1d6e3ad886b0e8939be0ca82229003200427d4e6d8fc22012735c0411cd302dc733c54f1ccb1d643e9880c87c311741f04e63816e1d4c045874990ba1d22730c31504fa1a021eec357034e0f7272fc35707b921de43c88769cbb07c40d64e5b822606b272cce51016d1f8643687e09caf06b472acdd70e9d394e05a849d1ca31d643e987e89c9f1fbc42e875e9c9b207443588029c97376c0664e4982720dba3e4c8790f9124a6221844512511b9e36a86e68f73072c689473b8e761ee41b74e478bea1aca688cd1106dd391627685569c87067c051436d86aa1aec36a83b706d9390601480191c7f06540a74e3988c61a126f6c28d072637b43cb47bd88be38e239fc73f0f790dbe1aa836e9c7b0d7421483c50d960dfa71ac3c10daa38d271dce33051d1e76426879c9c7302c41af86fd07d138de3eb886390ca218a1c0c35d070138d614786e51c671e7442688669c5b0d741e2837e86db1b941b68d119c622182428c1cb1a211f6e39f87da830b38b40c2477b90ca1dea41dc84d10751d063a088510d3538c643987b88f7f1d043df83928f3721943cd483590f220d2717c183072637b43bb4e2d8ef621943eb484b909a212a3bfc4f3033e029a30dc4c3157d12b636d866f095a186a39ec73d0efd38ae62984c3189d38a61af86dd0dfa1aca1bec35d06f9389e0cc80a69c4b08ec146431b982e304c2618c1486330c641d2831a84ff08b413f477390861dca1bdc35d06f5388e1af86f907cd38861af83e09c3f111470ec46f072637b43ea4de789f602ec6f387f69c37078c70cc0ad00a2030a23ac48508ea0eba6e2c0ad05da148c02980c48fc721743f147c380aa37123d6c30507261eb443287c28977124c25d4e17815a015429080c485c30b840624e1586c605bc6e54e13815e0382708c03f05b202dc19a875110da1eca707c0af01be038405280a302ea11841e78dca9ba302b46e84e0d90d61e82705c5c51c131d543d4c843102d1cde39b87a89c0f192c28b4e05808e123424f82471c071f9c3cac8250f29380629e853f063d37fe325865e8f4721b43d14dfd85fa033a6fdcdd90f1d37e60678dd39ba61e8a6fbc53f0ab5373e01f8dcf016d37d60238287098a37ce033808a9be3191417d82c09bdf21cc42947eb90d61faa6f6c8790f7d37ae31084ba9bd31e846f3c86b0e9d379603480ce9bc7146c29e855a9bc30b8c32f4ddf819e377627b82c09bb71d3c6ecc86b0eb506360c683ae9baf21ac3c14dd58f0a374e436875c9ba314740624dcf848a37363a9879390ba1e4a2b0c53f01c1157e2af84fd0ac1372e36f8275075d372622f86fd07c9371e2a280e49b8b14842534dc3888e11ba6e0c6dd0cfe36fe13e86289b7b168c0b685b09b7717642f84db985520a5c1d74db787660fb42344db58bb2185a6d9c24b04a600c2371c6d50dc5) (ReplayFast.packedGroup 6 0x1ce46d487e90c9612842f4865e9f6f123403384c50e721fa424e42b39e3a37140748cfd00c204046c781e31a6a00dc0ec8d5d0226148c16481c105f20acc6d28f671b4218147c58fad9bfe36a27c5c5390c8a0ada7b3c6111ecd0ace2478de50eba1e1439782b303613c7665c8f1d19fa3edc7d68f8b009a03bc036829d033e02827dbcf8719713eb665c8fad1f153ed608881b08297070402080b50ea61f8c3a48067098a022c24e8605050215fc1308263029634d27d6cf1d19fa0b2407a8fad1f673c24187820b06993eb66d48f1d19fa03d46328fb31b420b245e98bd70c8a3eb46d280791cf6150c709820b03fe07f418383af05360d427d6c53100ce13147da87ed096618547d64fb5891a1f027d9ccb91f0e0b2402d851f0c2212a45e98bd71f633e0c7c9c64f0c9a3e462c2858b0d653c7665c8f911b423e4c16982c917a62f5c6bd8f1d1f163c3e0268107053a0d2c7778351061206347874f1d83823c743a88c651af62f445ea82cf1b1e3ea46d28faf8c423eb614f8fab8c0a18d27d4c0410a6613147794f9399723e4c7c3418d833a06327d3c7e91f4b1d6405a4fa389623e8624e87eb0fbd3e7e2cf81789f3b01042628edf1f2f08ec24f4f939b5207047c98f969f37130424f4f99809a18141314f979b5214e406582c903820b3c1818d8f1f1a0a74026860506960d441318473045a0c7a7cac6050cbd3e4665c8f911f0e192c28f82c90c22197a7c8ccb91b523e440e08f938a720b3c1818d8f020e3e327c8cda919723e2c65c85390a3e0b240e082d3060635ec02d861109523e3414e8f8f84c6098401286d1028e02827c6cc651cee3c72306c51f0c1a198c36484a89f170b3c6c74f89809e16347af4f8785a635ea7c2c7eb0e893e0e28f86030cbd3e0615280a09eff1ce43f44f7d8e6e0b027bdc1950b613de608981c7035905be0b7817300613dde6ec80cc9eeb1e243b080cc9cb707040ec81e31aba396c69a4f738c4218ca7b8cdd305813dbe36685929edb089c1604f6b8c4212da7b4c76b0fbd0ade01d8061091a07040ec81e31aba34d408987c110021d743c687391d620adc0674ebf81c2037c071807506260ebc7438ebe9ecf13443e14f6580721cb43a2878f0116091426085e9094d3d8e17980ce9ec315dc7afc4e909493d7603980309eb7004c1604f599dfa127a7abc3c906f93d56262849c8cf3173433c4f53844e3d467a582c09e9f20442e14f4d80e202827a5c7ab10013d26290805501853d1e24482209e8b12344004f4380c237f2785c22f1e153d0627985b09e7f01843338bd117aa14242a08da503e2172c6ae84b51e7a09c469a8617022a160440e88369e7b075c78f4e578a82395a79dc10705560d3a79cc3030581395e72b8da49e6f0c2c7564f3585e60392799c22d00613cc60e581ae9e5f074401e80ba9e5b01642544f2b8aee0542309c1d71dc917fe2ff86130d65159e2bf84a0822b15ec2cb81150acd3ca630a86329dff015c77f4f219bae3c840d64f278f821d72792c1cb1e47375c0d88f2180221daa78fc11f03753bd62398ef49e3b319478dc03501693c663b5874e9e2f03d41878e129e2b15047474f1398ca3c4603080cc9e1f3bd40504f0d8312064c1d74f0b8bf218742f34f0981ea0c3c2a280e29e0f018477c4f0580c20c0c0674f0380c2033a775c54300f20392772c11f02a13b8e15280a69d8b1bf422f8eac9d470bf46f24e9983e2397400480cc9d0300ac0a74e7f8c4239f626d84ba854f188425d4295852a0a9c1d74e7b8a8601e406f4e7780c21d3c6ec80ce9caf123c3b54e0f819e002c1604dbd9bb236de17c8de49b6b07b442c48799bb221ce030887185f2033a436c0351dd521ae0258e7c90cb02bc740485d80da383a42dc6e11b79216601e8e5690af149c77248558a4e3b8a429c53d0ab921362a28ec4905f194c74c482d809639ea38bc6d91ced0b8605682e08dcb1b646da46198db2186230bc6d90c2d1276246849c89431234250449f891a127a36ac6d50dc91b5e36b8716896b123c25a44af891e12ba259c48f096512c624784b09053110c6db47f986be3a8a3eec5411cfd1ebe3ee87ae8f031f743c047d390ca1fe23b4c8650ed11ce63e987388f571f4c3d5478d8fa61e323b2c7d30ec91f0643687c08e5f21b4397479190da1e423a1c8290e8501ae414806a904b2134417481d90e6214a399c8730e65203e43988708fff21cc41647cb90e61f2a08dc87902351f4641287d08e63217439847ef90ba1fba3b5c86b0ed51cb6435872c8ffb21ac40e469b90b61a6a3fdc8590d351fe642a869a8fef215c34d4567901e159a27dc7fd09f51f163fd84fa8f831fe427d476d8ffe13ea3b5c7f709f50e4e3e283928ecf1f041c9411b8ece046a3b4c76b02351d0e3b6811a8e671da408d406b8e8601aa00ac73300291cbe39780148e731ce400a47358e6a0052398c73100291cb639680149e0307640618501037537962998de49ceb013c2534dc7815a39d20dcc0b1037106f605881bc837f02c40df44bf892612fa25bc493096d037605780dc9b7f02bc6e340e5815e03921f4c35f07d10f9e1af83e68e3f1b7438f41bb816206ea2bac4950ae9031e05680c6819302b406440c1815a0302252c491094904a61b1812886ff0d741bf48438dbe36fa314c6df0c5112f624984bc8973)) (q (ReplayFast.packedGroup 6 0x34d2787c2e31e1d0ade15981c1008202ec3ab8737029615ec6c7864506060adc1608d7b044a2f56171829d1f3115ee6db875d0ea202e21d8ccb90296041c1d88d7b056e15ec6d445fb80d214cc15f81ab01a515ee15981c11972052c08383b11af600fc05d87550f52192c027851f17a62f5c7b085c70e06196c27485fb09121c9c25287191f210f6e3968fdc856f191418182b68763013c28f82e30c220a747c784a8856f0acc0e0803f1f99052e0a582b701d237146bd8c6503c634d401b81d91aba044c15981c117a62f445ea8bd7044e3d0c6d2854300f239ec78e81ed05e6396c3c587871bae1e5439b8811057e0b041ec83db09f2191432387311b52018c03280e11e2e39e46c783b1050e1d9c1228241101e1b1440e857b1ecf1c142e34f4382960adc0748dc51af6089c63281e31a6a00dc0ec8d5d022639fc6d0857f1f6d39fe30184e70f850ade0a581e31a6a33f473f8da10afe0adc6d28c6500c200dc0ec8d5d02263e2c6d4864b0a823d0c7b2c6210d021a14231831504f639f27a1c64b091a148c08082e91b8a197c6bd85e9044e3dfc2504e7f856e3694632814b03b235740f18d350226148c15980551bce363c7b38d7b050e018417c82271eca13d427c860d9ee2033a15bc53318ca052c0f18d35006e07646ae8113038239fc6d4864b0c1a3684262857f056e3edc24e82bd0fbe375c758460d891e018469a803700aa379c6c78db70eba1cbc11282271af60bb4308826304ce18341e3837e9cff14cc2478c6500c2052c0f18d35006e07646ae81130a463e2c6d080551bce363c7a1875d0e5e08941138d7b05da1844131826709520f1c368837e9bcf0404432c2e91c2d052e0a58c651972379c432854300f23f7c6d08ff31cfe36a27f9c2b3038200d47f8c0bb1fc31d647f04fdf80f23f7c3ee8da89fdf1c0c32d4fdf8a3e32e401a86451fde150c03c8f1d05e60acc0e082e31af63f361138fcc9fbb1d3c05d48659bce052c6328cb9006a0acc0e08cfd1fbe02ec6d487570e9e1cdc6ec8fdd10ca363a7f7c2f11fdb016c3088feb89a2129a7eec64b05c635ec1138fdd1e29379e6328cb9006a0acc0e08da500ce379c6d084c501761d3c3a987eb0e921f8c24f85e91fd33b7c7f3c2810c6a3c4e30a8e578a5e12ca6f3cde71b52369472b8cfd02963c4c6324fe580b618442544f138c96147c65c80350566070405d87550f523c4c178805b0c2212a42bb8f3f9f82196a789c74f0fd6147c2a2864b00ce0c3c78b8685002e1854301852f096613042534e578c96123c6328cb9006a0acc0e0853301761d3c3a987550ea21d646ec87eb0e921f8c3d48de51b6e3c4c7d682f31b42147c301865b0e06395c2998c6500ce2f4c5eb86850d0e185437984b3098218747c884a29caf07b43f581c10b8e395c2e286470c923cfa6f3c1c10566319465c8da50a62191424780351bcd3f8e0898d5c9fbf00d47eb8ddb01753ece39587290de61c7a78ece13041203926f5c45f0dfa1c7a0a5cc6519723c746d08fb31b1e052c6d28fdf19fa02bc2a180791fc637ac325849317a62f5c28b86210d0212fc32f86610de615bc723c6011c8d3f8e65c82b3038200d405d87591b523f86322848d0a6a20027efcc6519723c746d08fb31b1e0acc0e0803501761d3c6ec886585f20a2e29b8f0282970acc0e0803501761d4c3f187490e9e37643ab87370eb212345e98bd117aa2f5c03384c51bea127424f8edf011235ec2f48281050a0a2c1308db719fa3f646d4857f029634d41128025045a075c1ba87311aba21940ad82f303060afc3bb83d90f7d3f66322853110013f2e2f888250fed3ece15981c118ca00d405d8759091a3f2c67e8fb31b5214d432288009f973f2c6d282b30382319401a80bb0e9e37643ab87371fae36a432585411fb235ec11386210d0a3f761798fdb9bba3c0a7eccfcb1b4a319415981c1006a02ec3a78dd91fae3ebc6d44fd78a723c127e5c32105660704632803501761d4c3f187490e9e1fac6ec875117a62f5c262849f0bd23eb467e8fcb1fab13f4285865e9f6703d47d94fad98ca00d4262849f00ce2f445ea85331bca0c047d48edf011212cc789830305fe0a2438b815d072720ec1c94f1d8a3e319465c8035056607047df8d7b044e3eb428f8f1d1a6a3f4e02c8fcf8c063f1278eccb91e3a3efc6bd822718ca00d415981c11f06142c31f864b1b523f3c67e807901ea39ec70981ed03f20bcc6ae82c102261e9c3c481ac9fa307e40f54fcf8c8a0c0c7e6c0bb1bd20b0278ecfbf1af6089c28f8c65006a0acc0e08f1d1f5b363c05d87570e6e180c6f88fac9e3b07041598da51e3a33f45e98bd71f06142c7e5c0f508e60aa414b8fc99cf2037c071807506160eba239c0f506a20d2c239820b09060c1c7e3c0df00ea0eba7e2c58d09513f0e3c9875301753c7628f86031e393f0638185c69f7f016c28f86111f7b139c2534f1d98ca00d405d874f1bb237941818fac85670b2478e85230566012407d80c485670acc6324fb98a723d0a159c2b31af63c740f18d35006e07646ae81130a460b2416582271b1e040470b80c51b42005c246857f1f6e36947dc8cfd0a8639ec78b81ed1b52396c32285351f771e2427d4fb99e3a078c69a82c9056635ec1658d8f0202385c6d0857f091a089c01b81d91aba044c29180611f16) (ReplayFast.packedGroup 6 0x12c053802302a215dc25085e90c791fd6440904b0156363c65c903d1af60b6469a904d0762368402080b70ea61f8c246808103a215fc2b385ed040e132e3aa87a90e9e132c3fa880f0a6e3d9c3b586ed0b8d413665c888120960ec46d08f9d891a3e721d8c51f076140f6026860520460be40538da1004a01cc02082631b4a0b2481e8de48157041c055504b89e622027c0c04d1f01412629b81f101a1411e058811f029e09340185045829e1b440a850439cf2086a820c0ef0a8a038473c8e929e2f151478b503f9ca2127a81ec75d0ea202da81dc64f207319343595037829e0544368837ca06b1b3c1c0501d8226070c72e4fe989660bcc30a86849f9b081c05b4f3f8e06170279cc2d31ceb19141138f38910332e46328fcd1cea22046c78f3f1b4a150c03c84bb0c4236a47f48da1091a14d47fd50058b6a3c7a800c2cf1d213fa625d86211b52147c3019023094e35ec02c82d91a6a07447774f3f9102363c79f8da11fea13147f490051b513cfe5e98bd70a3e180c81184a7094635ec02c857705b234d479781d10eaa1ea47c98f3e9ff70b3c8018e909103052c07a8ffb1b4a39ec80e81f91aba072c4404ffb97ae2f4c8068da9006a123c2988ffb1b4213148004ffb97ae2f4c8068da90a62123c28f860320463fec6bd503180b2129a817c4910a3e145a7c3c6450f8139d67e68c65197233f473a8da51f0e363c80c90309f0f39d46d28c65205e1d743a88e9120423e1a817cfd7205d3eb632585410c421a14179828a9f170a040454e7598ca3e2c6bd8fad1b1e0b6474887530e9237d473a8da09f5b3e2c6bd83211f5a39d6632851f0c0639d425384a305a636a402c85771d22192c69a875503a240ce3d48f3e9f17319411a90231b4213147c550238a3e408a818cfb9205f0a2c6d4902d85e62f52815cfb90eb6021a814c6b30c3e18ca77cc5371df1409e117861f0bcd15d60908574a04b00ac13150238c223b2a7f9c2d9050e3fcc76f4fad9f5a3682810c605053e18f280fcdbd0e89393e2598e4f1bc93f3626d8fcc82b30d940a9c1590036054a80ec0790a862f4c5eb80f51e2e39ec7098da903fe07f417983070a6a19146dc8e7909061db41a8873705920b8c16082271af5406e16c82871d223b347455019806a1d7480bc751202b0b3c05b50138342088a795cf2b093940460fc80e4a01f0b6474850078b661aca7e6c4c11972319401a8bd317ae36947e68cfd09ce36848038fe9201a363c16c8df51d9a02da806c0f51e120c3c07081ff03fa39e46dc8483069d3fa60338d7b0c0a40246c782cf1d221d3c3a987eb0e923fa2805c5d904de185c36188370ffe17c2804c0f5061e0b8c14f834aa00f369424784c1006a36a429890011b1e3fd4802c48f006a3e7469a819502962f4c5eb8d7b0c0a015c802814f02a20de42bb85871ca612740e587e91aba1d343ac81f903763b7c74885b505020b24359822f04c540162478f9d1a6a14c408f8d5d039602d4801cff70e9d40060a58ff70e9e1f7c24f849d0bd215dc2bf8d35032a3ff46bd8ffb0a020b4c05d81cb1aba3ffe0fc8f3c9ffb0b8c14f805704c600ac0a84ffb829603d41698ff70e9e3cbc05d8d35039635740fc811f1e7a06e4284851301c6196c7fcc45b0ff13fde322876a9bc3192c6f04fcd9b4a13046328cb909ce36847c58fcd1b1e3fd616c8df51fe73b347484fdf8ea23a427e6c3211f5b31947cc82d31d221d3c3a987510fd61d243f18fac9f3b07442bf8e529f331d743af87511f1f1f843a48f8d9f3a3a427c5cd7b1f160bcc17c8d8f05c60a7c24483489f1714cc6328067006a3c0c7c6875d0ebe1f843a487ef093e12740448edf096212cc2ec86c302be04dc1df85f103061e044194e7598ca396e1698e910bf71d3c159cdd91fad081e6de874e8297052c103804901f60acc6d2807309be390a159c207029603ec02485fb19fa01b472185fb19fa0acc10381e31a6a052c07d8dc51af6010c2608e75056d0ace103814b01f637146bd85230092031411382e91b1e0acc3f387df0e6e375c6f88e5b1b5207b47bfc5451d2d39d6274814a8bf7123c103814b01f637146bd822703c634d402181d91aba044c0e080690e621e1c72e42b79ee23682103ccb902960acc15b8cfd00da03bc2fd8e7b03da081c0fc8d5d10b234d40258e75014517ee0a582b719fa03bc65c82b303822f4c5eb8da50bf6368402080bb0eb23d846d4854501c23a4c73c81ed040e07e46ae88591a6a0ab47634f61891e3f622fdc14b009e0adc67e84d381de01b42758e42856f32e40a582b303820adc6d280730bf6363c2698da90a8239d41534f438e1a1aca73ac4dd0295134e17c86450a723bbc6bd84d31b42010405d8e0f8eae1d3c39b8dd91c1d134e28f84d30c2239d2777c03f044e02ec747cde91be117ee0a58bd317ae041c2fd82ab1dde2f54184818d09ba02a25eac5410c963a3a2fdc14b056607046d48645060617ec6d0804101761d5c39b82c1044a089c5ea8d7a8bf7147c26983b18c0639d215bccb902960acc0e08bd317ae123c034857b1b1e041c1d88da1008202ec3ab874f0ea61cdc6ec87e3056e36a47878d7b044e1cb41558eef1ec20d3c17983090bf606346ae80a903ae13047a14f718afe12727b0c14b020e2f4c5eb8483042601c405480a10982012c7a1c49d0afe))) (q (q (ReplayFast.packedGroup 6 0x123c3b58f870c8e368c30b900d107e33e43e38301019d42fe26090cc9eef3ddc3a250a1a1b6432c85f90a109ce32d2850c08d0a52130401a84e71b162f1c5e1819521c2356486890a12186438c67c50a19ab2047c01a90d1032a2f245e2854f21c633e486380b705920b4c6bb86050cca197c02b8ffd0dea193482290a0a1c703d40fc821aa1c32f0c5e380350256437c3a883d9100a215286fc1cb016943763028ffc87b300d403387570e9e1d4c39b87eb0e9212c42598edf07b2022281cc6650cbe1bd481c43d982be09bc1df81830eee1df441a87bf0f3a0f6414682d3044e0afc162866f0c8e185a85fd0bf21b7139c63050d9853e0b8c1a843db85a6089c1ed50d78e621d4a86ac6031bfd42fe85f90cb89ce367a85fd0bf011a14a426084e71b1634c465a8bc71786432c86a80f519f2430c2a790c721a543568688d5900ce43543a987510e922014044854f02f6431c10d81f919f1435669890d383a202d2868c1c1016a1d44867c805219b175c2a750cb97862f1c033848f0386044c05a874f0ea6375c3f5872d0e9212c411382290112057c43683d90361432617980e2a18f019c3a78dd90fd60334862c5cb0961430e03388051006201c3a88dd90fd61d2405b8f03019a12c416982ff0602059443650c18912088a85fc035006e322285ec48906a142ee7bb8802a1731d9440650b78ed6200a85ac1011c3542ce3a6880ca1631cbc399c7330ecd42be1698e7082b307040ac50ad8ff206fa855c227048942a602f80691e2e308a853c7ef100d429673280b6a14737643d850a18b0e1aca84fc64b0d0d036628480d91e3d13ae36784eaa0eb376483a4e198a46386284ec11d075d1f9e24f87e70fd21e543a682450016022a7ddcfbb0361426e297876a9db3066476c46638e06198a1f2c6f907c942662f487c29c07380c122509785020d2a84ac5e91bfd3e1e2988f86a1271d340454fcf80a214847e7509180d214cc066508f8b3e12e2752c03b093a02242bb8ea4a11b13cc05444eb84ba0df21d8c4eb0761422e2c69062a1133a5c2308eaaa10f0bf4068508585f20afa67ec1bd19fa06ea841c2a504c9217626e854300e612ec42e84b8a0c301cc8304dfd8a7237f2840c3b70da941fe1818de4a0fb089c3975079a0f204fa83dc4db054d41e60048088a0ef15dc24e507583da3c42839cefd1ee141c622e81bca0df0c0c836cdf91ce941ae3ae87851cb93dc60228f70a0d3203c382506781fa419617480c4a0c7133c252427984f2178c119506189be0a9a82dc06d01e23bdc14a905aa0bf0a04120505d875e416e0cb8ec69daf0a6476b4f4f9bae3d3a82cc5350ed53bde06f8ef71c25415e1e4837ea0ab40fc05d496d893625b2829c31106260eba77bc4611ded1bfe28b81bd0dfe3ab2828c7470ea23c6a827c759016d41361b282469d3f0a0431e419b83363a7a80fc64505813f8e2a280de9f9b01d403b83ae98cb147c6324f898a3e3e2277dc0591dcb147c2c684a49c4f009413247978f7e1e5c1474da99ba603426d2c4931df536860cc8ee49b1f012c7134d5d80fa0eba69ac0cd1bb602d267ec45d0ff131963088de089970184044414ba07e02d2046c14b0996220404684c11aba36946328cfd01d21cd62a180790e6931960468d5d1b4a13040a584cb0a46412c63288811b1e3f8c6d0848d1a6a005c29b82a71b523ee46bdcf870eb90a9e2a082a69a6b13047f18da1091a052c26588811b1e148c8258c6500c240f46bd82871f9a032416482f9044e407c3ae875f0f221cbc3a482410222021c1b2817b2086053c69a501f8296132c291904b051631927f1c14b099640f46bd88811b1e148c8258c65050e3f3402a87c31b8e17a41648227048a1e3c6ec8e0d1fc53576260814b0996148c8258c65098a368415bc6030f8502360a584cb0a46412c6328fcd011a369415b8cfd01d239ec70d8f4903da07e469a8da11aba15fc7bc878309390ade0a584cb207a35ec4408d8f0a46412c63282871f9a018404587470e8a1e8c3f08dd91fc603240288055056e34d27f1c14b099622046c7852320963194030903d1af60b246efc2f9044e377a046c14b0996148c8258c651f9a40f46bd848f00ce407c67e80e9011a386c0618f491a6a006c00b8da10afe037c11385091f6e06ec7f1501f8296132c291904b18ca019c81e8d7b1102363c1438fcd203e022a825c04901f6030a39ace7b1c2612ec0ff86210c4a0c5a046c14b099640f46bd852301d2031c1138e1b1a6a0b244408d8f050e3f340f681f91aba044c39a872f0e621e543a387870482023409a81aca087089c1658241025e1cc281ec52305da014c0644fcd8996148c0a58033007203241768d7a9df7192c77d48818a46040417480c6899722040cf84ca997339442b34bd78ee61d525e9c7710f0d1fd616c80b689972204825814b17a62f5c2658cfd01de02a415682992085132e65c888120960ec46d080ab1b1e01043fa82a51af60b6405b874f1bae0ab40a584cb009640dc088811f1aba072c72e44cb9972220482583b11b4202ac6c780410fea0a946bd82d9016e1d4c3f1848d010234d48268fcd03a215fc2b385ed09953f36440904b0156363c65c87f5054a35ec16c83b11b423d9e0208fcc8feb220482580ab1b1e32e41d88da10082052c81e8d7b05b202dc3a987e30fea) (ReplayFast.packedGroup 6 0x1e4153443f83ca120421f51a98ea220148d151a78c1e17f435951a590da434a8d1c5d70a52154a8d0c5290aa115962808564a33f015c1bb826500560d841168efea33b15141878684a337146c2ad4ecb8a323b2a8ccc52b0aa1465e3218fcaa32b181429182ed1bfd3fa60348dd90fd63fa406751938a460bbc0634f5f809214847af50c99bae38340d782bf03da43228c8c03b099212728c7c04109394636030837304763a2a8c5ce790441462603384b2a30b46142978d40a30f127440b85c0a30b14dc66b85291a86135407b855ea307181432e518183f239ea8bfc519099a12927d2c5c51f4a206a8bec10d0abd4426388865c9ffb442405c438789a2408a0c3c3b51ff906060c38387030145ee01a916a9abb01ec6ae51798a4212928bbce990e9d45d62ca817b0b5945ce1df8e2ea2e3072474c516f80aa12a28b6c19502a545ae030852d217f42fc044485b90b616a28b4c067098a0222032c0650f7d459e29884b0a2cb0a3471986d4a2c720242a74e679cce02d28b0c0790a8612e27b5c5411ed5457e11d823d0829457602480c2a2b713242a74e27802e389a8acc52b0d1615428abc02b04c927be1f789eea2ab14cc87d51538a5a153a8a4c2dd0175298635c86d493bb27742a589da8813101c20483fb14c128968a48a53144a0fb45144a53a2920fc41fb8a52a2a301847bb808a90a704344295135822600f489a81b0a29f18843428315229b01e473e514b95ee3d645678529019945265138a510806296a8a3cb3906d22dea7accad303e22b3a0b5c03b1eb245120b3c16b02ce00c28a2c4c9007602228a1c041016d450629680cea27f00ec01c8b88a27b200c2a84e999bae376429b8e98a2771e4c3c3513980c201a460a414b8082052a89bc171006144d63c48755017544ce193826d1c3d44c629680d081a701a429980d2a25f154402290f0a25b144c280865aa1031aec840486f8f9221ba895c4f30b5d44a60208e590939449e2938550a24b1b7c36e8680a24700e4890c0610115447e03d84baa23b015c0a74efd9dfa37d288dc113038a445a88ccdd91bc9445e8359048a13b015c0a9815106ba427288ac071014d444e3a780b6a22314f42ab4e4b80c2392a887c1cb0359443602480fb0145442e0e890d3221338242e151078a521f02882c0690965440e1b98e90a203118418b50ff82e605a40514e35809238d287ec47d069943ee03484b0a1f33ac40a183f90b8d43de2a28e92a0b7205c2e34e658902088a101c49d102e170a100c2030402416a436ce650aa50dce01a80611e0603347458089089e0574191826d10d9065e0cb8373029d43d620e8152a1a700f486950f380ce12c2878ce6d093943be0e590ed808202d2833c2811d153aae2a28e129c6b148c83346658a8a3aaa32ec65d0a061992042c0851c6909de0188e8504ee0eba37ac6f50dee145a875c059099e3b92228c4510dad43a618981ff01c50b0e17d82c2a1cb130c2a750e38de2397a102c2050412433e03c85431c25431e37586d69c931afc1dd84051c9142a6223846a828f10cc0a350a18d96051a7fec1390305393672685d09e4f14b42a890b9019d37863258660956b146c2ab4ab383e23c9c066483b8202031a3fbc5d70ba10f6685388548723130404690a10722318c62b83d918ae1fdc3f188070a4e43323fbcf71216a30ca1eccc6309823044020808d0a4e12341ec87e90eb21f7c05b82c905a631343b5863f1f290f660468f71186606541ec447388ca1c7a1eccf711866010424e8577093e17a42938ab1156a12343fb864507b20b24169865f189a142c14f8ffd08e6070461180b51bb641fa3fbc041093a15e42be849f0bd2149c5588ab3155e2ad42468c67215240346f08dff1846313416485eb016e0f643a786491bb21fac3fb8de5096620ec17f86169ed3017c06f4f1980d203321eccf19016d0e461ec852909820e446c6848d218e34cc7b8857f0fbe1f943d482e9110207043b585c70f3b18fc38186608ef7175c2e143918982438401d848d093e12747b88579219e1dec36180670112022c1df879d0fd60e423cec3bf096612c40af90e28ef71d243ce4391900621543e08f870c8e1924347884910961dec0c18391071a1fda170cf691ee108ae02982e08453089c115822921c943463a387ed0116434425950e78b2a16b2838d0711e3d439614687998f3217c21ecc03b091a130429483d91b1a32ac86787510fc202dc24f82c90bd237fc7c38d9087b314a401d84c107b232dc7ce8d33032a433440287510fc202d405b849f093a070416985e90aee3ff46bc43d98982019c01d848d07b204ac86787e1093e433440188070fd61d2425984b10112022c0af83bf21c7060c3bb88351f0e1c5a1ecc3d919123dc4870c7e30f3b201c86643d9807612347ce8b41167a0f643a887e1016e127c16485e90cbe18fc3e045658a26197a1ecc0670e8e1fb44028089011612cc258885502be0efc0c1826f0eee1df43ce828d05a6089c05b874f07b21cb42b2811aa1b717a4868c615050218d23ffc2f31bc91e663ff8798a19707042e250bfa166153a850d0db214242fc27390b51b15431e85a8d8ca17f432c046852909ce362c85f8d30a18706840c783aea17f00dc03384c1217e201440188070fd61d24259808901160efc0be826f1bb22f0c5e48bc7178a)) (q (ReplayFast.packedGroup 6 0x46fc564803700c20a542468be90206385a060c0a501822ffc8df81050a3a2b246e88e17018e0184019805117d22d5c2468294818302947a68033246e2d5c0f18dc701822fa407e803b159148de01b8043008a2b245ce8be901fa14841154f4d9e9a018471a8ac89e9b02941ad83591e9a2b2407e80491c2e03045f481c1091a1cb43b79229246b078c5ab522986b60d542bf81429e9b02947a68b5724520a542468be90202385a14ac35b06b21cc43c38294a45314b4052835b06b2371c5f4848d09921cbc0808ef09b8f01546e34f4d814a01440f1810101810a561ab81c103b248d2052c0a5177a0a5456480611e9a0ba457e4f4d85920d6c1ab8359006a02dc3ab874f0e6e1cb427c82c4869f1cdc9144295814a2ef471a8afd151a0d4c1718b9d069e07040ea81d103962f645ab8b73020e11f40c8804b023e08640cb922d03ee0a547a6434f814a2ef471a8afd05920d5c1ac8355007e02ec3ab87950e6e1f44120828105ce2f6420782bf08ce0bcc083834e9d070d641aa8e82a4670d641aa803f0481029616490850e6e1d5c9198001014a405457e40a5814a0bb45ce40a586aa0be416490850e6e1d8c6f28bf72466017c0308ac9009200043d2879306b2090414084df01f6029291aceb116e548ce16490850e6e1d8c29b8870a10b0d5c1ac908489eb0d6c1ac8dd90e5a13d4066523180ce4512917c527098e4622916c1db07be07ec0dc522b85de031290fc64b0d093a760258e9c9ca33944797520f80da03bc721516383fe3b5a87dcdfd001637c2871c1bb0a12037a866c7930f4942a61798f02a143146c2ae509b9d9a023a84bcdb906a1424e29490cc9ff301e483d4ea1892a3a827f2c1dd023e3a92331c5c50c7e198a7e2c0eb1d553eee2738e949e6f0a1c8594f338a7613342ad4ecb89c63b2a772c2f3212d3b2e3058eca9cc3123c84d4e038b6a038c79b86d69bbf17a42514a6189a20e424d2c0591f89267602a899c9347138c55a49a180b21384772499d8a3e138c30184a6930f170c29487a922c525ae2bb89578a3e133c4a1c603094524ce28f8fe492431f7c3f487e31bb21d3440380cf01160ca42a849099c06127a47bc0731c8521f614382cb00c200e443e48e99ee2060a46ac4c521f522ce29b80cc90fb022c43dc7451bb21d1c3d18dde90c7424c3f447d580da03c475547cb8bee1aca344c4211ff11a0e344850b0d05032629180c88de30f5c3228fba8daf047c0dc4671892601f4799451582023712286c6c506dd0eee35e83ba82931b440a4905688d709c433786e487771bbc1fe8704867b02c491589a308d60fac7118957067a24841f783f507f625ac4a188e90776482c85089a110fa261c46a88630786298219ec46b07d60cf44b589a1077621f4431844d1212483c854444d87821b9a1ddc0b12456268c23583eb1c46255c244850c867b48ac4d1846b07d602c4711895707da250c1f888e9214223541dd920f121214544d2844d133a0cc423787d510ee0cf44594515816248ac4d1846b07d6388c4ab872112d626844ce83ef08860fb436b83bd1242250c434920f0fb62424198846e88d719c44b5851512ae110c36b89a110d20ef423546d793420ef43734671891248ac4d18721134a19c44ab844d0a1a22cc43d87cb21c6083c10a921f11ed19c605884191c45143691589a30e4226944ce844d0de211dc36b850d0ce224ca28ad22b134602c43888e228a1b145428680af1cc20c62915c7030a2a141432d50a9a102250a0c2c15d0776061485452298eae02da913c6b50da91146360836e867b1bc422180af08a21b5c4998667067a0c62235c7db08d548961e292238d960df2910c7db109d487e0d388e888a319c43788450a43b116c3434e4b9c963c6a90dce0d1bae3b6c15f4da98a7236a473a5219a172412290bc0b71b9b37341235215a21e395405c5051806a0184828808a9fb71d3c6ec87570e6e3f6a7f4c5331fd1484e05d84130f9e1d52908c2270481483e28a8505078e09441be86cf0d96196a906c5fb1e35482e368814d1c5948263888660a40f00fc902c2d31cd1480e23a8724a4031d2404348b1801a033a2bdc2cf0af522b645888ad00613c060fc81d91e02030c01184fd01bd46fe07f91bea3ff1d9441351fd87ae46cc76a82c2a3f7191488351f9859239d28fbc5690b4547d616d81d5017147ce1138df0a3e300fc3fa5017a02e201219bc28705b20cda8f7c1f903b606e407183df062d47b608b815d035901960318064a3d701e40184df781ee37da8f4cdd910e1479e6ec8803234544f64388dd922794796089906a9e0f14dc78351e38a3a040c70d51e187ae46cc00790c88587191416150b380ce131c85951df8a8601e473d84b923bb07b42ca85d2a3b70eac15750b3a16621528ecc751100a46823b3c3c906f51cee3b386c50e75475e1198030a3ab0f5c16251d387ae191479151739e0609b403080cd006a02240ae844f22e5474618790ce9eef3ddc0444eab861e3aaa75bc0171d6d473e2989188a39b0b4c79c8de91e5d472e0ff8db8a39305ec11051c78a5a01842a890b3a166022a8e2c4c710aa42cc76f51c3807e470616980b6a37f01246e851bd8eba46ee3a890d2a373004427c91b307ae46de3c591b58e6e0b128d9c3d7039a06c28d8c12303ee06ea8d7c3c706f546b61bb825ea357) (q (ReplayFast.packedGroup 6 0xd4c083858916c20a9417e868b1c222d722c4c07309ba363c24981990096047c0eb9045208e053c416837d245a16242cf81f702f11626039882d10d6372c37084bc8437086c53b84e9169e162454d4a7794ee01c40038041091a0d6c1ac8bf694ef136403880070a722b0454f84f9032a2af42eb8a77155e075487687550ea21ea440285c30a9e15dc551c4c10b6129de0eb811f016229dc29c848d06a60d649168b471546191418182d31ea1086e0388007008212341ad835904362fde03087310ebe3f5a10dcbe9157a01a4020848d06b60d64398875f00e2001c29c84e9021637f40668a9b03822aa40f68195021a086a5f4c4d5177b14ec55a4b9d86063d425a3c05724691f2e0258ed880e301c43e2c53d09cb13b455a44cd83ae07ec36b8453043901c603884f909ca13a42669061168d13e62968041091a0d6c1ac806909861cb408587df100612742dd854e899b139403884cd032213e402f80691d3a041c3e58e0d1e461f123e5c04b014e01043a787c50fea0a9c1528b8e8f8b0a9c5d644f98a5a0104246835b06b213e22c4c52d008212341ad835900c21cb408587df100646442dd915a89cb01c42668041091a0d6c1ac85890e5a1394889476f8992424a2c4c05f00d201841538abc89cb14b4246835b06b21cc43af80cf05621f12038c4d909d21334020848d06b60d645a78b6f023e13940e081d517a248b429b80711582018427cc72d0e621d3c3af87c509f202da038ca8900820d4c0258191032e053c038911506ee3a741408b95020e2ed43fa82d90eae1e5491944e5899a1234085805f00d20a9c5f744d9839643bc72a84d8899b13343b781cb03a207042608041091a0d6c1ac87cb173a463c2bb85bb22a6201439780690b1213940258da0973b13045b5c7e311b7201c84947cb899a1dbc0ea81cb03a207042608b4f16de2f440c8804b023e13d40a7857706ee44a41698b948edf072c0e881c109820104246835b06b21dbc396874f0e8a1f7c40180b7231e127c2dd9153169e2dbc560811f1d4a022c02b823b17291dbe034806109b62af2266c4c1091a133408590ed00c21d445608591900a424a266c4cd0982123472990ed09d215dc3a78dd709b2139427a858989ba2d1a27ac04b0322184a272c4dd16d513661ad835703611336246806902170d6c1ac804121ae43b200ace390d01001e0038bff099a2fa4246801515fa01041ad835909ca43b43a7872d00d22fdc29d8061159213643ab87372336042c7918bbc89cb13d45ab801515fa13345f48041091a0d6c1ac800717fe1394396874f016e1cc43af87390a6e200427cc2b1019d139600a8afd00d201845fb8ac909b2012c27244f5802a074457e44e5951a0d4c0e081cb03aa2dcc5ec811f245a04240c8819700e2028a266c4cd1592001c5ff84e50a3200543b78afc899b001c5ff801515fa0d6c1ac835500c200d427a8b5721a607443a787530e5a1dc4247813d02862fdc0bd8577099a16c227ac53700b2005457e803500c2001c5ff851906b60d5c1ac88db0e9e1cb427a84f9091e07b45fb917f099a16242c884a70f963c945b981d720091f2e54683530f95236e02c801515fa001c5ff85191d22236c247908b17ed236e00a8afd006a01841ad83590e5e1ce4400875d05623c0a052c2dd1f863d32003c007002a2bf4842801515fa02945f484e916ae01042468eb3177a0d6c1ac805711b61cbc39687470e9e1f7c87690ef03822dcc7c4811f1592132475248db80be01a40308bf715920a7426e8d8e89d301041ad835521a615fc27445ff80ae46b20c4c0411972434a052c01515fa0d6c1aa8189173a02945ab803d21a607443a98771028615dc4994189800e00541698afc814b001c00a8afd014a0b545ec40a58a5a48a43ae80a5002a2bf47598bbd000e418c5648061019a07b401a81e506ee0d6c1ac8355031202d446d90d683130ddc546835303962dcc08f8f1f0dae48b488e87010b66062478685ff0522467a914c0071d662ef400a8afd014a2a341ad835306b21d448698b5700b248a45648061006a3c6c39781c1039607542478b7317b22fdc058811f245a0b4c5ce923586ee19c4786911ca453434c5ab9063210b0b4c5ce5063853a0b545ec83770c2209827c4c1cb03aa2dcc5ec811f06ee064488e4e178bae154a003c01515fa14b41ab83591c2e18fc16287370eae02dc003876c9c2f005457e80a51c2e1d3c8318f889c2f005470b8afca0c73acc5de801515fa0d6c1ac851f17d21234020872d00c23b845644f898eae1e5432f85e91e9a3e545ce4f4d86b20d5401f82468edf013c3b784a49d67005457e8eb30eae1cdc791c2cf21093ace00a8afd059e385e7978b57002a2bf405b8e9100822b247c48be88edf0d6c1aa85770b1a2d5c869803d09d307447598752852b123472940c183622dca00ac0a5002a2d5c02880c9246a005600a8037008601145648b9d17d213a481140159e9a03040e08e1717fe14b41ad835706aa00545f4852100aa0a540ec84f9091e2dcc5fb8f230ede050c2bb9062802b0d6c1ac848d24521dcc00a4f4d80c22b247a683b117d13d3606081c11c2e2ffc2bf92290ee220543bd40c1814a03040308ac900920322060ce1717fe02946e38be9091a14b40608bbd06b60d64398875f10e1385e052851d1c2e040c0634e17814a) (ReplayFast.packedGroup 6 0x1d3c396805f1bae1d5c39b835705c603d478b8bd908f62a146d080c088f70104246835906b602dc3a7872d00be1d5c39b835703f21e6406e410b808212341ac835b01e20b2405b874f0e5a017c3ab873706ae0b9c59e8e2503f23ffc15f85091e6903c6274851b01e201c40858b1108f62c5416d835706aa01040ea80bb0eae1f442098703069e1982274c0f100e2042c23d8b1516222c9416d80b303aa13642748b09160a075c4dc810f0bae13d42bb8ffc88f701c40858cb8854317a432e417385420282085c47b0c1e03dc28d853f01e22cc40b985e902162aa4542c4d903aa2d92085c5e90fea0d6c1a98359008212340fc80df0046017c398810b0ea6070405b81bb03720b6c2d98701150a469c5bf4b31891a2e8c59e81d503f23da40854aa9829613046fb447ba21203c4307853f01ee11ec2f487f515522a0c1aa8b3106ee0b3c4ea4aa9a21217a430780f70a7e03c41ad8359008212340fc8dbf01be047c02f80770e5a47bc3ef8f9b1bc52a0e26c8b5c88f70d4c5418b3d1c4a076c0fc811f01be48b400b802500ee2d5c786847b04312a2631f8aae93ef03cc4fb460f82e617a40788aa9176a1fd45ca860f0bfa2a241a984d909d22dbc5a78fff159316d48034abd80da03bc74e4aa982e617a455487f51f8e132426190cd03f236fc7ff8509155e3a4c3228ac91ff22af27e3c1730bd22aa40208fc7093d433626c90cc955303c454181730bd20d4c1ac8355167a38940fc8fff0a1216d42d98e93234e2aa45bc84c922f143363028b5c9f8f1fa43ac90149d6717a45d184f90c0a2de2598c4d909d22cc26dfc0f11c4a07e4214c35b06ae0d64020848d059e405455787570e9e191439b872d08520afc02f82f31b7d38962748b3697ff13645ae8b61a35247c259ec4d916c12abe1ab835900820b3c5ff901482e703c42b2865d0e06442426c84e9155e05cc59e8fff16c905ce1ab8355008205ca557cb611ffe2cda0b9c2db03aa484a052c041014903c60b980711c4a2c541a780f1164a146c32f85e909f21814586434f808218fc16a834f155d03c603881731c4a2c540788a9709923acc2f481d502953ace32e870300e205cc7128b1506ae0d5402081d5016a1d5c3e891349c4b05cc0388cb9808244242f486051d662c321b8c37104c12d5e05783af14fa01d408e850700612a36367837c94fb39e47e3442989d22d5a163c6df0c6905ce16380f506420e0c1c586930d320d5c21482c706a603d40b98bd914fa29fe244834c94fb010416a80b70eae1cdc1ab83590f330bcc15f4429846a181414f865d06960c2c3fc89d7139e28043cc8e24858f03d453e80f521fa03d4214835302e603c41ab835906aa010424c80b305e60c1c185847d06a20a0465c8a8d14fe191416382d3219a090265cc47d06a210a40578db900ea037c27e85070a16198432f87130e1617d43598233024a00c402e81e51e1a086253ed0fd06a60c2c23e81fd03f20d446dc84d914f910a630290d9053e1974214826082e70c3c2a2864b224a3aac343834b01c605cc2328db897b30d5c1ac804117b22dfc32282d319713e56310919c9e9b1814884447988f20d424fbc53f040313c48cd418b83163b1a078c7d500e244cc3ea916f0402142c33080f106ae0d541558f9506960d441858f4d0ff227b233ac9e50cea27da8bfcb6b093d45e61698e04a2df01c427e87d5040244ce58a804103aa02d43ab87d100e244cc586835706aa181432e8703226b0b542095133808202d43ab87d106ae0d5416e84f90826444e2f491058e061972100c4e909b20d5c1ac804100da03c410080df1c26191417982c70e6e1d5c05b82d503f22d923eac2ab1c710806078806d01be1f541a98a8d16ae08045b94909808e2422874c1cd23a5435e1dc913287b700fc1ed4ab38a6e2aca7dbc03b1f6d21ee165887a9b530c0c6d450c5859a47f2529c1cb242910262048a5282d713240b5508b838644d2842c5290ed93bbe1678eee822b123c08a4e8380723a0a46ac53311a9418e00991b88d6f1adc36a41978096065a7cac2e31f291da61ad876882370d6c08d474386b61d0a2b3c0450acd12b613884aca08f148c9154f338a323cca780c0e91e0141162999104a00b15148744fc380b2422a7c4c1c71d61109e213920a9e9b10a49124f2580aa45e2785c52122dd051e36581468ca319447854b2d800e2cb2791c50b0cc13c661ab83591db319141624eb386b20d5416992169cdb0b9c88447f580821fd272acbf70aa138e6083847d06a137a63968745011536863228aae997302dc5ffcde905892fde736849e97a31d5c32291b49537135c54d4b8f8c0a2d1e279863c89f3010416e84f9016d2b0631f8aaf86ae0d6416a82c4953f04348504a9b8a76466a53bcf19218a454a3fac7f505b213e63ab87951e99086e15280a880e301c410d84ef89de04242af4071843613e403884e9169d01c603880070a7219142eb84e9091a441c40285530d163b8459b486b8cd6033a27cc4f9043601c40038539008212341ad8359033221ac5f780690e62042c3af81c103aa37f40668bd1176a07b423e8107043121ae26c8b6f06a6162227cc21b033213e426c8071000e14e4020848d06b60d6443584f301562eb42eb868b0aa620143a8872f0fea017c5c782a51b1d21ae03984dd1b1e0a040cc804b0146))))) (q (q (q (ReplayFast.packedGroup 6 0x14b41c44f219e421d3a920c541242f1884912911f242e36e291fc5950ba148f629c83031c1f383c05b523b8e521cac91cc6f308c61c7a91bcac9037d48d629b876aa1e343c42a852339dc230a286bd0d7081d48ae0f283771b4148a630486cb04c14896310863aa42f0c3438e8682a42b07b410e52138c4218d2905c7290e5608843798472a3fb0f5c0e4921b1fb947ee0868eb48abb141c27f855ca3df15fc61d4aaf86ee2aba1bcc3790b1e1b4a0e1c1c320b23f7284dc287213647c28f0c3d7243505ce03680ef02e641028e9c1d50119472e0cc8b148833114c20c87f89ddb3bb419a47438e861fea8dcc4c51dbd04c609880888337015c0cd51b58a5e46228d6c35d02a9449e5cb8b9b1dad190e321876a961340545848756853716c414d863ca14b42948934b73808202dc894874f0ea615dc5b94f8f8c2a48ba5e8c805100e3e3c5e851a1a2de40528cfc5d71cd546761679197808245e605b916f8ea216428a6c3c5075d44d68ec80b6a02f405c2a8438b8a520e2a899c2a50c79440603c854309763f1e867827d15513c067e38f009d7f151475f50e387ae0b0a866c195204b078c0a74ec79d8e43ca80fc58f06f20552805c67f0c693bb61408eec9fef175c7cacf71102e3e527f7c1ed1cf53f263ef8f709f8f005c00d80e903f207648714f9b81be008c0a783c504313e562bf81c70b853e062d185ac86eb0dd40a94b3180f22cc48674f6997b246827a9c2fb1e6b19147a94f239ee23c667fb87de9def0124771c4f3241d3b1e2bb91749d6706540f2837702a52dce3a487eb16e53a0e6fa8e7d8e8e1d143f087eb232243cc728c57721cd38963209196833b2dac7b84173809a06740b94df781de01b40cf8f809b7f3fe46c24dbb891a1daa6d0c02b2239363e26d91de9abf201c8ad4cb985e61a0a5ffc1cd23c12f66085880297a3019c293803b100a200c40387e10fd61d248c8849f2312402c0454bb586d209025bfc28121652dce879917524612dbe246810a96cf0a1458e4b65a2b247ec4024b5d82ae00ac133413182621cb25abc48d216d2d3e7fc8ca4967b150c8a64b318a862aa413e8e7c963b36ec3728835105518e62798638962b01342798ee29623185433b4b0d89e6363a0efc1df037905a60b483ae9613211433bc6450ced1e7e2a1879e84d30a4c1344b05824606fa13fc62304fd2b0608f81dd02a12abe08f81df22392aa673d9101219d2a5e88388048cef0bec33b4a8983ba1b5a542c64b1f29115e18580e308ae0d32541c2611c7a0d4253fc01b204928de02081cb109e382405d484f83961712418c1c108122cfc0e18b668feb1fd41d580771ded1fd607a8fc88f5f03d403c8e7b03fa3bda3cfc6df0dc201e425f479983aa072c6af447b85c6181414f82c704c20d7423d4783808207241eb8bd101751a6616982d51af91a4e07a830b03fe0372307cf710f063de227cc52b0a4e31c2274c2d3173d11ee07a8fd508f60c1c1858a7d09b3120c154835088f703d470980e3069601d48e5442d83223b1a214c0f5061e29fa1c6ce511ee10e2e0208389a14a15421c1c6df097d0dc6113901e86ab13f4791434f85a6348a182c5290ed50a6e0bd8281011d042e322905881830a6c1b8407186c60d7c0de406b80e203041828b1502162c9428d806b01e20b241ab835906aa010405b834f0eae1cdc3e88383161a0afc0ea8413081e1c0c193832b0cb6097412a8a46870703c41648041016e1d5c3ca80c100e2042c592806b0fea3a0c91985e9152e0a04278863c860b01c406080f105d62c340858b250a3601ac164835706b2010405b8aaf0fea1d5c31f85e90f2a1cdc7419233057e196c54b8327085a108408489f8821701ac06080f1059201c41ad835706b20d54020848d016e1d5c3a787510e6e1f44396880500be2abc15f8f1909ee2cb40858b0d05d62c54182840f0656154405284c1054e2c72182c071018203c4164806b06ae010405b87570e6e0d6415f8aaf09ee3c64596810b161a0bac0ea8b148217010405b8751100a1d5c3ca8e8324662a5c1949061163a0296261855080d70304078807116220b9c58a81d5018201c4588806b164a146c07882e3161a0b9c58a82c906ae0d641aa8041017602943ab85e90e6e1f4416284130c7e3fba035c071018203c458882e3161a0b9c58a82c9071a0e0c1ad838b07121a4c34c835706b20d54020848d016e13e43ab874f0ea21cdc3968805058a0afc78c806b09ee0c1424d85510f5e213c34740d98986449a035c041016e1d4c3f187570f2a44a48c884a1098601ac3cf8831051e09042f840c1818203c4164835b06ae0d64020848d016e1d5c3a787370e5a017c07b87990ac10306060810b008212341ac835b01e20b2405b874f0e5a017c3ab87d10e6e0d5c1aa84d901b22a245428b65081e37c415f8b7305e60cac2a2884d1e3a388451b40d9808212341ac835b016e1d3c396805f0eae1cdc1ab81f908f60afc21482f303ae0362085c0f10592010405b87570e6e1e54060835706b20bac26c810b15060afc919832917fe2dba085c041091a0d641ad80b70e9e1cb402f87570e6e0d5c0fc81db08f60afc21482f301b3036407240c181e20b241ab8355008202dc3ab87370fa2042c0608b3d1c4a2e8c0ea8eb31ffe2b0420985011fdd0306020848d06b20d6c07882c9016e) (ReplayFast.packedGroup 6 0xf6a95dc6031cd94ae628f86031286161438949438a3e139c4a152b7a2de434a832c52320c94ad608983d70e621e9492752b38e6e4ab616892ac8e670f5c40087ab249d058e0b18732a52b4a540a552b1891e042a957c3d71ac5077e08f81dea55b0f5c92752ab8c2a0a0431d52a985e63d42146c3c10519134e02784d2a533130431d529183f2037c941c509037d49de085874ea29300fc8a450b78c8a42da413c78d104d248e48b823d124549861798370a49f089c76c51b7838a0f5c113864505a246dc758524d85aa0b4c6bb424786d2091a23cc2e708f137360e783691b9a02ea924c57f04052b5656a8ad3075d474e0269276a3930b4457150e58c8a3d4282ec1f924c121460ea88508317062c82e4a8d951a488c32e50a98c8a070a4eec9dd13c121b643680b69cdf49cc7684b5d837e07aa541c37700ae2a0a307c10d0c1d2d4e1308a7f249d2a0e24f849d0bd215dc5ae460f83ca11f4737413f9ee21f943b9857f0c1e044c0f691c9027d0d3e1718a8284ef08f44ea42298a4e4392050cee1014104f613b827b075d02868fd834f014204f492490a9027a01041a780b70ea61f8c24f87490e9e3764894806b014212341909247224208a45a992a2a15304f41a780a1250504f61a79196810709040048083027908a636180b70ea61d24114874e8f7f0b543df434f9f3a0d3a541c29f0c0a2a0c8c14b4187324a421a7d2a9014201ac5a08c3916a614dc85491d316a60b2403590a90382072c68b834f231b0a7c95750a9808249325a0d299255614b4164806b00822d048a9918d091242a28c6c1c10b7612249564b41808220148c687511682075405a50a98a5a414478d82810e9e0d246ec90a8a55f18148c1826114fe159492752ada33e12728c6c041231a2012955c2d518654aa605082d5199e4a6623e928a9b77149c8ad8bd18a4e01044028803100e1d443f087491f1a2f4424f849d1b76389636185791c49485616a808c8453491c0309121077e08a4098519f80c21f7c3f48dd90e9a48527abc1571eae0542050d19f01424a628cfd1fb233d4a9e29d8e44a53f13b42d85291872e0c7a8cfd2910142467c894929f032a15dc02080b70e9e1fac9528c6f21ce4552952c1952543136c2d8529f80d604ac02092471d221d3c3a98dd90fd61d243f19121093e17a4950929f25454a86140921325424a8e29b8e6b877e018478180cd04da39aa950cfd718054a7e36c904517e5467e94880a1233d4a7608f81d70379467e296919ea523028494c9290a53713dc75d4e3985560b9c71c5299808202dc3a987e3093e17a41558b468f07089c3c1471385ce19743899038909321243475291a3f64a4294bc1e508fa088a948c0a12252010405b87530fc6127c36187490e9e1fac035812b091a4a448cb8c291652341c0338edf0af202241df852f1cc243cc8c485db02be09bc0c18777106a1d0432186e496e7149c5b952958bd239b2949c78103054a4602080b70ea61f8c24f85e90e9244a42bb84db232e0a6c6144b23963e2c8c359528d8c2a18ea940c041247b02dc3a888050e9e1fac6ec928122a5443e6ec87eb25013ba6322923c9cd705742278e2e963316ec73540a185aa02823eac11f01e3075c0a740a1a3f62c6407882c905561f54046852d00960104083819106960284179805f019e1d743a887e1016a12740e085771dd12c6658c80f09deb04448874b1980960b2415587d516322c5c083819101423bd41a847d585921f52926c14b016a41443a8823b249939ce2c385ac970717a488440f19ce603c45c1808ca51308541a44b8380822e0c0e0916f0169437638386b297074a342bb819521b903c6739808d252203c43dfc2d3189903c616480f10a5a04ac02080612512127c0b587df0fd237643a68f03019a4484136844f02ba0efc0c187770f7e0b4c5c15289859203c429680412512070405a90510ea208ec5c1924ca5130b242f4856501e20b4c030852d00822e0c92687510fc202d4877849d1a8a16ec9448f1ea5230b4c672528d80822dac24e4e73a51a39ca947c28122414a361bb82c9250b0a7c3028260a42b132c29680cd02f64852739d2851ce54a2e388872a9dcb0184890852d1dca033a739c041093e1f8416481e508fa4a2c0788e7305a6314c5cc8537249939ce3ef848d0a5a39cc158876a9ce714b43ef8dd901a207b4739528b8082127c3f1880705a6424c6755289a2a607b485d528785e60a041a452858bd20b248845283871a335265cc61519714a068aa85cb212149fe22c8686a4fb01cc586527b961e37945c851ad86c646b293cc1ed037148f6020923ca4ef0d741b0825ea4eb07b484852738dbe18ea938cf9d1a4549be276863c81f303e475a526d9b720d2a935cdb90c7949a626b853b0ab545361ae914ca4cf1fac3a752659c3e105213fc07704fd498e23f83489e77122479d526183b6086292fc7eb21e549762db8516a4b7042c0ea8fdca4b32a848fe8ab0a497075c92540c185be03028b2c3c122c9495e3ac8e90a4ab3f6c7485253804a007405144fb89f61ea42e34f7780c23dda928c6dd0d050dce40188071bb21d241b94da186ee3682927c41d037946363f08803100e127c6ec8749231949363a3875d06e5492e08f8efe9b4336842ff5249871a30e2055c1910155491e7488ecd0995491636e8728a487)) (q (ReplayFast.packedGroup 6 0x5c0198055009e016c00c83d305662b3c58782d3016e1d5c39b89cb13a210e6173843893a32c3c54c854907420e54157810f16260a1c98587dd09ce2c7c26389d093972b3c58782d315320e841cf83951eda18fc3bd82af021e2c4c18a828713951e5e23e8436856700641e982b30f2d13a68aa85cb0a9d0ace02d804f00aa00cc00b82b305f20c0c3018e6d0c06147c2968549021e4c7c5df8aab016e192c3ee8dff00c21d449878baf086a131c77842b38a3e016c02780550066005c2a483a1073e0e541ae82b30c061f746ff82c905ce02dc157810f062a1d3c4e589e513d2376411e927a8567016c027805500660e7c1d0831f0a5a15241ca835d0c060acc157810f263e272c4f289e91c1e08f43228b9e85670d7c1ae82e708fa3e0c21b863f0382383c05a82d309d21d3c1598aa48f2f14b41e9805b009e01545488ad900c21e5c067875d0f46180c98b8aff1cea0b2c7368ade8f2f0c0c17c8aff15be192c3bdc2e71f050f4e1e9801900aa1e5c56780610a5a2b8c02c8ad114ce2bfc18180cf0eba204c4a1857703a61dea533c79700aa0f4c00c8acf0066005c53387450c06139c3ee8aef098e4a3c31e4a6780aa1e5c1e98019159e01842968dd90fd6033402a805b15b201645688ae306d2005c1ae84e70fba2bbc26391550b96299a3cbc3d30032016402d803306a61e5c5878a81166a2e0429681cf1e361d3c3a88dd91e060be41818b9f14f2131c7794a7980b6005c3ee8b908f2f006402c879726362c1a041c00b01051e5e1e9852d00660b4c05b874f1bb21d4c3a487570e6e016400b8353263629ec79c8b590fba2d2426391211cd6491a1e9c01900b2016c02780550066005c2a4835315222a645528a79153a2ac428f82dd06d2073c05b87570e9e1e5439b87d11bb228443258bf90642089c6e682410bd2196c381841322be0f4c1dc87dd157e3794848826d03e61e5a5fcca91154a2ac416e835d021e0bc44ea4a1195323ce456540198032013c02d8aa500aa2a4400b803300b22a745088aab23e21d5c39b82d90a3e089c6f88acb262e0bc455890951b9928fe1af836303f2076c0dc4a11954a3c5c07a8acb252219141698aa11cce070c173888c8033016402d8055147e2b4459a82d30032284426084c717f22d2200cc05500b22b44019805b166a0b4c05b87570e6e089c28f801916720a1c6f88dcf16b217a43258545205e1594990c65b14831c441784a3f802e015498d805b15b24c8402783a1072a28fc57f8f17055e2b7c143931715b20d741788ae306d2290298bc64b0e224c3a51fcad9044e4c8451f931701ea2b7c34582871be20bec3d0c7a106694c5e333839f072a0e8456c929115a629c457182e7055e0c5c56f828705f6272a538c35f06ba29c2948c35f06c64a4251fcad9147e03d498b4a3f8cce0e7c1ca83a115b20abc18b8adf050e0bec51f531786be0d7498b89d515be0da421c8ae2a6430d7c1ae82c923920b2c56f843988fa10e298fc2cf05a62dea98ec3a30b454c6e4a193198aee4afe2eb910a97f303d486786030c7a0ce44ee4a11802e03d478b8a11219e133c4ed8339257d2846355839f0e3e00cc35783a10c5214a41c4931914222fe298cc033016e1abc1d086290ea61d2476f82810c6f180c31b4a1189ce282e505866d14214c5e19083a1072a08d414382af13914c2e17d930aa62b1c7c39153138e2a1a1a988cdc10c75436e01d90daa29f0e841cf914ea61f147c301865aa61b0d7490f8ecf1711428e8518332a6170be45974fab850218547d55309859e0b345714ecf85d61814767443d8e2210f2983c3d716d14c16176805306c20d7430282668f3b1e742e2530395960a1c5cf5301957e0a1c5c852f9815a4be297fc0ad0922015474252fda0c22f7297dc4c30141091e1138043048d4be602488daa5db0b8c97652f7a2ee02d297ac2bb0ed510e63888438a5e70c0c32282d51c1d2c8e35786ab0d461ac45918aef179a2fe4978c2d51dd1474e17191d2a5df132400b804b00ae2a4430d8aa520f60b4c7748acaa5db0d841ae861104cd29561b482d114a94bae3258f82a5d30b4c74852e7899202828e9c29d23a53e363a887e10e9a3e32955c74f0ea61fac3a484e709664aac74552e58aee250a90fc61b156e131c5ee461b8992186a7aec2d305aa2e02733c35f06ba2a845528ab114e30da41eb89ec94db0da45e24a6b861e151490f4a69807a399a46dc36106c6124c7ae40998e92236a049c09301323a120f4c1e900a2299617780c894c70d7c1ae8a6514c629b41f68a6894c70d7c1ae83f3080a298a532c35f06ba299453583f914e14b8e555868b15954b866eb91b288670b9c14f8605230610cc13052df80ba475a96ec6050c794b6e36786b2a5b3119477552d788ea3eca96ac4c70b2314c424786450f82164292dc2d524b54b4e07590649d87119c76152d18a3e3f4a967c6111d03147c4d245ff806a0ddc02b80671dbe0224140817b1d0217fa399c2d10c8a1cca2a6c5d7220e3d443f68805245e19bc2a64b578c8a2d5a7c3c48f1f0d4b3617492cb85a2275295ac227256921960758864a59303ac6e252c789824082962c7eb2312185431a52c385c63ec2960c4e70c79436e03384c3100a200c40387e10fd61d2424f922f21b6022a7d8cfb1128518de2738636a57f180c31e52bd8226) (ReplayFast.packedGroup 6 0x20f446586051081232e30d89b29083186c2c188cb071520f630d858312261cce98f838a8ceb0e8402e839f062e024c33c861b0b061aac1ae80e91e02371438f85290aa2201440188070fc21fac3a4849d1062299c778883d245e48c439981390ce91cce2468b3516661ccc59f483183ce464a33cc3a1106219e40748aa88cf3123449784c915562b2c54c930b0a56191485b85530f821d74420867901a124be246892f15562d94565492f93ea2cbc4978bbe93eb14ac8cc880510061f846ec8f051ee22c1a418c83113ea2bfc5488adf159e282e264915921723ee24fac58313ea13245058b2f177e0b3c9214a0b89920d7429591990712201440382c9263e1d443f087490c0a02d424e82610502471c0478137160d27d65558acb153227a61678ee89063160c24683a1073e01e42a1831715523c7477581f9041e20c42648aab153a2a445658aa1059e42a2418c1f9136647641af835d016e02d41648437106126ce2468f6915fd01760498583063a0172497c52d00c244f22c1c03b008a2a7202ec093003201741af835d0b06244c497843d83ce0bbc21e492f8126006402e858312260e541d082af0c360d744978b91169229e45e68369148d24be333809306ba149c05288031bb220f45558a9d154a2ac46db836913ea03a454c483d8a4e029440287e1093a127c36188070e92200c3f5848d00ce42cc91790f324620efc38b826f0b3220f458e873d046e04c40c1491395222b7c5778f3715b1160e049861b00320174333823512260bb45488adf15a22bbc8598855050a201440187e10fd6464424f922f0b062c72489c35d0c0a46541308a9116fe2bba02ec04100ba0c7430d838b0c0a232e1ae82c904c20a041678aab21662eba39acff9062a3c5218ec5410c96453a02ec0410166192c98f805d016e1d3c6ec831d0712130490f84c923560a9c78a8a9900be3d8a18ec52d0a4e0c7478a818505e62c3c5898a99050e384218ec39507420abc1ae8abf175e2e445a48a79148e186c894813921350616057836106c6124c8f540938032024c00b8033009601340c2831d0872130435186b10b26067c2d844df833e16ba21cd31f22f10c764f4831d13d22b6426f873520c22b7c56c82f9059610e239acadf15fe456440287a3059639d226fcadf0a5a12342618aef20c22bfc18182cb1e6906164f480ef2522137c4658ad1033e13cc0c284c30e6a2bba0c2c35d13e226cc09c81350309232e98f88cb016e1d5c3db80ef033e13cc0548281125e3fe4867891316b124be35883a31199232e98f80b70eae1edc07792910d620e8c465819f09e602a414088cd1ff2433c5ba891385e61a2c19a48cba63e1ac41d18f9d0982067c4658543119b168c2d748cb9b6a3a4a26fc0ef0d5e1aac1d0839f15be2ce45b1931f10b207b42798e931cf615145d78bbf0e3e18a42618a0b21490c765878b13159e4c7c8f887570ea61cdc3f1831d033e13cc8308b1f098612742bb85b0863b0c74589409393d2024c5288ee316262c3c567931f23e21d5c39b84df163e130c52644dfa0c20c76597930b06e1024e4f4809314a206448d6857706c60d740a781e503ae070418e8b7b15be2d8c02392f6863b061426184df15b22e4498f90610639137e0c284c30196011c26f931f016a1d3c18e90611d322db218ec0cb07420e7c18e82f105f22c8c48988da89bf0e841cf8ae315de0b5c46d906126160c741788912830b12347298ad9008e175c1014093819627a41d0839f01260c54540818515b22b7c16582f90196137c2618aef11b641840588aff1eb236a20c2ca810742032c1cf831507d614b44f48041263e02dc3ab874f0f6e1cdc6ec892f0982130c5af82f9019e034402f819f0102029c1408333030a232c4668e84925f010405b8751100a1d3c6ec87570e6e0e84065839f062a4a045af915905f2137c93d9061173d137e21c84df125e236a5afcb7b175e3ce48308bbe95030d747674a559f3a2ce2049c09314a30d841ae8605210510e621c8aef149b44a4525c577122b067c7a04439808e37943ae875f0fc21fbc24e91550aee16540cf84f30b55024e06589e907420e7c1ae82f1062a10e405888db1496130c48a8b7b174a2ce456f82d3228e29544ea891701252456261891494970e84065839f062a0bc41ae8baf17222f345a49309150110e61d080cb073e0c544f482f114a24c245af891509860be41af835d14962934489843911b62f32528c2f106be0d745bd8ba516c62b7c1699147149f0f5c5284915a6120be44e989151226024c5274b5fa6122e0459a8b5f15b20be402291fc95030be41b48a4a93d303ec024852325f237148238e1b018603140ec82c91de2130c77b8a8117f203ec6e28523009202cc4f48b7a9de32f345c88b4914e22db2540ca81161d2fe65fc8e678eba36da5fcc7a30fc23dc459a8b3f16660be411383d7057d1e5e3a7852d10f10b961af835d05ca1e5a58bcdd90e9a03348a281ed02f63d1a44dc74f2381225e44d889707da2282585c113236527a656f80fb22ba411c70d81d913d12a0658b8b0714e22c2a1e9c51f07a529ee520930e94f34c045d74a679cce2a724f4cba5167229c45b1443986d20f5c5994019803210e24e8c4b10112139c2ca89cb82f616ba21cc51f0c063ef21e9c6031fd50ace1af835d087100662a4835f06ba))) (q (q (ReplayFast.packedGroup 6 0x3b843df41a58382052c2648277008202d43a987e3094215dc059839f07463b8490f8aa5044e373454e81d7032a46b40d292ef05e608147758a98827f17a400c805d0156010409f81ab05920b8c05b825f0ea613243f18277094215dc770835d154a089c6e6916d153906ae02e8489035509de7708ab084bf006402e80ab0082127c3f487591eba02da0d5c05d06ba019402e813f003202ac1af835d0356041c07a825f014106ae02e8019027e17a4055835f06ba0d4415586310356097e2648ab10f7e28920d5c35f06ba052c4ed8a0f13e21024169836c834b1efc92c413f86be0d740d240ab86be0d7412f813f0156069623e82e7086d02ae2f4809304ee0a6c56c8ad3027e069457181ab14e213042648ad101562a420d5c2270bd20d7c57191c907ae38144eb89bd0caa103450241a5844e011c246835f020e03d45488acf099214b4030849f0fbe467c6ec872d08fa0d1406681ab23920694513413f812617a413b829b15b2011c2a4813f020e03d45488acf0992018424f87df1bb2452a09fc1c1012617a413b829b15b2011c569854d08fa079471c8ad11522132409f454d86be0d7457191c907ae275c4f68655140a101424489f88537220471a81e30536160c1c5c4c922fd09de049827706870764440427795b2011c29485d71dc22a442648bf722b5097e04983a1073e0e541d1825f05d20b9c56c8ae3107a1534325827707162b5213bc54d107a024c1748ad905ce2b8c1af835d07ae27b4500823d139e0ce41a182ab17aa2a4430d8aef13f6019c3178a6b04ed0e2e1af835d06c61a8c0ca81d700e206e40a7850103f2012c32d8acf15221c0c977806107151a8e35186b106ba2b442c987328a9b20f404982e915b2089c164848d15fe14ac32288411dc22a4495484c915fe1914295848d219e1534577484195fe19141138b9d159d20f6174809315b20b9c164810701ea0d145488acf0a5a018441e906f15fd20f65678061099209de3258ae304ee196c381838b959e14b42a4835f06c6175c84988051006204c6ec85c5019a452c0e0927884ef19642eb8a6284bf024c12f838b15b209dc08380f515222b3c264852d00c212241a482f3019e1ed66ec843d9006424a13bc35d04ee0d4423e91c887171234440852303c6040414d81e703b237fc264843d0a560e2c7918b3487170d741c582768e6715fc1b489f28717123432282d105c22cfa13bc9c904ee277a12fc09304be0e2c440852303c604040f381d91bfe10f65ac8bdb16ea29c45cf438b84be0a04049854906be0d8c56c8aff008e10a42b28acf0a5a0aac54884c900c244848a8874503da37640df914a8537220471a81e30202079c0ec8a6684bf199c1cf80bd89123eca049c35d00cb0b8c942405d8032024c02e806504be1a2c14d838b087a181405e873315fd02f61b0835d01791cce8ca831d15de19d686d9092887b4b8c8ca8a908717487c264831d25c50a6e02e825f0032024c032804105364b8c80a82cf0ea61f8c1c5831d243d0e2e89485771ee22a740ca805723590a6e12f82cf07160a04049805d0032019426486050d620e8c74891290ea615dc3a4808f053605ec26d8f808717024c02e801900ca18141ae82610f6a0b24264863d16e6136c7ce8b4884bf0064049805d00ca0e2c12f8adf1556132430287b514a90e2e555836106ba18141c58adf017b3714176903d017a099a1c5c605050200ec264838b016e44a473187530aee019c3a48baf0873136c14d438b86c20d74164826700ae29520b5c06110f64482032c38b09920e541d082af02d6065433a84390d1601945cf8ad9263e2dcc1ea8b9080cb065433a84c900ca2bfc1ea8aef0a4e3a0a1eac4db244901961438195025600ec264835d263e21047fa909b2252398c3ab874f0aee002c03187951bae054c4848241030e07040eb83b50eee1de4718850d254200241a98a8716da01941ea81b08873132401d81950cea10e456f416b871600ec264839507420abc1af835d02d6136c399868b0c7a18ec2f48621093e4c0c5ac8b9f0fd229143ac836910822f6c21e8afe8e67136c01d84c907420e7c31e863b0bd2188424f8bbf0fbe1fa42958dd90eb2210456f83171e0a2c4c07490ce82d70e2c35186b10b260e541d082af0d620e8c2d185ad02f605ac5a48a790afe175c524416b80ce48c40b587450bd21fac7c7863487170e541d082af0d620e8c5558aa525c60e2c18e8733153a20f439584810b462ac41b48a9d0d461ac41ae85930b5a15fc10b89f2907b2a7435186b106ba1c442c98ab11f3a15fc0e982d706d22a444f98a57017e28d2399c3a30d62065433a8a91263e44a42bb8f808ceb0d741b1805120490e2e2609225243d0176049805d0e6618141b0835d0e66015c3da826705020b24176838b15562a4402080b70eae1edc19a82f305f62b2c5ea861b214a2afa1c5c4c9007642cc33a838b15dd19d68e383a1073e061418a8b1317aa4c2c33a473391962a94264883d0e662b62465c047107a232c2648aab16c22a42465c8cb263e44d2465ca9115be244c14382cb0cea0bec18e8afe90834c7c05b483d86ba0d8c02890cc8f6b0d841ae805704c919e629180e91c35097e1b0835d00a60bb412f4675866a1ecc3da87b70f461d24405808b0aa2002c6ee405d8126017433c861b125e024c02e86790cea) (ReplayFast.packedGroup 6 0x46425fbc6bb21022f76834886097b72f6c81d870d0c0219725edc65f0cc218042fa90dc849300e404342438492001412146ad9ba60afa2f0cd7707ae351a119c5e104651a9e35686a70b6d179601782330d5a1a9c2f2925c97b3124c29d85168dff3884756811f0b6a1bfa5e6c3a5072e0aba5cfc87112121d743c887a304820fb415f416b807205aa5afc75116be2e7a5d2d091217208a25cfc80504512e760fc8e92972313b46f14b7f80963b8a5bad01d1baa3c1a5b9c1d114d1209e7bc88270ba52db60338a3496c3187c2c14b5fa21e1d3a2b6c56d0ad606f25acc04301e12d260d78ed5057d2cfe86f81cb22ed21be377870510de397a59ac6a70d52168c1d5862896670f1c911446d8db20ee41378e1c870b11c41c2846c965f1aec591cd1121012c7e2478067098e37a258dc0e722b9217601c82871be518260c2885c84ff0a4c13f43798c120de22c4c057203d10de3cf843680bb01742c44a63859647ca2fec5fd14c50b960f382e4961f047c83847af8a461eba216c0ef08592c1e171918295ff0f049134aef8a663bca37fc0b10dfd2b8e01b907895ab1d743a891f082d736dc6fd816a8bbf044c0e3911689770a1c01a91f11b9e1d4c0059200881301540578f010922150c03c8437099e12e425d83990f8610242ef91d695a71c54381920295a307e407a8e7a959f01640ca858d0c252afe2648ab1891a2f6484943058c8a0c12554c06106064502552c52d00c242ec8ad4aa18b2a15dc7d09154953b1a1c34082f30c2a393a54cd1e910052a462e5925e820b041475a4a878a8a03a4540c0e1200a29f253cc487202529c62448726843703ec0cf84f3043529b601c82870115299e02a83d294c708bc313858282d705ac14382cb098242648554a57850e448a52ac70314a3122439544579d5601d4187845724d9293626d9240949300ec3a487e31f2e4482523c5e909b618ca522c7dd002e0f4a51ac527098e42fa100c015062903fe07f8200944b142c32d4a11898a3fa2507c595225528063108a011e29281629e8e4494030d0431d45598a32156226bc4d7222127ee8f4874e93eb14e484349f38986463a4f3c1d11c163cba4f2c1d52291277601f80b6939f1c542e849cd88aa118411049b3997a01a463d492f80823e9c25049138a4622ca484c2f9214621c22acc4e10ab1236e0f88f791baa424246ac75f0fde1d243ae87e1098a23548c78ee70995232e2ed8fca916707648254131806e04c2448c5771e7d22368ff85d090834c8432f483d808212343b5874f21bd20061b088008f7f22343b547af85de1c446f047ab8bb61bb47e5478d83963c6a399c68b0a56154a358c2cb1ea51a8e35182db05b235da351cd8b05ba35ba133c05706ee099a30dcc89038e325a2c1c64d0bcd15360f1904a886f150c3d744098ae205c409443d980c222ca1b0c78d0f563aea18ec3d9245d0aae02d92ec84ef01e42a184ba80bb012c02e41ab8a42386a09fc35f06c607e40eb81b881e3044c11387310f0e46ca02ec35d06c6064407840198032017409f827717523b8413b8ba908122b9c1ae8ab7243e00d40328b8905a602dc3ab874f0e6e37640d58beb1fae0dc458d82f301ea433a13bc32109820e841cf82ab15ce0b3c13b831d06c201b49488e9d16d22d0c42c81ed1d2603742a2831686c309dc19083a1073e0c5458d82f911220d7c4f3835d13ca14b41558ae7063a0b3c1b08bdd0af636dc1fb875d178a1d448f8930c86c3418446d8beb00661914707431d859e0c841d08ab7243e3a4418e874f17d62aa46ec8fd7163509de1558ae7059e0c842608549086e2e2413b8ab7243e043c1b08e910a8601e45f585290eae12ec3458845162110de57382cf0642089c8f887570e9e1cdc6ec8df117d60d840778b1b1b6e4bf21b0c4c10a92487c8d5810e85570c84155836101f603a455b921f260a2c6c18e8b890a5a018417c8beb10e210a66e9837086c3148c1ae8dc51062386c5c48bc5168629c41b48b6903b2074c4dd413f80ba006409f8ae70a4610245d48361156e03ec8258dc51062386c0ec8b89178a2d0c5388b6888130aac1af888105d204040f381d913ae4c1c5e2436181020e841ca835d06424c145c4913f055e0a1c0b58b1b01d20d844e6416b850e05aa1b0c67901d22d0c4188a6c85570aac5d482cb059a2e245e2834583ce40f2155c8810a2a079c5c482d1178904fe02e8019027e0b3c16a8ba905662f1209fc01900ba04fa13bc04d14a104fe09f916f1e5d04fe5a1813f04ee45e214dc35d06c638fa13bc35d06c6000c01a8ab7032244740e081e503ae02e45e28b6925c21d3a12fd1590d1620141c487a3040b00146f841ab8c962a1478a8b1b05e606962968f02827f2e24055c03f22f1017600c805d015604fc0d280a10032017409f81a501563e74159836106ba081417182670852015c59f8b5905aa06aa102c05d003204fc0d280ab056601047ae917883570104295848d200602da0d2c2b3099209dc055804106ba075405a87570e6e01940d2810701ea487c5528a1124260d045ea41a581560acc264827706ba01940d2804103aa02d43ab873709823b8490f8aa50c7a277431983390c42433c50841a5899206aa09fc01900ba02ac2f4813f0382052c26481a503ca38e40c48a9c834b02ac2f481c10296132430281a50357)) (q (ReplayFast.packedGroup 6 0x3ca07fc0ff09c9042632984e50a7a146c27881090ab513c627884e58ca60e8411a8395055e13b45de84e507421a9476844e58a364442079c23500322edc113851b01e64c7c1688adf009e46fc4ce81e915562ea459c857f09ca2d8c0f08103232513960898fb7175e040c93440f3844e158456f803f01e6139400c8bb70a3649a45d7848f09e227dc6f1919b177e2f5c29290e481e7158400c8bb70a36274c27880f307622e9c8888bbe93a7158456f803f09cb2aac4e98bbf1cb62c4c00c84e5176d274e00c8bb70a360e841cf90d50c9637fc5d485e9016e1d4c3f1849f098a1cd45d7456180322edc28d83a1073e46fc555856101da315c18a853d0c9637fc342862b2221158600c8bb71722374400b83a1073e0c5c2b08bd713a5315e5df80ed16262f5c030853920d92fe6081883097b339dc7484ba3806a2e8c05b4bd7a6162efc1818b12974f2c4c5d48ee915bd2e8e76691b8956713248e347dd9ba64502329c019176d181e01a8388894b1f7400b84d11ed6140c32984a5094e15a430344e58a7e1392551cc0f03a230c2534c511143128f60208e59094128ee24a84910b25286627f8660942b2bfc1e08e3a8d731ae43714a139b120b4c66349c59932071c64549c3838e32524dbc03d136d05262408148938318f46e58632936f07448698bd7028905260a481951c79112e45d8895065222220a4c149136e16fc4e043dd88960f724e0c217143226dc2dd8149842e052450a8149042e284c2de89b78426085c0a489c1042626dc10b85b9138526de10b820d0426271439089b691c3238447180309473147c79649c7811a31842638d9e936f270c4db85cd138d28d6291865a944302340e981cd1a2d287e18a8fe3062d178e2f184db0c51287616a91fc845b08b4131485183aa2f2237fc1950c37186c0e888508c371bfc30d459984da166247bc1d11a611bfe37f81d3039a320a37fc1cf10a115562df85bd13090a3614686b50aa9166635c91648aab38cc37145218a1e1bfa27ac4531d59135e26b84f51472173c51e44f58b9a172c51d44d7943e28742e48a20860f01dc18380dc835701dc06e405d8cde2c72027c4f500ba15546c584d70356349c7a481d91a9e044c0278c57006e070429485d70a423c942bb85c311ee204440a8cef1bae1ff475891df1b1a123c0338e61057a1cc226bccab0aaa362c0278c5709ae349c0ca805913421634309808d1a9e1e343a888051546424a26bccab009e315c0e88a351b1a14bc26b808d0bae166251ac5551b16017451a8f33011928d665585552636362a2aaca351956155426b808d009e315c2648b6a8aab013c62b84d7011a132402e8f710aaa349a51ac04f09ae28d46c6808d0bae315c2648529007601745b98d2722b639a40ca8805100e1d443f090df231e353c2bb861300ae35b4524918119dd025e01d853720a23e7404b80b48aab148c70d40978ea61d243a78dd922e5013e027805d012b067c846404f89e6025402e8097009e390a04bc05d012a3a7469384ef011a362c2aa8cab0bae36d204ac07300de025404b89d18b5e168c2b485b091ef39742eb8f4e8aab15541d88d8a8aab135c04685d70092155448985231a9e15347ca8d2691ab067c03984dd2219155602e84c1098623dc6c644f5811a135e75a805d89ae017407d8caa80bb135c46a84d709ea363403985551b1612344e88cef0a5a13740cf85d700ba41ec5348d9080bb15546c584f51b1a135c87790d31a9e01746934a698e9e1d443fe876b100a154c33485d114c316542d749d181de135a27ac4d709ea03bc67744f589ae13d446ac109011913d62aa8d8b09862d7c2aa8d8b09863e74693804109ae43bc6a784f509d241da2aac3b109af315c46a8cab09ae02342aa8f1b0eaa1ea45308d8b13a2175c4b585c293a329846c588d51956135c0468c570aaa3c6c3a987490e9e1fac01a8d8d0a52131c03389d094c3235465584d7011a315c2aa8f1b13e71d44402876e8aab235426b810f195607040e581d11a9e349c0fc8fff0dae06542da84cd1d59135e62b80f719de135c6c5851911aa32ac27089a11a4e434c3a78dd9222227ca26bcc5711aa32ac01a80f719de2e8c6a784d721a6349c5f485551b19235646a81030119235662b8a611b1623546c8848d01d233bc0308bf90aee15fc6938051032a184c6a78645156523565308d8b0a9228d46c68c57099200ec46a9093100a1f8424f85e91ee5298615b88d589da2352290c52109c229824f9cfd71b211bfe28086fe91ab136c2738d8d146a362a2ccc4c714d115562aa8c57021213d40468577098613a44f945558b32139428485551e7a23540f683d8974700d459f8cee89af146c058874f19de2e8c26b85091c892e8e3a987490e9e376401a8ba717463e7426592a32241135e24684c51b1a2f6426b863f20b2364251acc570b33023429384c50076019c2478ba71746424c2eb88051006201c51a87e10fd61d2424e849f231243cc045857d0af217642cc826f077e23a43bb88350e82190c30b4e05820637126f9c03b207e3a4254ec0690a662a726f8c04901ce0312274c52d0fbe1f8c6ec87eb100e13a48484de99bb21d247358e8a9bbb09445994dd58aee070414a4db58afe442a688c04103aa415239cc35906b61ce264bc0af0a8a381a644cf910c3a18ca5fcc4c916d6) (q (ReplayFast.packedGroup 6 0x38ee1678cbc8d471a8c65a8cad05ae328a577c035098e3a443a88aee9c670b3c7b34e1d84ea18a270bc8b70cda230a708c6d1070125b649e83f9129d25964b689649237246c1f783f31249246e48d83fd12e9382e705891b07ea24f2705c3ef07da245a703ce07122e25341fe893a9c0f381c48c840b12c1381e1fa83f91249380e27f801f018a10ac0614e01914a23042028898814b1a2c0524de3801e09025afc4c316be43b26efc4c710f937760cf84f32219376e2bf912e970b07145c24dd5821a4a5a6e9ce090b8d2e160228b849ba3093c12d8030871700ec1c54da98f3a20126c8c363024e469a582c1f71609363610b85ac9b170b3c69647b983a21ee259cc1c10c3616cc67e4a5fa0b6159a52dcd9705f23412521ca5f14860cc452d4169879e05a24e1c1d11385117671b844480bb09c402e433f867e2ce2159c33108d106d60da845d056510c62188ddc8d6f107c1f24445888a11a2237c3bd08de38dc35b4d6d9aba12fa591c73d030123ae76b84f32229233e7e680e488a30ed4228413b827604dc46748d791ae237411e88ea87ef0fdc35d81351645353e340827d0d0d351632586809a4f1c1c32d4d1d8dc216ba677d219234505a613981689957075462b8c40887f0ddc1758711087d21b6296886c992b05d42d14c8383fa458a429c85323e112de37086df096d315e240928a89770b6425d4bd78d16405a5dfc2eb04cd2cbe1db8b2e977b1c1c3868ea0976f13243f3c03b0fcd2ebe0748830970b044c2bf8f710fbe1f946eb87730f5243e25c0c2d31b51146628c84a2962f1fa43a687df1bb23b923cec8130f3a1f02204c2e9019104160808523020a023471a8c4d216a34742048d7709922edc7b88ce50fbe1fa4030852d162d102685a8d1d175e35e471a8c4d170a2e047a48409038207646728adf1a892ebe71a8c4d020a02342638e7f1aee2ebc6728bb7820a023485a8f011a3a3fdc6a24baf820a023426390b51a3a2e9e2748f70930f175c4c34b918f5220264049092971f15dc6ef4b898bae46922eac5d505e64c4a5bdc4c71fe510a61819141155610a2490c0610a5a00ec264892096d33ffc0fc81d701ea14247014b638ade16da1eec6ef07b92ce61e58273055d2c4e8358f0695bf479478347ab8d7a1eaa555c4c900c229243af9140953f456458e922e94d72c7472b4a4f854a2e3a3d0c7a114c528ce29589f7891a1ac24e9c5191409214e3ab873714c51abe3a888051c2d178e2eb873288af151422b455f853e108e131822d0c6a178c31e44138bae08a2102c2cf040a40520b4c46102d10f960da83e085cb05dc89b42b388460f92084c1d50ac101c63818fa480b3016406380f307420e7c00c8be3021a01c4173847d069a380454f4071818e01640388b6901e60acc5738bc505aa042455b803500322f8c28d906324b6214c5f54071818e01641728b4301e600645f181d700e2142454f42e580b2031c079835d05ca01945c442e5818e01641598ae7178a073c095835f06ba08d41b482e516d20f5c0f58a3285cb04ac0638059056603cc00c8be30a36043408486af07420e8c1b180b124d203e42ae807f25bd0ace06380590032104c5f142ab898a0282063c01901e6157c4e982e5018e2bdc15982ab01192776262918885570d740328b9705a600ec24681d501761d5c3a787590e6e1fac15589dd17e213140338fd918023c4c53549dd97aa042c60042b3856603ca063c2e50032274c079835d00ca2e5c29182e901d64194063805116a207645b889dd056602324eec35f06ba0b441b48a4e85cb00644e980f30abe277457b82e913a60064079855f13ba0b9457b49dd964e0d740328b97044e02841698e5b098a3a447ed8c01205a2fc2172c55f13a60064593806101e60d740328b97044e00ec246852313ba4194063805116a207645b881130e621e1c17291b30119277608080f293a747ec079455f8032042407991fb1585104e08280f286e30b4c77441099dc203ca02cc0f31dc2016414d80f280b303cc02c801901ea0422155c2f3061e0dc4600410985562e5c0848ac3006a104c5b881cb05a602ec3ab874f0e6e157c046847d13a6300418782e70699274e1b8864505e6433c7308bf08abf375c5ff83d70a8a493c600441395a204fc0fc8bf116a23c24169848f1e5e49dc600405981e6042424883a10746157c058801915862c9c01a806105562e5c28f82d31cb6089c7488c010eae1d3c3aa8fdb148a435432587d10f5201fc5f882e7261e3a142478e61011a1c0c02c872d057607542e38b510266104a352cddb07b1157e07980190abd194e52a85618bae3e922afc10915862c9c5b8855b806a2cfa278c7031d35139611382d324a90a6e086829a821300640848af709c200640848af7021a0064084855f15ed0a6e270855e821301549698a6725fe0e841d18e3500fd03fe00b907a81e7194c07984ef155503ce14d80f316f64c1456f80ff02110a6e14d8baf0a76130455a429b81e62dec9828adf01fe2ea42628109975203cc5bd8f9d1672015c5d4835d06c63e7459c8195053637540aa40ff81e63b2c5bd40f389ca0ec408484e501fe194c97c8bbf01e60b244fb8ba681ff03fc3ae8109175e139400c8bb713ee2efc83f8b1281ff13c45898019176e14fc3a880f30592277407f8ade89e31e8c0848bbf23f2) (ReplayFast.packedGroup 6 0x37044768939084e16644c54447935e00bc28884ff0a0e26642ab854b047e0232215c6cd1475105e4a9849b12b1102e1de86b517ba1b521eec6c71c850e1624a849310b500be0178729070a00bc3954385870a00bc9228bbc870b00bc4b1897d092e124c063832b065e24c448e8dc10caa18ca017c02f0e42260c4bc8085041e1734478402f93020e144bf86b5010a120410b88d10816217c3e480850a1e00bc00f8027005a083c10a88f111c206ec1ee8dc912a1103610b8084870b25e40dac983036a260c4bc85cd052e23c20dac5c912ed028e1ae86cb0d65021620680a3010a15749228385014622940da8085003e13fc06280c3086a11c41f686b6881b10340518321010a06d41c2c89906ba1b2c20b41b58146229445f83bd010a420443487db1b8620a4442889f036a220c2018384881b028c45280a3248a15742068085085610d422386b7811a11ae00c8bbc888f1034215846b08e2021444f81b50caa221445a844708de22fa238c085113e22ec344832b112911ae0519245010a0fb45de835d113110ae0519245010a12442158ba91779112e1eb8d548857223c19788ba882f390c394440d8146088c206871101091036042850f005a33f437f8882878321a4373436d803e00b476e433b8922007c24a802d1c7e164a146c6c91c85028e042802f003e009c0168721014509b634c82d1195108f616a804e8147230c05188ac826b131420640a38b9a22142e48297115502160518135010a222446088bb114a0ee439288bf0dce219c434884b0fb60acc44f833b1bd5021627f8511010a08f411fc4250cc108f604283c50427144427f865b09d6198209ac0a311120214051826d078a144427f88bb065a223c21284eb0cb5021604280a304da120445f88c1113204d44218ec511861bac5fb4135810a028c44488bb065a223c136844b08aa2264460823d0a22009c28383eb06da0fe444f8ec50d6e037c50f8d4f0631021605186e3051a222446088bb117e22641dd8239010a21fc09a836d0426380209ac6e3051a22ec45f88c10776028c44488990472021443f8aff10d21f6c44783c1047a125c249804f165e04d431d823f0e4a22946e08445112908fe287802d1c0610ac20b8883037a270a09ac8c1005e007c013802d115222b2042c0a31112230457f885f10ee08fc43487db10c238c4433884b078208f404288a70c5611ac027813508e22292235c8991182125c24a83f9113e18043478e291c2d0a360518889118222fc44c908110be21dc11f828c881b130c62e436d91822264206888284db222445d83311149028e2ae826d047a230428884ff0cb6028c1b6846b0e4a118c40784951d5e1c64723436d86ba0d7c00c836d011909b623580a30a2213fc32d872508c61984407826d0aba09cc11e8027143e3abc38c88fa92db125c24a835d25b523ee17782c90bd20a0400f849512da0abc3188e4721fe006447d8e7115ed25b624a83951c8d22de762836d87e625b2051c46b047a09b419f88c10a2213fc00f80270cb6198431888bf0146052444c836d07d6105c421cbf70dde227a1b6c01f004e028c1b682f084db230411a86e304aa096445f888f04da2262407c6dd0e491b8e28884ff0cb511ae23588c08d830bec1818cf48b732e146aa446b804e00bc00f802d112a22ec45688bf08d61ad445d85110a0e199c342862f0dc6229c433854b10961a32235c6b5090a22dc33786e310be219c41a884b08d622d431888a70a961a32242c49709263872205c3c30da90eee36086b512950db627f801f0426030a14bc49509263252136c40b06d908f611e832111820a5c45f86b50dc6219c425826d077618b445b88bb0a221a3c3378895067228621ddc8bb092e124c31986290677199c347426d847a230445f86b50dc6218440788671096217c41a88bb064218c431788b5116e11ac34788950cce385c19c888f077637ac44f423f892e124c1c7826d04de3a0c44a88b71186210c33390c6847b230444488bf0d6a0c84017801f004e00b4456872b0e4611fc2428e7710fe08fc4538e8322ca08d419d862b116a08f444c837d0da216e219dc8c10e5622fc19088890676225445d8aff10ce212c45b866f0d1d0cee28884ff06761982741c497092609b413788951b8222da11fc8bf11120c842608085047e09b444a4e77918200bc016801f004e22b444488bb117e22a4453854b15fe219c42583210d2122a62d385b98b7222a24c8c5cb1321101643487db05650fce20283f312750ace1dc844307e60aca485c0431215024e04992c29cc700ec8b44d278c9e349a72fc2cd21c5396617392088bf3010424f43ff8bf2409a1eec3ff07b92b060288ac084ff0c4413f4ba9818e2ea25e8c4c517a136ee2618dba9b9b1e4c82140838002020a5ffc2d12569064e0c98f9a838700f40e1499f8a6a1bc24c4cdd717fd242e16e8dcc91f70a94893478385aa1e0a321c5350c8511468e98f0e847f125c2499310826b0fac44c888f08a210ac09a8882847708ec48588ff047e23ea4c2c9891309264e20f8ec49313126c4c948d3933e126c4c4413b827624fc09a88d2938b115493f47b98f722712491d2af011908ee4918239047625123bfc01f004e1dfa132c02f003e18141324a5b94b60c0c17d8cf09ca700645f14e4f859623ea721c6dd0de63a82473c5b911cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124424a84930b460eac157825504b2381c24089c6804f13fc2838557005e12441948e53004e28ea1c7c2150e510db624a849306764c74750432989fe1444137402784d6163c7508027105a1c1c395823f06510d4e316868086771c64391426f8d921b3432d426b9a3a124424a869d0b2609ac249802f17be13fc28381990aae2aec2638be684d725f401785110922141c36f86dd224a25ec4c1866d17d9099601784911ca508ee2eb8ba482c7149c11490a70965027629390db0a9d00be04e872b010a08540b1802f0b4e027400f802d047610ac0a7836d047f084c2888425143108ee04e86e2835309bc30b4163813a08fc051413991ca04ec462813911b904ce14387e68147028c4c588ed0b762662051c55511ce239204ec09d09da00ba04ec49509260274370931d1779027604e826b1d92021204fc51109fe197a04ec6dd013a0c840638bbc813b1b7401780850a2213fc04e809f0c62197c5de82c90502124c1ca83a100322fc456182af05da2e8c57b409d805e0274279802f0b4e0a3400c849317e21b7437980a304ca0acc0638497092a1b24714808515860e8c7fa828704762bdc48088ff118e243c05f83b507ee235a04ec6dd0de6028c132833b071e00bc2498085013a169436e86f30146130424b83a30c6a37045de80c7003208ec02380850916124c1af835315162fc456180671fea29b41438af70e8e240447f8907120a243c47e8227017e1cbc1db856305ea112446b81330352058a1d1c3dd0caa031c00c8ac3050e393a1c7c6dd0de6028c00f802d02aa0e3c1d183dd0caa031c00c8b510596247c48b813911910e8e36e846b071e1b7437980a3047600b400f81550746235c09d8b5117790e8e36e80850a1e00b421a80bf03d608240df835f17790e3e36e86f30146099419dc2b317790cbe9388ca6856700645cb42978c0a349a147c1e114c900be28884ff0566198414792dd051e18ec939832f05660a5c01780850a22143c27f84970a0e00b4249833b177a0d7c1d080c7003218a4343831501ae06fc7228b97011a2dc416583d712310cee1d4839f17790ca6042821506750a3e1c7828f052e00bc39186c70e522ccc0428217042a0ca21c7c605051d0cbe19080c709fe0acc2888661177a0214939802f068e1ca2159c28f0caa0aca194c33b0b610ace0178722852f00bc3888722851f00bc3948085042e34743718bbd0746125424988cc84d709744cd899111f1097612e88f50b9223ca12ec5cd0b9e26320d3c63d090a18ca017c1a70a2213fc32d825d034e1b7401784ff092e1254283855704d60a3c146870911a626142a5808d07da3b1420b428f8a0e13fc2ab81a7005e124424a8493074618f42d1828f09be487a147c02f010a124c5f884c51586026c2d7426b84ba1b7437980a3034e00bc24b8493128a252424d893f051a031c19586331b82249a12ec6dd0de6028c135825d0e4224f2051c497092a028a135c72112e509760d3802f04ba0a34390896484bb00bc0d3849709260e84390908112d225c4433854b109618cc31486670d19069e0d3826b04ba1c844b8425d834e0f741af826b12ba1b74379896d129213fc28383ed0032155c12e426b834e0f7406386dd0de625b427f850704d60cbc2ab8019051e195448b428f86be09741f68655123109ae147826b034e0f741af86dd0de625b43638495092624f44a786bb076e42044308e31052e28ec42d429782560dbc32a8e0a851f1c840d3426b834e00bc1ee835f12be1b74379896d129626b427f85070e42155c4cb89730a960fb412ec7110119069e0d3872b06ca021400f802d042e08fc0a7842b0b6108fe10a8084834f109c0d3823f128202142de821511b908fe27f81a70a2208fc1e284eb14d1069e36e81a704ba09ac49e425d834e0a3c4a581a704ba0a3e36e826b892625b438c8a6909d60e641e38e6e84bb109c0d388b71d8a24ec377840a834f109c0d3893d129200bc4a583bb077a1b5443487db10ce212c42f883507d6125c24a825d0c5a251c13586950dde24ec71486cd127e16fc46e841f122e0cbc2348691071e130c30c426b87d6102a12ec94b1292125c24988ff0c760cc46e08445124d069e1f585e90dba00bc28884ff003e25b437486fd0e361c641358a69059210bc12e8a651cb218ec1408eaf034e24b42058936834f0a3c4b98971129e25bc46f86b508921c144378875034e20e447784ad052e259a147c40b135a269c195866f1aea39c4659426b8dba25b438c849709263704242826b12e226b449a890d064e1112135c6dd12da1c642428493092e370437e826b125a24dc49588fd080a2bfa135c6dd12da1c64242826b06560ca4481426b8926125c36e896d0e3218a413584850dfa0a3c4b9890315fe285443384c910961a42147c44512be243c1dc82b30fae1f643cd884b051e132434844458d6a0ef422e86d4884f1b7424b8493135e26c44a6896d084e25d438d8719077a111c1f584711b82121449c89110656111471b844c88e30fac4d883bd135e144427f89a91cb218ec7578939065619bc22292210d1d111e2238a6909d60f1c31d44478dba25b438c89750dfa25844d7849709263704314848512720e6419584eb0692246c02744278dba25b437e89610d9e26bc4d8849709260f1422383eb06fa13ac11a8259124a244431d83fb065a) (ReplayFast.packedGroup 6 0xec2e7802701b105960ca84c700a2078c204903d0cf22cb42ec8d7519ee059484945d980ce131c29385cd0076173c013808b19da0a0443886350ebe18543f7922e8b9f131c2938e7c8b9b019c6c18d0510f6009a2e4c4c3098e30922dfc4c10c0a44ca2dec57d16cd169e6db8cb28ac7158c60c45a585d644222ccc7150d05160e1ad8cb48ac70ec466045178a2e313a2aecd83076231522abce7f1b2d15560858ca88a970f141bd4105820a013a28bcee11add144e2798a0c8a2319243e0450f99f243a466d439d85d20e72016c3690059141e30e858289ff349c64444eb8c6609e401844d785e24412256c49f093a1b0c2bc88ca87932b0475c83c92445125e0ea857a803f007c6e8416f803e05ba09ec01f02790b9600f82e482cf007c0b34495803e325a249c01f1d09124600f86f48917007c28b4485803e36ca018c01f006111c6588863888db01a4293875d0fda201453b446b85d6460a234c2eb1e99117640282058ea21e8c102445785e62872226c2e30c0a2c1c53f856519f911261528b46888f01b48e5444585a239d2218c281168d10be034820e86c30d847a241b38d1606ca215d06b1df1109e17c800e814b14b40524425891e2a5c84941b385fa3c9a007c3d703e241243ae87850f46003c0d9442189863e5220fc1d3082f15fc2e1440f8f6a36da206c80510061e8c6ec90fa88173a64401440583e208ea007c00f057d0ffe7ba81ae814b3a8c85c80a487f30f5c1138b4887ef074c4c343f3803e3dfc2918c97036e45721f3c70107cd0f762eb85c48797298c39b8645091e42121dec113133d0c9e1eb8227100a200c3c887cd24360904193840e877707344c487df1022127c2e283b98bd21c0c51a43b78c8a0f5c1b08f6086b337643f5835921210eae84983a78072019c24788030276059640181650fd61b6491743a38dbe49421cecfc5002e15140758457018a140c89243858fda3e343f9436d8bae39a2098c039100a200c40387e10e92127c24e808b046e04c21afc1c515bd0d6e168820e86b3172c87943478a4e123c4018dd90fd6379491786730ed50ca684981658072019c29384c7091e201440188071bb21fac3a48de5212248bc879808b04e2113c0b282890f8e20fc30b85dd220d0c7601c8527098e438424f428d85d24baa137c0370e5d09ae967834e84cb175c5b9426380ce37643f59141197248ba130c4c70ce9097684985d71b51096683f8f870eb909561428a9e847f131c117c099004d084e6fa87450e92443c6af415f8076036629384c701b242cc72a90f1063a200c40386c30afe17643f587490be243cc731883302be0efc9494211a4ae206a107c3030fba39d20aec68b024505363838f42813716c404d85ae819b424c030852d1006201c6ec8749019e033489084cb06020bfc0ae8dec828342dc8ac412385f60a1c16587a081bf18145df407784c6098411786d10d65009678081f90a1216cc2808af715f6009407280e300ea01dc7438bdb024605340ab40258b6a16cc28985010a123c0457b8afb03f2391c5ed865b0e1a1a2435981570246037c01285e70282069e33f923882af075c36b41419e022bdc57d807500ee3a1c39441238b663c0457b8afb0b6a391c64785130a02142407a8bdb0cb61c3438886b3011a074c0d38157024619441784123824608541088fb3028206d61d385a2824707e40dc8023024640442d1923909ad069e1ff82f082af3c042d98af715f616d472385130a0214240fc8bdb029a196c24384770d12233a0a6c72b084205167628728828316b439585af0d92139c2c9413b86b20d6c3964139889e057423640a383e214dc0e58d34813f1b44716409b8d9a3af2042c03b094100be09a8d990992316a016c14500060502013c4c710b9007e00f80270e55007e013801f013600bc4b7802d06ba0d7c4a383ed12b500b600f802f132a1c345de8e430dc226ac2e4898e804f009c016802f8dbe00ba016c0270e42007c4d5802d005f00bc5de402d810a1b84107825c804f1c8c27f85110cb600b400f8027092e1254300862b1c52269c4d4894712b61bbc1fc8bf6805b0f1411f401f805a144427f8661005a007c04f8213078a1caa04fc01f005a1094395402d803e0d7430a8711177a0e749118605013e10c431a401f805a007c042802f177a0854922402f805e13fc24885071c8a394a016c01f010a0854395401f8146009c00f802d02ae169c0a740a3805e144427f8491092a04e45a18b45177a196c3008593005e12445a18b45177a028a09cc491092a053409c83290b2504e609d8138829b13fc24884950a0e053438685931c8a009c042802f0922394c72185a51b1a1ca20a6c2550109026e017871109222f145e48bbc804f0e1428884ff04de009c04d826512f2053414681b4829b009c4bc85d7004e026c24884950b2625e44c085bd11c60534042821503ae07944b187271b920fcc046409b89fe141c2ab402789fe141c01385570136069c3bf8258834f18f4366849304d63a840d38e6f074a10347d9409b89fe141c013855704d6021404d8259177a095610b872a834f021438c82170e51009e28884ff04de13fc2838557004e09642d7826b177a09ac27f85070aae09647508493092e1254395872306da38a40d38b3504aa18ea12cc02f0922124c90f8be284ab02141a383cb005e)) (q (ReplayFast.packedGroup 6 0x1a426184c701b2123c6278c59186a2aec291824705de079c0148db705f20b2c113820f0eba31b43d1840d1bfe378415f81130c0217d438583d118861acc2d981bc848f131c06c84c3186a31642a484ab189e271c1b482d7008613046db82270eba1e4412382410bc317a474f45dd9bba067c03789d08bb347dc2d745cf818a130415b45579f7603121a3c19d199905061a39092818b03140ec8881028115467708c4e89b345445488744828339fc29180c511660502215c1c5133d0e460748dc485db0da41eb8495200a38844f683810d421a7c2db42398c92191c6f740c5818a0bb411c8de705d2036468981010a2a20c46a38d5906d235646a384d9151a4b2a11cc0c51bce031428a80c505d2148c17680d9020220c42158113020241940198881038220c400c82e91c6a149c247842d00ce08e407886f111b6360c1ce8ce684730404832803310620ba471a85230642152425581050722089c26c89db163e2a3411c89f0885b313c63082d109b20da454689d48857347c69882d107ae05944eb8d3d1c463782062c42b018a0bb4293848f085a014c217804f0aa23eec6a84551822640f40e091950de2155a216c42d1b8a03ec0748fbb1886336c8ca806703663592216c0531b8a10bc07d80e91cfe149c1378cf9059a05948ca8d0484df044c247806910e21d743c287c11f1246cc15e826f18c110ae21580c505da10b41d88049085e013c6b78d510a9a3bdc678454d891e01a45ac442f83ce2992215c42b081e0bb421683b11dee336a215c0c505da39fc089848f0282012407d9047085635dc8d98789101110ae11380430226424c402872f00be3772206c04320f9031606282ed01b210347dd8d28881b0bb406c840d1f76344a206c40d01b240f46e281e701d2333c8ca8cd7059a0592206c0d905da01a40d98fbb232a34f2062c42b05da10b406c80c50762344a062c0fb009203642919047018a0b24849880510063e1c1d88d3d1a621034668442d9cfe0502205c40b212510ae176842b0f6a03646db83b11a5110ae176842b0a4e10b421783470aa110be06c868b1cfe34a2216c0cb1cfe10b2215c0d91cfe30d2193cee118350bb6193825d85da40f40e0825c864f0c9c44081c105d209762918527091e0972193c327010212640a0442180d210aa193c19d064e03642108e351859108671a810101b230bc8328831080a424c00b8c330a9a201478b87a3255a30ea193c32701b210bc210819d1a1d108621080d9080a3bdc666442f987e10846184327864e3bdc21745cda2760902217c0d9085d0c9e19380d90b9a067466445cd81b215340cf85d721263e544028ccb0fc2011c24e85771e81153660d84218bae1082193c40509d20364193819f1b6e1d7c3f78a0f22a90c9e7b88c2c84ab3b1c8c8422f807624846db9191093e1d7c6ec86c30e921fbc40182552241050606c8527091e08bc7808baf0a9a0c9c03385cd028234a46b78d51009e00dc5ff45cd80ce2ebc780848f0b9a34a46b78d51009e00dc07845cd80ce2ebc78080e90032173401b85cf171a360c6a38d770bc215148028a87059a262471087451406022c198848713f1173e01b82270596009c1438b1f0e8e044c3c88bb51ab1173668f8d3d1a2634c416580270a8a26243a24327975e30d462c8c4f18c2074c0218369189e2ebc63082d71e02310c19390928a9b036433a842e87ef15fc1fb442f975e3c042a685cd146610ba2e6cc31009e2e1461f454d985e30f45c28c4c885f03a47808baf008e0b2c0ce8c3b185a30cc32585450bae0eea117c42f045e19d42a6422f984a33c41178ce68a9b067460d442f891e153421785cf085b10b42e68d968a9b123c2a6805d0b9f41fc32291070eb915362078ba7186110362a2898886eb0dd484e415f90f637d206cc31d03c622040af84c70986130420680d90a92465415b8c591b6e1d743d182f900a2078c06482c903d2130425581951cfe38ac4e38227001e16bc2d882bf188615a42d183d102ea2a220afc40d01b2078c2a6864b02be10f46ec8fe9212214240f68f1f1b6e101461f415f81b2199c02ed0930076201440183a70fc237643f5815f2322127c6f290450afa01722a6c40d01b246547e7842d085f103c62c442d8cce424c40183a71bb236dc6b7440d881a19e47e785c8881b078c70c909301d2103406c81e300a220143c287e1232a065486d8c1f008e12742bb8ac102a2307408891b303d2308a206c6792126036440387491f9e33c46128027232a339a204d041055a10b21dbd1b12495036606c831d8a4615320b2c1cd076d036602881e30cf2148c81e840901920b2406c8fd3063a0594217840d189d10be2178a33184910360528c1e863b123c62f8c6d185631541138db70986011c03481950eba1d7c39887e102223caa0b2cc4b085e308206cc05103c603241648409207a19e40ca8e7f02ca17a418e80d90bb2019c2638527091e083c01c8cf11e32127a18ec67903c640f40288409032a10346ba831d1b2d103626385cd0076173c24f8027124233b20b2c06700a2078c06482c9081240f433c819502ca03642068cf1041e35ba206c19500a2078c204903d0cf2173c20685d984b2338a206c067098e00ec0458281091e18d430a922f0fda1f84752849f022208dc39740d9898e0b2434580d90246339c206915881b3) (ReplayFast.packedGroup 6 0x11c11f849d0aee3dc426180190052175c849809d10062a546038c090fd61ff40ca8088847f130c5b54027898600a460c8027047e1d1c2ca87e123223dc42bb8c9109a706542d643a7874e00ca257c4c3033e2454550912a874f130c0238413100a1f84525849c8113151432585270b5a21342ca85d70112174438a8d44874b28cc019426580660b3c123c4c3232d022630a8623095e430c873403380520224123803319420ec4607803900ce131c29384e70c0618cc31e8615050246247c2808a8067091c04483a704ca02241d382470066139c01f80f30a4e12ac28f89430c06161426983a50c7a18cc13a86150dbe430c5ed85af0592165405b9267095d134e4a1857725a2180c28f80f30052131c5568aa31f2602d48198754874f0ec412342ad83a24af2123c0890066365c12392d518b1091e0448d6f0066365c0148cad0a4e123c8e185d7033e1d3c3a887fd20b220142a98669141e1742044c089048e214c15643a5874a2f3473742ad874e00cc044824716f631b41568d0509e6067c55e85b1263234f2156c52723e21d3c6ec80cb00d2296c067422589e6067c2d8912b0b2a15a425a86150c7618cc15685e90d9a391c6e785930e0e0894025872b05ca11dc47543cb8e0e1c921d3c089048e214c044824700660ec45bd8acd159600a44a1851f0c063e4c2c58585261e290481c4247811200cc1238d83074e313c1e58d1f09e61a2c55e8ce723ce3a8a1e5c68b0a4e2e221d3c527098e00d45eb4247811200cc1d3824709a6173c1e583cda5a2250c98c8c2e8797149c2638bd6848f1a2c12383b1183e3a8c968875d237630ba123c24710ae07449688cca874f139c2ae92d10c06131c0338d2521a61d4c3a490670c7902260448033074e00a41e58cc0874f02240198527091e1ac401485270ac6131c013860309ce1d143f58f29231102260148ca309ce00cc654868b074e31d42698c0d098e019c42a8803100e1fac3a491670b2a4b446428037139602221d3c02900d206cc26383b1181908fe293802701b33e148794033847e0e9c01980f301b233c41e68bab0c2d00ce06c823f074e0f3429386310a4e00a42a284f3241e2af45ce80330f72186405a463199ce18a68f886198e9e1d543fe87a90bae13cc0cf8628879b0f3462c8d6f006a131c29385d724090f3629383cd0c9618645bd91f10ea220143aa87a90e9e1ff416c8545224a006484984c1035721340d5462b8b2a273a0d5c5d7035630d40ca86298b5e16c42ca85770ba2170438a87030e4506ae2eb81aa8c33313c01a84c70a4e175c1678e68879b30945bd8ce6874f08fc1d383b109ce175c132803f0c964bac1d582c9209e206a132d2d10a4e312c68d84c704c90e9e1d8823f09ce175c1d391f10e9e1d5473087a9041b18fc1d541aba57e279c2bb87030b621cac1e6818f2186085c106905303550e9e2eb801909ce4b4430c83a7098e019c13790928c33149c53991a5098e30ba2e7c035007a4b44617423f81b200a42e78c7b19462b9c6568aeb0c2e08fc609461781de410415680948b9f00a427385cf01e631dc57080af0a8a192c4a1851f0c064c3c24884a70be317c47c845cf8762173a2f8c01d0a0d173e27385990032139c014864b1286147c301858b0b0a129c00e85070bae0eac40a8749004e2a542e4cd270d651666014864b0762175c60683ab098e2e422abc74f21a513fe0f68f3c81b3155c27f80d90bae0ec46b7803f1136086e27980690a4e376406782f300d2149c3f587fd0436165426f455789fe03641d8840f0982175c255819f1b7a1d3c40890d323e2347c02585af0b6215a42d18577073605c42e085c30e0607043958481206d13fe06c802909fe0ec465644ff81b2103c26085d7003201a4014852709560ec40cf85af0b6216542b485a30aee13fc40888131bb23d8c21644ff95d617042e1870303821cac39184810e3232d472381cd225a46c464c442d8fda207c10d432d9c2a00c210dc4b50ba218542cc40d98052036410d832d18b2312c301851f007e192c32d870325a22a8c2b0432d8436036400c840f09820cb41d343ab8a3e180c987889109450e9e5538c4f0a3e180c1c4c4ff12850cb610391f084370364014821b18250c8e7c8894281b3036433384c70646424c01a84c700d2149c24788051006201c1d387511bb204ec3a48b7d22050c8e01a84c700d2149c12e824684df201440387510e923a441968e8a84bb424c2eb88031cd2376419280ce848f00d42638527238a21541c488030646446206cc4c70cce00a406c80291bbe328c014821b8c9629ec97540d987563282062cefd093900a6014821b018a145401440c5818a00a406c82470722172206cc0c50052014c06c8527048e131c2618c59186a40f421781d904de310a123c25d005108ae0ec903c81fb03f411540c580523a5426085568053031426184c701b200a40808de71dc220c40808c3505d210b2014c0c50b9e00a430c80fb1062130c260861701b2091c2f8848f008601249078ddd19f2336c02f80f08c3300a42e784ab018a130c26380d90a92313c62c85c90a462ebc0748f01138e0b5c6218c35189e05941768c6c8c2f3bdc67345f181f63c040ec8cf919ce02540e98369235e26ea123cef719a100a62e780c5005212ac12345dd85f2089c1eb86ac848f13042ee40298032))) (q (q (ReplayFast.packedGroup 6 0x16c02e802718ca0b8c0148aeb0c9601a40138527091e11b42eb9093100637641318fe921223be427e850906aa3f540f68c990f3a1bcc6c881c10375091e02d805d004e00a4066cc6515d631942288c12814f175c2e0405b80b600a406684c7014e19d465640a78322029c066405b8322033402e802700b6194430584e71266129c2c2858b014e131c01480f315c21acc28184fd0e322a72053c4c7081d013602682a5033e13cc053822f80de083e279819f0bb22452066c191004e00a40668a4f181d033601386050892009c01485490956033420741918322131c0138029041e3efc33a8c7a841f06440138fbf00ba009c2a2827f098e083c849805d0c96449400c84c7004e1944014852710061fac8c490f30c2a16546a280152186436c64585ad0e323b4a107c4c7212600dc03384c7004e149c40188070fd61d248c48fab0115037e91580de832306440138029149e301a0c8c05d0a8a12ac01382350052149c2a480191f7e192c8928173019a2a4c5478c1318ae30448498425100a200c32487850fc21fac2568f710002000c60484b3236618546058d4503f23b140ab41398b6a3ffa02ec247027200a4640802703223b8460c84c71f7e01746604191848e04e40148c81004e08d4659820f1982130c0c8822f18310646014820f1982130c2d3875d0ebe1f843f78f7122aa32442ca81912255091e09c92d50052083c01385490956091c77080cd0b21091e01480270c0a149c2a484ab0b22130c18d89b318f632b4152868b1bfa1d8c4228470841f3efc013420d8036455a09cc029041a009c5808afd0c0a04e403384c7046a149c2478fbf198200ec868803b0fc2144425687c0841b4b5409cc0271bee009c0148605183200a4013847b181e12ac2a480cd22b2202c42287b70d16149c33b861508f6303c62b863518220a0417d82cd066903362609023063502960fc90f6804f00a4052813915ae2b6c10784c7004e0c84106803b048e033463a4247805204e40528add004e0c8402c900d061e32a2106c02902720294651820d1952139c2cc420d8cce00a409c80a5041e131c24790930aaa200a0a0c113038a050a09cc20f041a04e401c8067098e149c24784e9093e05046ec87eb02760d646f29091231208a40fa81f30db209c440288070f821d24339808b0dca0a241c94141898e10f209cc20d041e009c0528141048e139c26390930072019c26383210a4e123c40188071bb21fac09d83590e923794848918922d6022c244813914dd091e263802915d22b941944141898e0502106c20f041a131c01c85272126175c402880316da1f843f58254841b083c26380a5004e08342638029048e0c3e333802901ea12245288729017a315c6f592390d2607fc0118221043e038c0ca928303d508360148527091e31ec84985d7100a200c409876b09ce0832123c48901ea0c8402c9245201a330427385d71411083e05280270052083c7708c0c841f083c0528027061e130c0148247180e01a427490930bae08ec20284251ee2200c0b181ed181618fc6048dd91e7a379428486731fd23062123c029152a130c1908059201a164460c420f804e0294014848f041e3b841908059152a403460c8c130a3e180c12384a31f26042c408823e841f0294013832100b200a41238ee118262a5460386030a3e4b447d880691286129c60482c90b163e4c107801b003a4c3c60c85071f221be411f88db1022302c6ec9275246d091e2738ee11825031e4f98160814b009c05284c301420c84063802901ea122452892450e521bcc806871f08c6117c239869301c60d3410f82210046142421a819516b905861699142814b02940b08027064e00d42638527048e0b241b643279dc20f32123c4c7084a18fc7c14161814a009c1238160861f3b840134247848e02945c58b87004e149c7708c4f098e0dcc8494247814a2e2c5c3802706422bbc2a84161971a0c8402c851719ce131c80685911b0502ae17390fc814b02ac05282d3015600fc05b87550f52058401380691dc2250c9688577061e083c123430f89ce192c11fc5d7075505860558161014b131c16980a482c3009c05582d3047e00fc05b874f0ea20c84034848f1dc2089c3968dd92122058455c86671bca0bcc4028069091e04ec29380a30bae39848d1842d0c8e19242cb88490fa61da42c092be847f00fc05b87570e6e3b8479c8c6c815702ac11f92e900ce131c29392aa84cb019c955423f8156009c27386030a3e129c00b823f1e2e098634980bc848f4afc61d423f928615dc96892bf064d02ae01382d3091e02ac770832100b200fc6128abb201a31b41699277016d02ae26380aa8437376473540a5807e48f2044c5cb22a900ce18783a32019009e0148033004e022465080a518ee00a402384af04c2303a052c033004e022401484c3014a19d460740a596fe06746434089804e00cc04480a519c62d7c0ea821398ae013a052c02701122de45be803309863e7468d8b7f18962f44849408980660b4c12340278066130c0148265004e022433a8c0c811300a40448ca9014a31d426190930bae086c40140a580522b7456c8616811300a434580a518ea03bc2618512804f00cc13283a5074e130c0148549004e032c087808909d2101411d8f71181607b4604809d83ae3b02044c4c30a4e084a013c0270986) (ReplayFast.packedGroup 6 0x30e40338035012234ec28f92eb0c064c3c1648491016e1d4c3a48fbf1a4629b404ac4c1094e17c42514091806a009c6968667098a3fd46c59015174644a46f9874f050a15f43f58b1d236901160138b5516a2185a012c025004e024404a816b008a04b473f8d94825b05ac0229195087a010c0348533004e123c438887b0ebe39fc6358089850e021e6e68086808b4654013857f008a05cc6b9813518ba3dc411387df0fd23edc6ec87eb0e9a4244044812d099505ce32580271cce15fc29188130fc2159c2f48a350cbe1c0c17785c703a602320b5d195004e34b46918c3902e605ac69d4173898a21f204ac0271962009c60b8c8f15ee2bec04a8cbf0a3e180c2738388812b00dc299864b004e15fc21a84c5194e3dc413786050fbe13f432d83590e06461a048c025004e0ec4048919500920254489842f011a05cc6b1854d1b0105ce0138049085e0234489919500d2123c02281731ae603c46aa41738afe0124013817300d214cc32588710eba204c3f085c70772159a0b9c1c114ca2882094c57f1bc237fc38185e914bd0256024919500d214cc0138d2d1a46244c68b842f011a08f41b64091804a009c647809111b63272048c027004a32c40488095191d02260448202812b009c65383b1197e011457b8cb115f601a4299848f10e20be416582270eba1cbc3d187e102220afc2b383d10bd202542b280c598ae0bc204ac1bf037a2c1410481fb1dae0252048c027191e0ec465f80690a66181415288710eba1f840488f70804b009c0b98025018a04a4212826308a2148c013843d1cfe358c5d780e905da0232131c425004e098c67a8ceb086a30a2131c523004e2ebc074808d04c6117c21a84c50b71117e013808d05da311a131cc5304c6352a212c64b004e34b466a8c391a2e15142128e7f1a7510960138d23050e019c29184c51bea09543a285e90cbe08f4177808d01d22622094c0c5004a05cc325802718fe2bec6588af7191e329c60b80af0a8a10d465f851f261e40bc24889430d4e3e42062c02502e6009c1d880c5084a148c22f81291a05117e02485230afe0114825842f038202342168ceb19be0da4089814317a646ca216c523025304a424a4425804e31fc57d8af70c2d03163258cd5191e02bc2a285230252122a012c173004e109421680251e0233d46758c29008639fc681857f098a0312228ce7f1a0510f60138e7f1b010096058864b004e31fc6588ca7182e1514012902f197e10d626290731be910b60138cd51e02323a212c027014a244c63f43f381ce0fca0b9c027232a31fc0b98c17004e465464784251f7e32fa212c03700ce18142628f710fbe1fa43f5874d08273f9c0454173804e465457d8af702e5103e01a80a2881b089c15d90d7048110166eb92f51f1102ae0218069004e123c08980f1081a02343ae87ff01550ffe6ec8fe92122142427f43cd8a4642d21d3c1cd074b0f5c1c9c1f107fd0dde0f3888086e7078c81e436d8bba21c21aac49701190cd667590ab0bd22102194c7031ba50c9e354869f0b250c3e2db85e50ae600c215ac121023e16da158c88711720cc445042718162047c018426f9fd23f22100c2010d09098e2628b8482531514057806d0cca3a5c0248b1b062206dc0fe85e5006215cc094425f859a365212ac03b10c6127a11ec2cb1a4508a61668c7880531e143a881cb0f82437c05c82b5000606c2013c0271f7e00a20b1c1cb195501de0ea8c3280b70b3c11e402984be00a403b805b04c607440ea8163098e149c0348bc71786175c849917b100637a44034163805200d4034848f16be08a409d85d702c5016e02d807704aa09c462c8027258e424c02d8255004e00a4137880510061d446ec80b91bca0ac47304271804e00a402d82550af609be0ea81cb03a23184621829d18690956065802925f6149c01484c316be09c40ea8f9d00b609541878e33009d08a626180290fbe200c8c785bb0451098e131802880ef09bc014832900ee0cd41aa81d503a233e41938cd086ab131c01480270a4e3c6c3a7829f0c0a4b12137c32900ee016c1378c24865300a4020848f0652019c2eb822902c61ce4406432986520cd401481d509863e7402d8c1b061e308a19ac07704df11ec01341aba2de43b203bc3350052097c0d5885100b6009c2938549095607440ea81cb18c2013c67c8bc51a62271c6ac8067006a015c09c8fff0bae424c2d98e6904de18140ca82c9238a184c1408076835700a4131833504be016c0148c2518b2318416d80b90e9e1d543a887fd0f52201402d85270052316416d8abb156e424c26091a30d1631b432581aa866b0ca412f80290986149c0ea8271059e013a194c02921da1d444028412864f10fc013430f8052010426181c100b6009c29381cb04e20b2454187e90e9a17fc655829d832a2aba0b1c0670052130c0b186d91b7509c658c912884c7131c8b78f1a84bf11a40134255859e30c2123c37703ca44720c8c1d5009d0336167825e80bb073c2bd405b949e009a014c02700b60b8c02e864b0052033401d84c3032213a424f85e91faa284454e874522420a0411dc48920160d22014c05b004e00a4083c2e3020e0a7485e40298322033426184e900ba192c014823b080a424c7b881ed1816200c6048fe90a123cf2066c029004e017402d8247098e0332123c191048e)) (q (ReplayFast.packedGroup 6 0x7a40468051091e12ac33c81e3059a01fc0228cdf164a2ca46758d03185214bc0e680471bea089c1eb8067050e13143f387470e8a486c2f685eb0f221cbc28882f705ea090408c81170d360d9c3e3407f832a047c08a814f07360e641e3807f04e208cc13c8634808b009c046804502e707340348533074905860188089004a4b440138cbf194e305c01c84c5196237d43a387e1093a15dc3a287eb0a5e43cc0afc59509a502260448027004a00c418e8cb08113009418e8031004a0224255813598ae047c0cc804b03ae184c2c384f3025b40dc1cd88cc8237192c245830f0dee1bec1a9865a8113009c57b8afb081231fc64e8ca7044e0b2c6db82f90eba1e8c04482be808b009c0228d6281b700e4043404580d2009c623815f1a9500c60188027008a199c62e80db1b2a00940968d7305a60e14262803500ce123c8a18ba30ea60a243a487e31cc617e411b873102b6046c474412d80ae04ac2628067004e065406f808d03aa43b414a814b0e9e1d4c2bb8dd70fd61d243098edf1cc635541df91ed0306046e3bb88350e2e395a06dc6031d02009206ac3d7211501be1039014808b036c012806f25a2009c0ca811b01aa009403780db0cce4b440ca80450237009c09a8d811a0603cc1aa40db804a01bc96880270c9615140ca811b18d604d46c0803501e6023480a874f0fd6036c1798313143a358c0fc81d71e3e148436b40db80ce06542a286850c2a14bc06d91888237009c333811b008a2b0a08dc041032a009c325812d18a64054302874f01e6375c3f5816105e60c4c08d4161811a19440ca8545224a1a1c3428ec50c2a02442978c47236620bc08880090b1212d435985951ce504b63338045898a019c02082cf202a44a45d18df30e9e15f414280448237314c30282cf202a1d3c079808d03aa478462381391d5a0242079c2eb048e00ac133406f80de47c43a78dd925a2009c0798db71a0503ce0138ff501ab38cc614406f804e4b448f887530e921d3c3ab87370f2a0b6401f812b091e01bc6358067050e092411390ab0e5a0904362815b076a060c3bb877d0ef2209471885ef0a1a1a5c2ed91d5023501be079805f004e3fd40ca864b0a8a4494968806f23e21d3c3f582d901aa1a1430a852f0966036e25a84c114c1035603a801700461514057831301aa036c09e819303ca075c0468989188d03ce7fa8545004e47c43a78dd71cc203cc17982bb01ca40440f68f31188d03ce8f88227004e3fd43ab873705b20afc1e880910112311a048c1f902ad02261eb812c80df2f8c7fa8ac28063009c01884ab00de01346b9406f804e0ec40188d95046a0584018806f004a12ac3a7822f004e33d46ec909103da01a41d88d950082012c3258b0d0532028c0798d5480df009c0188025088e35cc1698088806300c403784ab041d00c6012803101220ec401391cb19d638cc6c04031804a02440184115823e075c81b40f39e7a09c42848279040100c6255822f23e21d3c6ec8db7004e0b641d88d030eae1e5401f82350166192c5868281053242ac2f680f3006213f419a4031807e47c43ab879505b2089c120874f1cc237646db802703321edc11a804b0c96080484f861504f209c466f81cb0a5e1fac6eb804b0102009c08a82bb036206bc0888009006212d43de85cb12a90456095833323c20ecc046836f03ca1eec5918a1a81e70c5422a80c588c61ca2048c025009602bc03684930c96151489284088113089c11a804b015e01b43258545224a13cc586882d0502373c2f480890d0a427c072827908ca0cb2044c06d105a012c057849320a604742754087850e21c443d80870ebd01163f58a6a804b00943258027008a022406281d121a61d543d48091008a009404480c503a215ea062c0271a5a34ec97583b1059230e41038e90811301140348533004a199c013848f095612640358041011203cc5dd8bb91a5a07448698f9d031215fc69a874f0eaa1d6401785e91bb21fac3d48de5080a35540589235022a171c88585db0dda1c0c35e87ab0b96207432e84b5106e0b240d48224811300947198045804a192c013804503a2434c3aa87a901120314048c16b1b2902260228091018a022401290d30eaa1ea43a7803d03a2009c325816b1bae123c6358d6300ce044c7c4872d057a3982044c0c50122009402290d30eaa1ea40e8864b004e02240b58d028113009486987550f520744325817302d6434c3a98749007a009c2478c6b00ce02220b9c0b102e6130486987550f520744325816b004e04d43258545224a434c3aa87a90eb21d3c0e8866717c6360413f8e61022a191c32482030b8e1c0c32e884d0c7a430c75485af04a6092c172420397c22f9409a85810e8220ac423885f0be61ae43468a7482e7434c01e8027026a1d4c3a4874f0fd605cc6c08c530a5e09920b9c0271f7e31ac033841282d74c3c38192e50b8d04d630286031b01031604880c5008904b662b808c818b00940c485e91f3a1314260857f00d6434c3aa87a90eb21d3c0e88027018a08d42e387030e5618f4243863304ea0aba062cac50afe398408a87ab0b8d0246012804521a61d3c6eb8027076202446818545014a358c7bc81ed1d25024601280451f3a16fc0c485e90afe434c3aa87a903a202cc2e38703018a1972022c0250c96009c5aa8b511a5a33540578545008a) (q (ReplayFast.packedGroup 6 0x39a405b84c10eaa1ea41d5411b85924baa036cc7d195e30540368cbd01ce326c077c1f10bae2a92073caf115da068c054c4c9091a00e403085d721262a944028807026207cc0fa87e10e92464424f91210af20a241418237216101b663e80610a5a192c0368c9b1f060b9c1d38cb6814b07341c9406d95e6006408c4049803e04d4054806d0a460fcc0248b1b1be2039c16482ef011a02943048d84814b19941798f7f03da070407380490c120fe46b3406da0c202a400f8d85026a330c00f803f1dc2366416c8bf517e201b42a280ef014a3a4c8208e131ace07b417981cb10b2287405d8d3f011a1d3c0f28dd71dea065a054d061015103860018a528153007c09a80a900322e4c30b40a9803204d40548665062210b40738545211201241f9852300da02bc32591250236062a054d0610326006409a8ee1003e05d40cc819b23e21d4440285451d2603bc07090050032192c892818d190602a426090928337151474981ed1dc2354c5d98859081234aa0ccc01f026a006457986168327029409a4183801234d20bbc2d910d905d616982cb195d05ce024828e82e305c46b882cd1af105c616882cb009d04d609a816b91aa08bc6ee41619a02364c6cf84271ac104d6830813482ab159c40b84168277072c8bb90ee82730b4c67282db19c504d600f8ee1076204d46d58c57003e330c04681d51b0a366416c91430eaa1ea448a8577147a171c2f484d6826b007c77083b1026a04e4020813b1ae233a42968619202904ee00f83b11dc204ea018c369039e00c209dc13502720b4c8a185290c3104e66808d7f1b2614b4314413598fa32bc62b8ca5196e04e409a8c9b039a175c74c88111496170a09cccb7191a074c65e857f05ae067c27980470bae170c40c8815122a16bc3ca87710ad201a47b7843082434afc69541078a8a03848028a7d1d7e3f4453c40d5833e3992055c8051026029a045ce0907b9022627e850919fa196a034c57f06d200c66f18142805315a42c9401f80524654018801f005238d41908059073a009c6148067051a02246814031804e01a40148523003e0a3471a8101110242d40ec8031011236046b180ab1a75022600f80290202148c1748dff0bd2131412a8281217900c60138c53188e02ac61c4029803e009c01480310112402463f40898c9600a400f82e30c0a3f5414f802718ca00c465f8107182e131411d8a9c8063007c0148c65004e40240188a4f01a900c600f80290112181414f82e3230615942198b5318ca38e40184089811200a400f82e318ca009c302918300ca0a7c75b92292012035458a8b0d20ad0226014801f05c63194302918300ca0a7c7708565245229fc018844d03ae0d3c1bf8209072e42b2018c069004e00c46b1840f18d500c603480cb004e010405180888053315c00f832100b2009c014803115f6329c04581198c964c3c30184e7008a07dc0fd926a8117009c65f80270c96007c190805901be31fc0238ee1182e046411384c500d214cc023802715ea2be40d1808d091e074c64783ff0e8a1f7c731808b093e127414085e90bd61b0c2bc86350c2a41143f6872f0a22056c3a14119804e192c00f832100b2037c63f8ee1182e13140348afb02321d143ef808b093e3dc414085e9191e047c0eb8a510c6a1c343838cfd0c3a401a08cc4c50a66009c1ff83592492323a06acd03055630a2018c031004e023400f832100b2192c06f8ceb03aa45243aa87a902d6340c05084c5246500c60148027011a00c490a81d50172192c00f930f064201643a78dd9212237940f682f307460116301851f1286139c253801b003a141c3648f910df248da018c027003e02340ea92150642009c02287570e9e1d443ca87d11bb242446f28ee10062314c5cc8b951f523602018c069091e00fc09d832101aa2f9401840d59dc201a4247803f0276032c19080a1098a2b14018c1f31cc20bfc15d840d14a20d9c3818e1f082100a6013808d005232746a581d523861d543d4801f06420164013864b01be02240b58d62805300c400f832100b2192c33380df004e0234014817318fd00a60958027011a485406a81c90642009c2478ceb164a2ca42978029238600fc1eb8a1d0e8e1d5c3a782f30f2a1f446eb876b035e46cc3238649089e07bc0048119081a3cec1b5836718521fec3d6873d0506060c12440d583920352018c01f06420164325803101bf1514892900c808b450c05d803f1b0100c6013808d008a009c046848f00d200c4013808d0392485406ac4211d32000c7ee4089814213147708c46808b31fc90a8c7f01aa3352018cca716b2323a00fc045232a007a012c1cd1939007e02286510062009c0448c17004a015c57b8afb0c964b3c0ca8cbf098a00ec00f811f0c2616242bb85870d66127409c87df07fe31fa00fc02700620094022819501be02340448c170c0a1944033852f15ee32c457d84ab0c9632740e683d7072631fc13f82cd02c21404090884d1c42007c2c786b30e0e0cea00fc27f015e065402b85ad06ea168c0ba817102ee0b9475f8155003e093410a8a4282432bdc57d8587024215d40cd859d109a0eba0b0c545015e0654325865b092a12442db85870ade16b2044ca4f008b14bc0138089008a3174033802502c207a40468051095619e40f18cf500fe0e9c6aa4045804a058404492d1004e) (ReplayFast.packedGroup 6 0xe432580ff022e36ac30180450982007c661808d03aa04646b383d725363e245f98bef1cd6132a08cc01f17ea2fc408c4117803e31bc68380ff05120b744f282271fb60bfc18087570e6e1e540ea806100722fcc5f7848d01420f6c0a58189147a34fc2be8579032a04d40eb8d6707ae045c11c82c4829713042f040ff844e27943a987490eae1e5416e80610072007c85782411d1617a41b484c11a7e03fc6d5851f206103fe01c89e50eae1e5416e822704820da41b380610ea61d241248fdb05fe0c040ea801f17e62fbc24683db02b638ba06fc07d0016007c5fa8bf1201901f67fc85410c96188400a8bd500fa037c0058af70a82192c0c340df9ff203fc005804901be15043258f6480fb0c5403e907a81bf2f541798a45026e130406f8c6b09ca340a09bc32100b215043258621002a4494153911f1aba36e4500847881ff002c04685410c9618845ea82f3148a01247fc80ff021e27943a78dd902ea04dc140828718d6075490985e92532052a0c5c5410c96449430085f50cae2b246d2413785ba04da0bacc5d051633d209bc2f1040209cc4e440ff8016023416e85410c4235145ea80491d8a03fc26d863a81ff0aa41a08339067e2a34031c9d513ae0fb44ec405f80f24042022c51f0cb613c4251400b8092007c005806318a203fc024800b00c6303400f8c51008a312c2a085290bae05d460f919d09822f54310907b1ed60bcc6a2805f0b2a1c544469140808b011407fca45189d01162a08c0d154e00645428c1f031a175c6da8c2f0a52010432591531cd2201440182c90ea21f8402290df093e07b461e80b78bd2159479e40638016007c0318ca5016e31d409b818b1942175c01d84c9124203bc8b591911ee2324c0bd8577190a03fc3094137826e062e5228ca2826f175c296803b099203bc552915b22d6324c0f6880502f61f847b88c8503ae064a05bc00b00c6007c5a7406d8a5a018401a85d709923e748ad825d22f6200c10d91c680c701b405b80350016007c32581371afe175c03192d103a2348209bc01f1ae2041e01a84c9234101b6005801f016e2e4c01a801900da33a403092e71afe028c08c8d48816f002c0838ff90bae14a42a08bd5148a18841798ce71a8a02dc0d24107806a002c2648f9d0a52175c8498e69100a200c16487510fc2376478d878d2322127c0e081d50aee17a40ba8bd505e619742b281a519963364672819521ea077a06fca850141031e62182f3143a3182005c18b026e031c005804901be065c2968541020d065e2a08c210c4247c46a2874f0e2a1ff426d8f6b0b2a14a43fb4193891208720c6c4c1242d062e063800b0a82175c5ea862105e6351438a852905a604c4748874f09821ff491f8f6a830f449452641758bae14a403c85410c4246ac6a284bf09821c542ca8e4d0a9d04c601f822705a63a4473481310ead031e06381379ff2002a098c4f71ef9031e0058131148a031c3108a47071504c6024800b0a82301c296810797aa18841798d450e2a41ec26d805f1ed6175c8a085951119037e00580958a82192c89280191e2a188426d809480e341ec03d8070818f31ec030852d0a82192c2eb8f150c420bcc6a280cf016f1c543b08dd91042200c2e890930b2a13047b54095861a447c038cdb907a901162968dd90ffa1754898400b80160114024806d00e2031c005804500da00fc00f864b0bae025426080b723e20b643aa87a9047e151432591250bae006462b8d9f03aa15847fe87030aee1cac7bd85b1042e041a05bcd9300c64b440e88d2a812b175c294920680e3007c05b8c5a80c701c4987400b808a01b4024801f182a32bc143803915e22bb429485d7012a32f424684c90716456c2f685eb100a201c3c887e10e924644536808f0af2002c0318175048214443fd873d030d0256024801f182a32bc1438af30a8a02bc00c864b0a3e4c3c3018703092202542eb9093100a201c40987490b820f740478577026e28e4646406d8c96006406f40458092007c036804523e21d444028049003e02dc3b7801f009202dc32591f10ea220143aa87a921261304098823f1a0104c63cb91f0823721e43a740b7a3e21d4440282d9016e04c42eb90931b6a130408d8c368263075462b8c628237175c7fe80e78aee3dea05bd1f10ea220143aa87a90c9631a484984c1047d011663e8c15008a326c05b80ef197902de0228c9b0c9602da022c0e7008a32f205bcf0701321d742608813047d0116325930f0a5a2bcc00c8099098208fc40890750089026604c8a5680db012400f806d016e007c08d8529007e175c09884c922b602847348807149233ca08dc01f007e046c26081310bae192c0c5878d03961d3c3aa8e990f520eac680418b9ac23e0c9878efb05921c0c4f38d148263311459f8c268237175c29490931cd22014164875121be4bac6b040b7823601ac0d1801f016e316c6798bb1015102de05082d3007e02dc3aa87a90ea61f8c3ab8795003e175c6da84c9186e075c0ca813118c60b9c11381350942444c05341358aee126c826815282630754329411b803e00fc32585290262364c2eb811a826314a400f803f0032192c2eb81311a022f7c63482d3016e1d3c6ec83d91e0607b417981351a72055c79e87010a1214042d986871c8e1c4c762413594aa279a098c5d70a5200fc325811b8236))))) (q (q (q (ReplayFast.packedGroup 6 0x15043108015025201241ae83a100ca1cd2024c5410c96188400a8d45224a18145ea85fd0e42402c02482a304d216846b641298c96002c3028b070a8218847fc82010526484a034c9c500d1045e6ae908f075d026604c8117080e0fec4fc411793ae0fc44ec4099937a26e41f789be808f011c0464087841a389c0df80bf0dfa114c04340638132018a07fc1d51959035e2b7856b0b59030e02b80b1023e19c492540ad8dc20e0a055c3cb1e861c9204cc09907ea27ba04cc9ed080227e2043ca1f0d0d01ee03d8f9e80d3353c18a868680931cac38c8f42804b0094046404783aa074c647402583aa0092022c30d0e3a427a005c00b0f5e007c02280470156341c0468d8505a202646cc82f90092003c6b34049808a011c00f800b009231bc6838d8510fa130415b8dab091a018401c8537010e01a469f40998156011c0468045003e002c29182e9051a026406b8dab1a7e074c09440ab808e0234022801f009231bc6c2803917e2002c1ce8d9905a20a1c11381171ace0f5c0558d3f06d217347c440ab8cf2002a04cc045008e007c6b3804918de341c030808d1b0a0b448318b591a7e0f34005404580161ebc00585410c42192c00a9125013215043258621002a01141d0873481330c8402c8070812b018429b91210eb6033a047c2cd084d011e00587af008e002c024801f012a314404c8ce9011e35c4030852d1532175c849915b09820adc6bf408f851a023c2648d7e813300641ce81710a8a35e432585d71e02352473f8d7f01d2132401d83ba811f148c1748de10e06175c84988051026432c440407f8e023ab2022c045018604ba022c0ad0a46369403c804501fd011e00587af026a0254047801f0092002c3258047013231a2023c01f0092309c0058c630296316c16b85d705f2003c62280470bd202ac61b806980a2077403f404798c60b5c17c800f188a089c02385d70c9628d43818155230e029c2608819102220543ca87371bb21dc415f913107a207b4544863d186e0a040e9806882ab15dc2bf83c9186d052e2eb8c630a460ba46ff85e9051a31a405583cd186d02ae0e98154811f04d404a800b003e052c0ad800b0c96023c04cc603056e4c3c78584c10e0615dc0559092811f007c29480390016148c325808f00c2175c0ac8287013213240ba82d71bfe02dc30083811a720da452c41758592089c17c8b9e82b32ec45d680a91b25023e01c8d0119e613241c5828705ae424c2f48805100e28d440987910fc21d243818f712322023c11383dd19a615dc0bd81590481056e005852305d237fc6f086c7003e025409a814b02b60a3471190b502020e0416889d713aa0d5c1b48cd31a722d2c054415b8686002a0a5ccfb179e2f2c0548e7f1b3d02a607780a8826b04d473f800a826f13044c34135803e02540058523092a012408b83e7026a318c62285d707ae03a44ff41358c96007c00580950a8a148c24a8019073a05c408b8049026e0a1c09a9125015a03a433c8a87029628d42f48bb71ac20bb469c414b892216dc2b7856b034216b209ac523015a367c6ad84c9176e175c84985e91f2a201451a8d3310261c0c02885c5038204d209bcd93009e354c0178b850cf234aa08bcf010015032602781d31861030e05685231b4a16cc2da85410c96449472380c2817f3b1490e8eac808b02b42918da50b6616d43cf864b1c8e159451a80ad0a463694022864b017d02de02881e30191020e3ca87710105025608b80b7012a002c097c0ad0a4636942a0864b025d04d624885b7056a1c342b58f56825f2f5431080ff04f6080208cc4cf22c1045e00580ad0a46369405b807901ff15043108d45097e1bec5b140df83b2371a06bc05103ba032205bc5410c96449400580ad0a4636942d985b5003202dc723865e816f002c0568019031602dc00585410c96449405685231b4a025400c80c3946a030c3868ac88187150431385e70462080205bc00b015a148c6d280190c96011405b80bf8caa1c342a091251592213431385e70ff21a14015801d0372035c06140b7801602b43258019031628d2022c0bf036e39ea005c00b008a329c0248c53016e35cc01a80df19d6018480a853713f502de07f80450016192c05b877b1b0102de07f800b008a007c6c280b7098204da05bc0450016045c675804918a603fc1738ca7006a2e6c159832f023207040e58d4b08fa047c9168537016e0a041a482f306123c0c3ae87e1093e463c2f485770aca19740de841d1e1a054a05bc06122a209540f680b68233002c02280ff252a329a08bc0450016007c5428d8481ff01140058ca7011a07540248c53006a02d43a78dd9003e361406f8fad19d5037e0058045003e36fa03ec2d9044e0be47ed404598ae01f4005801f198602340ea804918de01146cc82d91d221d543d4828705e242bc97585e91b56197438180df0936171a06fc03905b23a443ab8795050e089c12083691a7e0d943a987e30e921d3c6eb8a6d2136463c004817b0aee46cc0a981d71acd011600f800b00fa330c0248c6f17e62fbc06f8d07008a0b9c9758dab091a0fac0308039044e0b4c74887570e9e1d4c7ed87950e5a1d24179830105fe03fc140926281ff0b4c1138039215e0904124812f076a056c39d4045803e330c6378d07011a27943aa87a90ea61d243a78dd71bb21d5c39b81d505ba) (ReplayFast.packedGroup 6 0x14ac05f40e58c8a19ea05fc0f515a239ec62181ed0396437c3228f2080c74984867400f8332065c0078057033e0b8c072400f80c602fc6128c6100ae03841718489053e18141a48565045a0bcc18f84611e7a310c16a800e817f009c03180bf18d103862a4800a817f318407a8ad11cf602fc62181ed05aa0382031c05700c600d42a4800b160e368c381810880c70a7c33382e300c5065e0cb8027034632f20cbc19908f6009c0d38197034631a20cbc197004e3c6c3a78dd903463f5c68041a7804e15240d181a5801636b20d1c4db2041066e219819a833f009c7d78cbc83370b7c8c641998e222c1a0c1ccfb1a1233740258cd2812b175c04a41778226418c378409994b6026207dcce119ae2e1467f40d581f60352039cf430cb5000e0e58a530006060a025c113218900ae6738d8300530bf429c8645059e0814707875d02ed006e1d8801b09ba01cc0cf800b1a3a16bc0a485b118ae2c542cd802924fa20b42c7802b06c60e7c0258fb280570a6476b8e870056391c814419783aa23da025c04b1d3a085481b41939a563fdc6a94129822610aa00dc00b003600a60cf84f30b6200a434f86c9004305c498a401b8096006c09480210f95034e3b280d28037067c005801b042a13cc2d785b1009b3ecc2b481b48037012c0cf800b09e601342d88c5702de006c2c7848706fa390206ac1e701a906360ca81e50445062e36f84bc830f1e7c5ef418180762aca0a2c4f5028905e67dc90b90e6505de0008dfc82eb15dc21c412d83020f0c3c083c0803706547bd85af0b0e006c09641718e5611643914129833e13cc48a912b24a615a4094416f8e523ecc232821c826b166c09a41679a82047c6b44161a2c24774775415b961e0eda0acc39b034223320aacf910b6100ae38d8728803700ac00d4135890204d20a4c4db031e167c2d741479d0e1cac3948fb3034e4b62097ce87025d04d6384872a825f1c0c39541278c9a193c19141259b0e369c1b48d40810700e40414117a1d63242078c12f0d3232ea072c29f00c5035e3cf8bfc818f2dbc40840bf81ea3b8456880c7219d02b60138d9281070da416880f107ae0714758878b01061e1a04cc31913d5025601f8176811701841ad40898d4a3a42043c5391bb221ac91a40758a72089c322830305a23d42036cdd90ed619ac78140298b6200a426f40698082496a031c6050845012626d80ad022d01161408094803f13f4512400b8092007c0ba80630e0e192c0228545224a002c328870d0d6601a44e2827f090e01b474340638c96002c302912d2306012400f8175008a40248ca85a5026a151403489c508ce02bc8928fbf04fe121c74381551cf201d410a821701ca46c41798723201619fc140824b04a6018c31982e5023a13042d6861b02b615dc09083330f661ec43a880b923c2326a034c049003e05d4395870d0c9601142a291250016194438386b30c0a169405f884d201209fc8ca872900d2196424a90c301ad01a609a827f00d20a8c134806d9cf201d409290c302b101a613f854514fe3adc80580e51e3a07f477f8b39145e28a45118a27145a28ac221832b08dd018e057826900ea1212022c099008a002c8ca860500c6021c2d28049003e04d4381808b0c961064390806902ea051c38686510e0e1acc044806d22861d543d48127052605c40a485c6824f192c005860500c6011404385a508321c840348049003e05d40a3870d0ca21c1c3598089232a18d496e862309820582044c509024e06fc105808882c304d40b081498aee05220aac545150101de0e88076825f0fac136401b803604ba04fc48d05c1021e00586050892018c32580450016460c302865b09fa007c0248175138a449428280870526092c129826904020b940b3862f0b5d021e0059195008a043c00f804902ea1814031846b2306192c32d850109fa01a47628505059218f431a84c10c46027c35081550aee161c0b08e2d010e082c2b6415580161814031864b0cb613f431a8623224a007c024817502933a1c0c78154813f01a431a86230c7a130438c8ec5224a0b2432886b306f205242bb809f041a0584043820b037905860b0912900d90526369825b049e052409485ac808b018c005860505c63f54022800b00ca181414f82c705c62c1c71e8057045a45349148651003e01240ba87070d663c342c381558b3a16b20a3c3ad0325018e03180999f7e002a031c00b149e018a036c13500d9022e6d58cbd1b3e052c04580b880db32dc63e8155195d018e0c3800b232a05e4087801f009205d4036872b031604d40c6829303261ca438e826900c609441258253112e059c0b7406380c60264445824d04ae051c0b7c16f0441064e1d483150745063600f8049030e002c8ca8179031604d439587070e1a043c328860502ea192c16386350d66188c0c686590e521c74805867d2186035c245833d11420ac445e892908dd06364eb89c913b227844ef89e308860cc4237418b830e0512036ccb7179e2f2c046806d19f5061e234800a82f3002c171829f06921814805872882e305c40ea81cd193505d600c8bf082e332dc0e58d5a82b732dc6cf8f9d1a6505662ce817882ab109c64d414b83aa32f2090cd99024232ba09ac135009e0b3c65b4135859a0b54657412f8ae204a2036cd9f009e01b4631412985ca168a024c00b0c96)) (q (ReplayFast.packedGroup 6 0x39603087470eba44849439140815b396c6b740aba5661dd203dc039006e347a038c6931f6501b6370818a80c7180c4ab84cf0a3e349c31986df0c3e3e4202acdeb0e2210ea00ac71114e1003e007801518b2018c02a802707a6316a031c00f002a31640138c5b21d6009c62d8c0f00e230c200ac015001e02b400780151cfe147c7e980270a924b940904015802a3fe4031401580c60054007807b00d9022e22a8463015501ee6cb852b1e0235445d78391009e06646b7406d802a003c03185d7195a00d46cb852b175601640368d510396437c2b0874f0e061ff459e8625030e0524743406d8bae32b401a8d970a56150c03c8bab00b240440368d29256e074486984c10ac21d3c13b91610e061ff413e859f1d0e061a036c54300f2404417981f90bae32b45d58059032a024408f807b08b6030c6b78317026209f4072406381c200540078d9700da003c67880ff1a52022c0318d50811707640308213207a022a07fc00f19e20184028842f009e33c41b9808b86b635ba036c015001e33c42a4810f195a14b42eb808b1a52434c8d2874f115e01b2045ccad00c200d40518d510a5a06540eb809d03da34d407f8e65009d0056045801481e31ed47834015801e299c0708549021e147c87589571fda15dc00a92bf1a5e333405cce5b1a35005618c8c7719662aa418186450eba224c883400f801e0054078811710ca009c05c413d94aa171205cc0e1182a045c27c8c710172311406e92bb18c5049663180dd8396037205cd2bb182a318c0ea8c7101ea07e416a80b90eae1cdc04d826b18a1045e6f385490016045a08cc02718e1045e27c802718e2305461385d7004e147c301803f0e9e200c8699153186e130481840039816000c60840f1824a003a06ec64505aa0f5c831880081af2d0409e40afa346200c01fcdd9060622c4085400383323032000d17103e21d3c4088003016a0f7400083fd07250056007803f0029022e02c84cf04ee150c3cf80af0a3e187c4ab81271f221244987403f824a022c01f40a788fa03d40fc905d060e430c34980232459026e3228f6d249e0bcc1e880dd01c6008c941408b8cce139c28f860302ee129a01fc03f004e39fc7df92bb18fa32940458cb6807f01642738027006a4b440538cd3007e0184810835b1a4100fe5a692b91a650056007803f002901c64b592be807f0164019803f00e2379c07a8e7b03da2b4464f81170bae14a44138595023101c601f80271bce331201fc47b01ea01c401f80790a8639ec26884b903da165404d874f0ffa14a42eb85d281371e3474882d31a9900fe01380d7007d01c601380d715a200fe0138d8705a63a443a888050eaa1ea484984c100e100ce02c8032802b003c6f38015007e2cb404d40a783a2194a04dc02700b2026c6628387195200e40138cc521d63244654851f1606255c30192bb01e2049c32d857719761c0c1138369014e20643ca905f2581026e7df809b024b016409240f1a57603c2092c4cf12ae180c2c585850912294438392452051026e0138d8717f62ff402c894325a2049c7d892b90aee350498782c9024a369c0e890d3044e1c0c4db87571fb605fc0be87d105fe499201fc0590912491427387290e3a1c6401f85f70136063c8618db90c4618da01fc4890e521c6438e84e7248a49ac319818f0c3a055200ac00f1bce005464080350ca607040e581d119c23a2466b4015804e005401a803f0ca607040e581d119ba3a246694015804e016400a8c7c80e3049c11f403f80b200562a084cf096e1884252801500e1003e007803f029614ac1a18c430a2a0ddc627819918c1052e01f800f032e052a0ccc645255a0b4439b90630ed9065e080866720ca05de00b826082970d0c1bb852b0a2a0f3444081c102962aa4181875d0f4605dc05f85df1a6105de6a384451ab1052e66d8cf919ce33441688176817f14ac3228aa90eba1e143e08011236500fe02c803f017e31b201fc00f007e065c0708d0500c20ddc4408da303b235940a582d120c5065e0078549001614546c14063838e2b7a01fc03f01c231b201fcf01007e152403181a5091e019c005814b9aca0ddc1e68da316b234f2031c5d71e022a146b280eb1cf60ddc17488811b460f941688a5c807f03ac01392c91b0647446bf400f80b2003c01f8ca30296018c6098c7b00c2315c2c140e5898209da031cca301ca018c40288030f0a32d40138cbd01ea2b4418284891cf6228c64c83e1002222740f683f10359018e0728cb50bae009c65e852b15d6153c260827722c2189430f85950b36167c23a80ab0e2a174440f87a305a2018a072c5d7004e32f429580e510061ff423f8711030f136c392862b22c103962eb8027197a14ac2a784c104ee458423f87111cda0b9c30a85950e4a18b438a92630ba20bcc411884501c9052e01f85490016330201fc00f18ae052c6308c4f03aa45243ab873701c231b401f84451849052e62b800f0332052c0c381971cb633e20cfc19502dd061e6738d7703aa48320a5c19918ae003c02c8187004e00d49268e910eae1cdc0318d9f0296194a031c0f500c5061e01381870a5600d46bf8d7703aa3c6c3a787fd167a136c31291610bae15842ca859f15a617420cccc570a92002c6d1819783aa00d4329410987be3c3205fc02718d22aec526403f807e009c63480e118da) (q (ReplayFast.packedGroup 6 0x4541e2816e818b1524005800300ca31240018549001601946338001017a023c61540bd810e2ebc0438f010a92002c03280031892000c2a4800b00ca319c0008321039a1524005800300ca021c0748679220247bc09b4003800614ac2eb8b570e65022e26d808b22c1021e62b85490016021c0328c1900060c8463391f503aa1d543d480c5021e175c20b80bd032a30ea062c5490016006406284c1018d03160018549001601940438c1918ce45bc8fa408798ae000c345832100ca152404380c5182203240878c0705fa468c2eb8cef100a200c60588131bb227d40f6809d083e3022064c4c10032152400580c7a2c2022c13b40c580061a2c295832100b61abc8a1408b8b3e1e7c3128146810f03140014065810e022c03280c70192021c0458065004e13242a4800b1a1224847b88d4106e621f46c340c7804e13242a4800b175e19e478080c71b4e35045c28d68810f0194013808b010e13242a4800b018a3312045c08700ca0384164808b01ca0324077842f00a607a42a4800b0596041a077c03b099215240058c8112422e0c24f40e58116038407785490016019408282c9010e132407280b7020e40f40ec80fb12423dc41668d36820b0a1c16b810519fe0c940c04107899233b469289211ee1041655582d719fd03be043806500761324295868b141643c42bf82c9045202dc1668cce81cb152400582cd1975038662b808b019214a403280e10992152400580e5020a24848c88577099203bc21c875b10e5041667f83f719ad03be01d84c90a92002c2f48605093e24840998cec81cb065403283210a920dcc0f180510076132400c800b09b603944909191093e15dc2f4815302a218f431983c7023a2f346e540e589b633b40a4819f050e1f9c23b84870bd22702070c08700ca13242a4800b190224848c88f710aee4a94648408b80ca14a419084c92126200c3fe879f003215240058b3d09b6175c0b086250c3e458418b859b0115032603280c7899203162468b648153038459e4087820e019203bc10902ad015623e80148007315c000c08700b200040809065002e0ba42a4800b091242f41a682730006031418f40038912491434990c3022e462a000c5490016021c032800f0932123402c81050006000403b8c1118320c6c5688c07091243640904001801e152402c8065010e041400580011822306460581cd0bae031c09e4001800602a40008c410276308a000c5490016000c0b180a90a520154624800118550156001816301521524005804100aa0b247f8405580aa03940f540a9898613042a4800b091a02a46338c630a56175c8ef8645220e207a054c041098615240058125189231c422b90ce80ab122485e90c1248a0d340b4821e800703bc001802383f20c1c24492450442087c86181a10d260c2c3fa8023069a14240df89930e51000e2a4800b00aa306460580c90a5202a407282e3000503962448351069a09cc07240a98a92002c60c847b0005015609880a90bae31047ca8c330a92002c02a41318152058c0208549001604c46248a1d07ae0b5429485d71a2202ec51b83610bd21d3c38182b9003e4322098c041025b123492d41258a92002c0138125086e1e7c1cb8116824b14ac0928c44820b1524005808700ca003c24680f5020a130403b8c111832301c810812180ea303203bc00f0082021c32985490016021c03281c100ee12240cf410581ea03be2a4800b01422ac460c40a981de02a4050840b180d03fe87687550f5224bc078d1130b8d03be0508c0a819330445c28c088153072c0e68c10810f315c03280870bae15240058c5f001e013c0548c310192031c20b40a980ca30842a4800b18be02a4007848d06e601d4625408780ca021c2608549001602a40138c5b04ee03860748fc6810f01942a4800b010e317a054c0650a92002c62f800f181e2ab40138c5b0bae36d46188195010e1304054810f017b26d40968a168153016413b91610c4a187c2cf859b1ef63a1c2c790dd0e55021e558800e80cb02f4032800f0992152400580ff01c20d1c03080ef010e076481e819d16762cdc0548d1a810f14a42468d571a1e021c6ed40e18a92002c032800f09920414030909301e2201440188070fc203845b78d56820b2ac467b40ff8a92002c01380e91e0219e45988192817b315c00780650a92002c26480bd156232ca05ec065009e003c26481d5035501962a4800b001e019405e85491d4e148c1748881038200ec26485d722fe17a408240bd817a019400780eb099214a407f40bd8a92002c032800f099202f455f8120820b12348ad8105100904864408377079a076407d41059026198c3e040bd80ca02f400740e18e9201447f240bd8076132408080bd05d222041e68b1703b2041205ec515020200ec26480bd01c104167b880f11a310386174888106ee0f3458b81d9020a3dc405f8d0c817b0184214406581c2019202ac489017a06540ff8220802b015400a40ff8bae424c40187fd1b1d019603280ff001d045e1cc839b25ad03fe01d80f50992122405e85d722fe281c220846f142d03960ca89cd063d019600784c901fe0284013803b099231f408b82e30c0a157c0328057191a3dc458387e11c7a039208bc02715e22bb40548ca481ff003c01d84c922fe424c2f48805100e1f843a481750939021e84980871005) (ReplayFast.packedGroup 6 0x434c3aa87a90ea61f8c3a78dd900ba04ac05980850bd214dc43981571cda29440238fc0823706ac09841118222017429b811a822347ec0db81ab09da0174030803d03a2434c29b8b751c961d3c3a98d5703da37647818ab51d6a2fa42848d9b091e398415c8731022206fc0dd8deb071d06de0db805d843613bc02e40a181960c6202ec21b18ae028402e821f039e0a6c0e581ab042d072e0d5857b18bd01760508c5704360a6c76581cb239a312c02e8c4c8397086c62b8221039608945f48c628397086c050829b0396316a112c1cf1ddd0886050821b1d96072c628421f8356319a0e5cbe904350286050821b23f606ac0e58c6c8437006c05081511f7e086a10ecb8f0285086e00d80bd0016473409740f18fbe204407884a0842b122491d834c81430284246810b0aad028610a80a11dc213bc0f940a1842a06ac065812f0142317a10ac1ab042a13bc10cce33042f2fa46384215803604ba109c08d09de318203bc1f9060e2da40eb847d00ee0862107c13b041b059407d4005800a3d42018c5770061082e16780350a6a3fec80a80131d1d082614382d9066e19ac19940a58a6e029208dc11b21a5081e4e9800a840b1d947a2420389de006a100c5a302b2476a0fecdfb0481077e2f4828104a906ae3e2800a82b706ac10f40d78a3a2812058c11f03ae02c408682e300ae077c0ad91b10522035a0fac10706be04ca0f9c01b018d06ae0d5822283df2d6404641eb85d6368203fc1dd023e06ec03f8a8883cb0b3c5ec40d786960d4422a80d683bf16cc2da91a70ac9051e81a83810da23c2a012c025028d072e0148c58828f04cc6f3814681430284260917c807f14e401f403185ba00c2053ca3f014d07160e4870e837b17d45b0407b807601ea018c03d0061056e0eb815a8373287404641b7a37a3f5a0dac30317b106ce05f8fb9017906c60239149011900b6023802d011906b656a8ea2835705ec0f680351eed06a629e800a834f00e40308287205506963f287e90ee61d3457141a389c6180c28c41a19bf21112012c0c5236e0492000c0010049067e000844a808f0004023419d8002097a0ccc0010d81065e000892283270004509418f800248520c5c0011805061e0008ac6811b0004046418380022bda0c0c001198d05e60008bf282ef000460041758002305a0b4c0011939058e0008c0482c30004595415d800236520abc0011b3905560008bba82a30004635414b800236aa0a4c0011a05051e0008d3a827b00045f3413b8002350a09bc001187104d60008c8e826700046964131800236ba097c00118e504960008d628247000468b41218002337a08ec0011ad504660008d4a822f000462341098002359a083c0011aa904160008db081f7000469f40ef800231ba072c0011b0903860008cc2819b00046cc40c980022fd2063c00118b903160008d80817f00046b940bd8002314a057c0011a4502660008ca6812b00046c4408b800232fa036c001196101960008afa80c7000466a40538002342a015c00119d5009e0008b2680330004614400f800231fa001ccf50003152400d80270032000c0008c691cfe15240058019000631c40008c6909f2003c60a802b18a2408c26080cc805700640018c15000215240058c7110a6003a00cc001004e000c2a4800b0056006473f8dac805700ac3028019207a014c2a4800b0002003c0138003072210bc1b981d9030601840d984c10f86367c05f8d60805700640018001001e39fc3458027024635fa00cc02b1f7e00ac28f854900160004007802700060064753806317fa361c66285d7007247c416c87551cd2180c3d484c109463e4c11f406380060004007868b004e018c22e91a280c7048c652402b8006000400780270a9232f40158d7f006a002c6d6868b0a56181471d8607040a0bec58484c10f663bb2015c5490016009c0ae8dac8007018c533802b0a92002c00185290002003c6128c6d0d1602ba031c02b0006018c1c38001001e15240058c25182600a463640638032000c2a4802b0016018c000800f184a304c6368c4f0d160252001c003099e147c00c83d30c06255c00b801d0b1616140368b610b91000e00180650116014c000800f06421524005903d06e610bc52d81d90a5202646828d3d0bbe359204cc68b2346200c6ec8fb90a1d022e032839100050196000800f0056152400580650642043c345809880cb0c8452d8d051982018480c9140805700642a4800b01162cf2001c001001e000c0158001017a15240058065001d02f6000800f017a0a1c01c83210a92002c52d85231a0a14b403091410596089c484875d0f221e8c12282411eda0afc2f4863f07da197c1778da2817b00040ae800e8057152400580bd0056328a05ec15d1a0a3304043c07d23e1000e0018001001e0c842a4800b0151000e00c80010a92002c3cf80cb001e021c3458cc11b062cf426d8035059647c430f916122f204d400140878a920004005800f2352021c8008ca2810f47c40918cc080cb339c6c185d702f1000e01a800109821d4440280031a0a2fb46d1827722c2175c0ea859f0c4a04bc7d240038002178c00740018a92002c032800100060462000cc570002000c2a4800b00ca02f461580c5018e30ec63381d305f20c8418c808703b2175c51840c7818a1524005808700a20dcc0ee81950faa)))) (q (q (ReplayFast.packedGroup 6 0x6ac0504075800e002403785391f7e022c3228f450eca01d403682031f7205d203ac19b053e0b8c1a59289089900360048007001a05a202ac4890e510036003800900de06ac1138075011a076c00682c905960154036400d8c8a0c0c29c8f51001a191418185390c1901d603784450e6e1d8c1818539116201d2004c06f001204040438089091a20c403f408980120f34043823500120404190806f106222046f3808d03b20092043c009079a021c28a8de70189021e0048515091a00241bb808d00de02bc44081d303b20ef408c407f80ea0232016cb6f01e10026043802d0012006c03781dd207a07a417e80510a7206545678115072e01fc0f680d1011e1d72043c06f0012021c17e8fb92092006c08b4087801201bc01681e9011a1d743d18e5f03d202341b9844502310026016806f019606640f4808d010e041c0cf81cd014a002488b408780de19140658199005a01bc29c81f3159e01840ae8205019d00b6037809d05fa006c62b808d005a003403081372236045c0ec903d00ea02f2016c089013a01bc6fe875d05fa315c046802d0146021a016c09d00de37f43ae87a30eca14e43228f451cfe00b2043c0870231022604e806f1bfa1d743d1801b03b240f473f808881471e8c222806e813b315c046806f0a72032c0f9806103ea076481e80bf0332068204bc2052091023e3d1808980de14e43228a630366081406240878bbe02ba037c1ab000e0604037811d010e025429b808903d20bbc0f081730276371c097813100c2123406d837702ad02260d58537010e0254037811d000e060404681d912262204097815700720a1c16b808900a2047c0ca814f044e21cc1b281fc811306ac0438095000e0604046806f023a07644408157122604bc0308537019604ec0e9831905f2236406d40878356001c0c0806f04560472037c1ab000e060403780870276071c089853703e239743c487610a46177c788812f01fa0be40ab406f80de021e0d58007030207a40468523216a023c0ab406f8356025409d8043038e044c72e87870ee201bc098857f02860da402e406f835604ec08981c7012a39743c38771000e06040378b13025d01be0218f5f0aee050c1b480d50119016e262849e807f3efc04c92d1026a4aec0f7402d82ba0d1481e808d03b206740cb82c2800f080c00340298606034c7b040158e523b0c39140078052005402d8007005a00fc4d08ecb0172005414d803f807e016c0378006807f00a4044801500b600d4003802d007e3544689860f0a724bcc6ac403f80b6001c29c81b500b600d4003803f005200b40438097053a066c69440978052005402d8007012e183c0564097805a396c68f4087a49a00a402c802d010e214416a80150052001c33380cb0162013a043c2d51a6100a60148006802b021c00a805b000e022472d81188113156c02d4087802a016c01a802d010e2cfc0914087802a016c00380b3010e16349068eb30001021e01a8b3f00de049201fc5fb0169005602d8035000e005404681d5007e02d200ac015000e016c043802d041604ca043c29d159e396c03780c4802b016c00385390cce06d40ed847f0592005202dc02d00b604dc003808703e2045c567815106e24bc405180bc810f1914181802d026e14e40688b810eca02f49678f4502a1016e04480870082123402d8007032a2fa40148c5b1baa496c6314089810e016c003802d186e13548be89e91861021e02d802d010e2fa461b408780b626845f48c6880b702243ae8751010e47ec8a18c5700b5021e04380890eba1d448fd8c5918ae47d41094089a0fe001a043c007005a26847658c2f053606b4618406f8a7219141028fd6800f01bc0bc81ab005a021c69e802d230a001c69782f903c9001e016813b230a2d6c003810d22fa130404b81c103aa056c23e8d36810f01bc0bc81ab006a021c0988b3f023a06540eb8089013a055a051c29d01190276244816e811300d459f811d02c605dc05980cb0642043c7198105013a07b40fb81fb0112030c16c8094810f2fa40bc8537014606ac01680871ad2059c0eb80f31b0e13b48fd8ab51b36142416c8f1f03da0222079c195099a075c1238da703aa392c0f68f1f07c61b5a043c17900c214dc051806f0356001c043817d098a05fc5bb8097032a07043cc80f303be07aa0bfc4c5019638cc15580071782025c14e819082fb032c5f68beb1aca02c414e8d9714b6368c16d8bd8810f05f46c191fb010e365a0bec0cb02fa35347fa82ab1aad05f6262800702fa2e840ca809703aa35f46ea8e331ae905f67cc83d903da075c2768f1f0a122ad2051c55b02f101be0bc81ab006a0184051802d00de04744d08d1880df00b4567813b09c201bc2ac810d1a5e05f43ae875123e2408c692417d805a4614439406f805a2b3c09d853b1a8200b401a8acf027647ec0378d2e82f306ac097802d187606540bc81d702fa317c08690c082fb00b461d812f134208646364179825e00b461d89a118da010459f8c48807f00fc3a741118db21b6c25a8178810b4aec046407d9f7e02fa016c1b70059017662b808c805b04440d590d30ea61dc43ab87d102c605dc0c5800700ba04ac05980851286049c7df8577012a064c113807d03a23f6c0ab82ff25760234016930f06d205f40bf870324c9021608881ab026215fc08881ab0262) (ReplayFast.packedGroup 6 0x142c27e8e59004a011c7ea82c9003600f401a80bb0eaa1ea400f8703000606a42e385770952005c03840038352142c27e810f0036151c0048039007a003c01a80031cb202340ea82d524b602ec246801300221d4c0868771099e024c7e1802b00c6242c1b4821c8007006c01e8009001e00e41058002805319e40044025801219e400cc00907220134022800b1cfe00a400c80c5012a0464246812880330134022800b1cfe00a4028807b004a041c0cf8018804b00a473f800b008a013403d805100860ba444081c1004a15fc016407b80a204c40ab811d091a3b84041803c80a3010c1b4801b007a0a1c090878f1bae38345318b0b02390136022800b005204ec09180af05a2083401482d1001604ec0228123255a1e9c3c4804d01520022026c045024600a41eb800901d2002c44081c1041e3fbc0d740459e020022014c009008a03b4014850b2141012e239871f08c6038a022c08d175e0022014c029011a0bbc29192088013011400480390096381404b404b846a01440268009009604ac01c81031062076407981471c220dec1c080ef015a0e5c34f83d70afe0fa44fe4051809a0024025812b007240f408188310a961d9c111404d801200e40818009007201345fc80f2809b00246e2809700960da402692cd017101360048dc5012e05ac08a828700960da401b803902421e543a5899d153602b46fa80fc8097002401c804523c602f2022c00901ae00e600580528033046c9564009805201140018009005640f41b9834503b2018c046804b01d5002602280030036006401c828700120b24177808d0332298c3d287a71c1a1e4c3c487b102420d941b4806300a206540f183330faa053c20183ed1f6a03aa004c0450006002407580df009a0432004c045016e018c0018667038e01ec04681e703320c64004407b808a02dc0318113218a000a022c5230036006417490b5107614546f3837700c60764015807b008a023407583690156050204ed1b70119003e065800f0a6a027476580c70c8a12343e087ed09da18145f484ef0c6603740678615098a473a065c0cb01a1027604e91fb001d027604e80cb8f8a003a04ec12f01ba14bc065848f013a1ac4068412f97d2003a092c1d1032a030a090c2d1242103263cf80c8823f0b54166806c82373b547c441178116021e08d808702ba006c1058150802b0f446f58014810f006c0a880350236021c08b812521be1d3c29a864505ce043407a87bf05a611ec0624117824a02340cb81c905aa02ec3ab874f0e6e375c76d8ed8810f046c00d8151006a04f40868ad1010e052a003c007027104560038c2a821f001c0b0410d800e0522080c007199903f60038d0881e7001c67f40f1800e336a077c00719c103ae003812081bb001c63e40db800e309a06cc007164103560038c2281a7001c67340d1800e3202067c007180d032e0038c76818f001c63d40c3800e334205ec00719ad018e00380628173001c67b4053800e014a058c00719f102b60038d04814f001c61240a5800e33c2051c00719e502860038d008057001c015409d800e31d204bc00719d9023e0038ce8804f001c0134019800e0062007c007001d000e0038002811303840b2816880eb0b5c16d809880830b4c085874f228500f601e8075026e001c00c80410cf205d2020c15100821234005812f010b496c02e4075801604bc29a803d02a212342bf807502ea07445b786450e9e1f7c27d8f2f0ace1c0c16482a080eb001c00c8391007a0544005812f0a6a123405e80750d62031a03ac0070016006407582e90429013629a89f6807b0134003800b025e14d400c886502ea00f408b80dd010900f696881371cfe05d401e804d000e39fc0ba800b025e061c00c807501de021e24780a700ff496c0464075800e2b4400c404da5a204dc0638e7f02ea002c09781d11dde3efc05e4045800e018c2bf814880130b2c5114007800e0024014c1031d69001e0d58c57000d003627687470fda398c0bd8074800f013400680070012011412c8028809b013410180290012001c5f49139091a14e46bd8dfc80eb080c2d7929f0b2a15a425a820125190136006820300520bf429c8009000e2fa489c8075196a304c7dc8763108a13b4026860525ba18cc1408645059a242430a867b08ce1c54394404d800e080c6098fb909da1d8c3db82fd0d46328c14381a7066605ec23385af009a4a7a03ac00d001201be76584e117d2080c301926f03460186319858504ea0564157404597d232ba014c0090a36001c0148cc1001a32cc1018c191d9632a44d08c910a6e01849538cc5091e036a014c0070a6e003465982031832002401d806f00ea1c0c0148be9198a13140228ca9050e13646fa4045800e00341018c19001232cc5f48cc5098a00ec302926f05f2011203ac007001201d465484ed0c0a007c55a4075800e0034659820318320184004828709da2fa455a8cc5003e13142f4825480df01848f488108053001c29b800d1966080c60c80090b8a17042bb857f192206540148ca909da2fa42d58cc50b2a37d426280d88053065402b8eb30c2632ec0e68c9e801b47ec004c009000e01bc00681f100ea00a40704075800e0024006806f0a720c0c3228075026a43ac04b808a80eb01bc18185df001b002400381690356003404c807500fe122491d407f80ea)) (q (ReplayFast.packedGroup 6 0x12ac0058ea70036005c03385ad0b2a001425887ed0ea202ec0b48165030100ae00a84ab00163a9c00d8017098a00ec0338577093a1f7c3f589dd0c2a006c00b803b093a1fa43a6801b002e18147c58634802b4b44247801500560144014800f001601040254015a5a2018404380610166002c0ca801b002e00d42558ff500d6315c04a804f011a0134038807503aa1f3c00a4061891e12ac00580291d4e01840c0401180223912001c0c900050016002811e808700140214079800a01f203bc00503e501ce1c8800280bf017c00140718122000a017c005005d01b613b800280c70614001405d827e000a02dd1610005015659e800280a73bac0014051800a0572025c00502ad00fe0028154807b00140994033800a041a018c005019900b600282ae8057001405f402781ee000a011c1ff0005003e002806c8013150c001400780f2000a002d1fb0006003c00180f5004601e4349879f06420164002843709060e6c1739096800b000c046802701ea008c86782f3001202cc00380011dc2005c00480350c8a0b5405d8757000a1cdc7ad4027800603d401190cf05e63b8400b8009006a001c08e81b9000603d40118e7b03da0c8402c84370906009c0c6813a804f0024003811d0166216474681930f0e03043f185e90c22159c0984023800603d4011847b012a0394322848f004e031402a8a510e0e00b402540278006002423d800702324b4495d80af031e070a011c0031dc2005c0118067091e03d4003802b023a009c244920b032a04ea015c023091e3b8400b80510011008e0048007021204140158023029500ae003810925a24aec04e80fa804f0ab400440238f060172007c3210065002600180f90006002c01280f509120024070923b219d0026001800b004a12240c086450a6a03d477080170012022c262809f026a065490540099dc2005c033848f004a001c01f8168800f000c190805901ea008a001c0070a36281400184ef000f006c00580038012000c00780070219003e013810f001e3efc273851f1df6180c4a181270056018c2bb81d1003f315c32d83290361001e00180310012003c00b8035091a0212001c51b1c8a13b48be801700620024007803d0a16146c0018fd50cc2181400f8711000d007e29d8e910e9e1d645b780708007014c2bb853b0a1213b400182c91d221d3c3aa87a900b6007c38189e70b8a213c5b781d5038201ca02dc7550f521d4c3f187570f2a1edc3ac874f059215dc2f4860500b6279c2e2884f038207547f08073824a030c07880b102a6106c94e405b859214d401a86bf00e21234035805b1e8a15e432180d9011e028c320869b050e082425d873f1c92090a029c53b0a1613b4001851b006a47ec02982c91d221d4c3aa87590fc61ea42e087030cb617a425080719ec20282029c50b006a3f5433085e90c0a1c0c2e0881510361f8c3ac84a101a6403c052403d89da000c00780170c06068c2bb89a3003e3f5438182c904221702001c003156900c60188009001d00c601880b900a600f414d80ac807b014c01880b9002e0aac5f480fc806300c40294017807a47ec00b406f9a4e01ca002c5350c8a001492d40698076416c7aa404f806a039408c853121be20f401cc4f70ea61f8c3a787eb006a019c02d8ff51eaa0444712400d934613848be800c80630c8400bc4ed001a2ad2001c003002347ec006c53f0012003c29d853d09de003405180fd0416036a006c53f0012003c29d853d0a4a00c405c801718ae01bc27680ad059e00340088ba28063123c29f80310a7e13bc004800f18ae01bc06a8069014d00c6004800f0062315c03784ed009e02940ea84c500720a54073810080630024105800e801b019c0038fdf0019005e277811480230a0496e400389fa06a400185430022006c00b803d0062055c066806d091e014601a80848063004400d803d0006150c27e801700a206a4292820b006a40543a987e30e9e1fac1678105006202547df8131098a37cc5d189dd0b7a3d52028c01b007a06a429280e10302123c62b808d023e0144030c6b1013101460d48c57011a038424781810a1213f47df8297011605140858089098a4a743ef8f710269013626280670fca1fc47aa8e5122cd005e07480168087139c4a1860300c218f2018c0671fea0a1c80d91f1026213043ab87531df61e543b88c57128604ec018808c807313147ce40179c360062008c01b007a0c8401280590006150c0d4850b09fa14940088017007600e40c08163020a3964262808d01ea075416a80bb071a1d3c09d8dd70fd601dc879811d0b96071201cc01b007a13f428581a90a86005c01d848d004a00e4070925b1cb2023201cc4fd0a1606a42a18017005b006c01e84c500ce00ec2468025005a042c7c387df0fda12747b891670aee057c09a402d8a1613f472c808d003600f401d812c802f006c01e8025011604c40a58e59006a123c03f40118022122492240118126180c27e89a51faa0b2428584fd1cb2023400d803d004a000c2a181a90a4a004409a80e103020264247806701ea19145ac816903f23d2c04d40118a1613f472c8025008e3f54164801b007a000c2a181a9006a02ec3a78759002e004409d92b101f5005e0728f610129004628584fd1cb200940238fd50592006c01e803501761d5c3e8801f0e0602341b4841508ce) (q (ReplayFast.packedGroup 4 0x9a002c3270009002602a8625001100360058017006a000c0598c57002a3ecc395923b016a008c38180530eaa1d64753801b0f52171c08b857f00d63d1400980390019006e7df801a804f082c00940258c3e01b200fc0810059005e10180168037080c02140098012012200ac001008d004e000813a801f000409a400d800203ea002c5b10c7a0f3c31985a902da372a001c003000200f4012800f003600140178f9c800b000c012800f000200f401f80591f3a130402d806d0b3e166c015400398ae000c0068015006601140078001007a0744002804b00ee00dc046801f01761d5c3ac87370c8a496c7b0801300620b0400482f300bd007e001800d011a0054019804505aa003a00ac003001a000401e81c7007e0164012851f001e180c03c8943024e15dc00f4005840e000e0288eb5004e0142000c001000a002c082802501c200c400d820b002d0006002800300aa136c312861f00b6166c2cf801500aa189426d803b0052006c00583950d56060c02e8063254a315c02b85770042000401680ff0caa18f201dd0eb0052045a015c6250c3e0056743814d0e55001600a801b002e123c002803b00a214bc0208ffb00550106039808a80774b3c00a402b80164b3c09840058036005c262803b0056005421f802900ae06543098001011a) (ReplayFast.packedGroup 3 0xc00880008007146c000c0010006139c3018fbf002e003400d86330c7a121c312801e8003000c27386030a3e129c00e89430b0a000400c818300ca049c03781bd0035000e00080190006003c045857f00ca060c00b8c57002a0014381806901c2136c012805b0b360532002c0010032002c0018c57002a060429a800f011615fc00b803703061cac0108171090e1aa4193800510b6038426080671eaa3e8c8ba81a4800b001c00440038002006408b80031f3a13040c485e90afe434c3aa87a903a2000400585c70e0600840b886ab0009000e00b80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34137 : (runProg 6 (evenMask 217) (s34137,get4 s34137 0) p34137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h54 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,(R Z4843 u8 8),Z761,Z761⟩,⟨Z1511,Z6622,Z1511,Z1511⟩,(R u118 (R u116 Z2578 116) 118)⟩,⟨⟨Z141,(R Z3979 u8 8),Z141,Z141⟩,⟨Z989,Z5899,Z989,Z989⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6899,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u80 Z393 80),Z4268,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u21 Z1162 21),Z6095,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1891 101),Z7128,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4584,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨(R u46 Z2136 46),Z7523,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u80 Z828 80) u112 112),Z5072,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1535,Z6736,Z1535,Z1535⟩,(R u116 Z2626 116)⟩,⟨⟨Z188,(R Z4006 u8 8),Z188,Z188⟩,⟨Z1029,Z5966,Z1029,Z1029⟩,⟨(R Z1737 u38 38),Z6947,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z6135,Z1201,Z1201⟩,⟨(R u101 Z1938 101),Z7206,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4682 u124 124),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1384 91),Z6395,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2211,Z7689,Z2211,Z2211⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z5314,Z904,Z904⟩,⟨Z1553,Z6768,Z1553,Z1553⟩,(R u37 Z2712 37)⟩,⟨⟨Z294,(R Z4044 u8 8),Z294,Z294⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5997,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1818,Z6999,Z1818,Z1818⟩,(R u57 Z2953 57)⟩,⟨⟨Z482,(R Z4444 u112 112),Z482,Z482⟩,⟨Z1233,Z6191,Z1233,Z1233⟩,⟨(R u101 Z1996 101),Z7263,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3341⟩,⟨⟨Z671,(R Z4759 u8 8),Z671,Z671⟩,⟨(R u27 Z1403 27),Z6487,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,Z5587,Z931,Z931⟩,⟨(R u91 Z1596 91),Z6829,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u118 Z2803 118) u120 120)⟩,⟨⟨Z349,Z4150,Z349,Z349⟩,⟨Z1133,Z6056,Z1133,Z1133⟩,⟨(R u108 Z1855 108),Z7066,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z524 27),Z4508,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6245,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2063 u112 112) u120 120),Z7353,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,Z3386⟩,⟨⟨Z705,(R (R Z4809 u8 8) u120 120),Z705,Z705⟩,⟨(R Z1494 u85 85),Z6537,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2523 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z805 80),(R (R Z4861 u8 8) u112 112),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1517,Z6714,Z1517,Z1517⟩,(R u116 Z2582 116)⟩,⟨⟨(R Z163 u8 8),(R Z3988 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1003,Z5922,Z1003,Z1003⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6906,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u80 Z397 80),Z4290,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1181,Z6105,Z1181,Z1181⟩,⟨(R u101 Z1895 101),Z7143,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u80 Z592 80),(R Z4608 u120 120),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1367 27),Z6362,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2152,Z7544,Z2152,Z2152⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5091,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1539,Z6740,Z1539,Z1539⟩,Z2646⟩,⟨⟨Z192,(R Z4016 u8 8),Z192,Z192⟩,⟨(R u116 Z1033 116),Z5981,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1763,Z6957,Z1763,Z1763⟩,(R u121 Z2940 121)⟩,⟨⟨Z455,Z4374,Z455,Z455⟩,⟨Z1208,Z6139,Z1208,Z1208⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7228,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z624,Z4704,Z624,Z624⟩,⟨(R u91 Z1389 91),Z6454,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7710,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5383 u112 112),Z909,Z909⟩,⟨(R u27 Z1564 27),Z6777,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z298,Z4064,Z298,Z298⟩,⟨Z1095,Z6021,Z1095,Z1095⟩,⟨Z1831,Z7037,Z1831,Z1831⟩,(R u121 Z2978 121)⟩,⟨⟨Z501,(R Z4456 u120 120),Z501,Z501⟩,⟨(R Z1249 u120 120),Z6198,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2011,Z7311,Z2011,Z2011⟩,Z3353⟩,⟨⟨Z679,(R Z4784 u8 8),Z679,Z679⟩,⟨(R u91 Z1423 91),Z6496,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 Z2388 47),Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z935,(R Z5636 u112 112),Z935,Z935⟩,⟨(R Z1628 u64 64),Z6839,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2808⟩,⟨⟨(R u80 Z381 80),Z4166,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u118 Z1137 118),Z6063,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u108 Z1859 108),Z7086,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3105⟩,⟨⟨(R u91 Z544 91),(R Z4528 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1324,Z6254,Z1324,Z1324⟩,⟨(R u121 Z2093 121),Z7368,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3403⟩,⟨⟨Z714,(R Z4820 u8 8),Z714,Z714⟩,⟨(R Z1499 u85 85),Z6561,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2541,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z814 80),(R Z4867 u8 8),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1524,Z6720,Z1524,Z1524⟩,(R u118 Z2586 118)⟩,⟨⟨(R Z167 u8 8),(R Z3994 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1016,Z5954,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6915,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨Z1193,Z6121,Z1193,Z1193⟩,⟨(R u101 Z1899 101),Z7177,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R u80 Z602 80),Z4648,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1376 27),Z6366,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2163,Z7641,Z2163,Z2163⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z872 65),(R Z5108 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1544,Z6752,Z1544,Z1544⟩,(R u116 Z2689 116)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4024 u8 8) u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1046 21),Z5986,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1787,Z6974,Z1787,Z1787⟩,(R u121 Z2944 121)⟩,⟨⟨Z463,Z4384,Z463,Z463⟩,⟨Z1219,Z6169,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z7238,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3321⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4724 u124 124),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1394,Z6459,Z1394,Z1394⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7774,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,Z5431,Z920,Z920⟩,⟨(R u27 Z1571 27),Z6797,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2738 101)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4084,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1100 21),Z6034,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u116 Z1847 116),Z7043,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z507,Z4476,Z507,Z507⟩,⟨(R Z1253 u120 120),Z6202,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7333,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3373⟩,⟨⟨(R u46 Z689 46),(R Z4789 u8 8),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1447,Z6501,Z1447,Z1447⟩,(R u47 (R Z2403 u45 45) 47),Z3603⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),(R Z5736 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6854,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2815⟩,⟨⟨Z385,Z4216,Z385,Z385⟩,⟨(R Z1142 u85 85),Z6067,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u116 Z1863 116),Z7108,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z554 91),(R Z4540 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z6262,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z7503,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3415⟩,⟨⟨(R u47 Z739 47),(R Z4828 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1503,Z6570,Z1503,Z1503⟩,(R (R Z2563 u52 52) u54 54),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3747,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z824 80),(R (R Z4887 u8 8) u112 112),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1530,Z6729,Z1530,Z1530⟩,(R Z2618 u52 52)⟩,⟨⟨Z180,(R Z4000 u8 8),Z180,Z180⟩,⟨(R u116 Z1025 116),Z5958,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,Z6922,Z1712,Z1712⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z424 1),Z4324,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1197 u85 85),Z6128,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1932 101),Z7186,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u108 Z606 108),(R Z4668 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1380 91),Z6371,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 Z2188 47),Z7652,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,(R Z5165 u112 112),Z894,Z894⟩,⟨Z1548,Z6756,Z1548,Z1548⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4034 u8 8) u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1055 21),Z5991,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1813,Z6984,Z1813,Z1813⟩,(R u57 Z2949 57)⟩,⟨⟨Z475,Z4416,Z475,Z475⟩,⟨Z1228,Z6186,Z1228,Z1228⟩,⟨(R u37 Z1974 37),Z7248,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3327⟩,⟨⟨Z665,(R Z4753 u8 8),Z665,Z665⟩,⟨(R u27 Z1399 27),Z6463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u46 Z2341 46),Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R Z5436 u112 112),Z924,Z924⟩,⟨(R u91 Z1586 91),Z6819,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u118 Z2799 118)⟩,⟨⟨Z335,Z4135,Z335,Z335⟩,⟨Z1107,Z6046,Z1107,Z1107⟩,⟨Z1851,Z7054,Z1851,Z1851⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z511,Z4492,Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6226,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2059 u112 112),Z7343,(R Z2059 u112 112),(R Z2059 u112 112)⟩,Z3380⟩,⟨⟨(R u80 Z699 80),(R Z4802 u8 8),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u21 Z1461 21),Z6525,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u57 Z2490 57),Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z977 91),Z5875,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1643,Z6890,Z1643,Z1643⟩,Z2830⟩,⟨⟨Z389,Z4252,Z389,Z389⟩,⟨(R u21 Z1151 21),Z6071,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1883 37),Z7118,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z560,(R Z4564 u112 112),Z560,Z560⟩,⟨Z1353,Z6353,Z1353,Z1353⟩,⟨(R u46 Z2122 46),Z7513,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3433⟩,⟨⟨(R u80 Z752 80),(R Z4838 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1507,Z6594,Z1507,Z1507⟩,(R u116 Z2571 116),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z764,(R (R Z4845 u8 8) u120 120),Z764,Z764⟩,⟨Z1512,Z6623,Z1512,Z1512⟩,(R u118 (R u116 Z2579 116) 118)⟩,⟨⟨Z149,(R Z3980 u8 8),Z149,Z149⟩,⟨Z992,Z5906,Z992,Z992⟩,⟨(R u80 Z1649 80),Z6901,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u80 Z394 80),Z4272,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u21 Z1164 21),Z6096,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1892 101),Z7129,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3158⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4588,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1362 27),Z6359,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2137,Z7529,Z2137,Z2137⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u80 Z829 80) u112 112),Z5088,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1536,Z6737,Z1536,Z1536⟩,(R u116 Z2627 116)⟩,⟨⟨Z189,(R Z4007 u8 8),Z189,Z189⟩,⟨(R u116 Z1030 116),Z5973,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1759,Z6949,Z1759,Z1759⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4348,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,Z6136,Z1202,Z1202⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7207,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R u91 Z1385 91),Z6449,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2222 u111 111),Z7695,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5315,Z905,Z905⟩,⟨(R u27 Z1554 27),Z6769,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2714 37)⟩,⟨⟨Z295,(R Z4048 u8 8),Z295,Z295⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5998,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1819,Z7001,Z1819,Z1819⟩,(R u57 Z2954 57)⟩,⟨⟨Z484,Z4446,Z484,Z484⟩,⟨Z1238,Z6194,Z1238,Z1238⟩,⟨(R u101 Z1997 101),Z7270,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3347⟩,⟨⟨Z676,(R (R Z4761 u8 8) u112 112),Z676,Z676⟩,⟨(R u27 Z1404 27),Z6493,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z932,(R Z5591 u112 112),Z932,Z932⟩,⟨(R u91 Z1597 91),Z6830,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u118 Z2804 118)⟩,⟨⟨Z350,Z4152,Z350,Z350⟩,⟨(R u118 Z1134 118),Z6058,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u116 Z1856 116),Z7083,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4516,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6246,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2067 57),Z7354,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3388⟩,⟨⟨(R u80 Z708 80),(R (R Z4810 u8 8) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1495 u85 85),Z6538,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2529 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 Z806 80),(R Z4863 u8 8),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1518,Z6715,Z1518,Z1518⟩,(R u116 Z2583 116)⟩,⟨⟨(R Z164 u8 8),(R Z3990 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1006,Z5923,Z1006,Z1006⟩,⟨Z1659,Z6907,Z1659,Z1659⟩,Z2869⟩,⟨⟨Z398,Z4292,Z398,Z398⟩,⟨Z1182,Z6106,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z7150,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u118 Z3193 118)⟩,⟨⟨Z593,Z4616,Z593,Z593⟩,⟨(R u27 Z1368 27),Z6363,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2157 108),Z7633,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5096,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1540,Z6746,Z1540,Z1540⟩,(R u116 Z2676 116)⟩,⟨⟨Z193,(R Z4020 u8 8),Z193,Z193⟩,⟨(R u116 Z1034 116),Z5982,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1765,Z6971,Z1765,Z1765⟩,(R u121 Z2941 121)⟩,⟨⟨Z459,Z4376,Z459,Z459⟩,⟨Z1210,Z6140,Z1210,Z1210⟩,⟨(R u37 Z1961 37),Z7229,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩,⟨⟨Z630,Z4708,Z630,Z630⟩,⟨(R u91 Z1390 91),Z6456,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7733,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z5418,Z910,Z910⟩,⟨(R u27 Z1565 27),Z6794,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u118 (R u101 Z2729 101) 118)⟩,⟨⟨Z300,Z4066,Z300,Z300⟩,⟨(R u21 Z1096 21),Z6022,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7039,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z2979 121)⟩,⟨⟨Z502,(R Z4460 u124 124),Z502,Z502⟩,⟨(R Z1250 u120 120),Z6199,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2028,Z7312,Z2028,Z2028⟩,Z3357⟩,⟨⟨(R u46 Z680 46),(R Z4785 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1425 91),Z6497,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u47 Z2389 47),Z3591⟩⟩,⟨⟨⟨Z113,Z3866,Z113,Z113⟩,⟨Z936,(R Z5656 u112 112),Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6840,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2810⟩,⟨⟨Z382,Z4168,Z382,Z382⟩,⟨(R u118 Z1139 118),Z6064,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u116 Z1860 116),Z7087,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z546 91),Z4530,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1325,Z6257,Z1325,Z1325⟩,⟨(R u121 Z2096 121),Z7375,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3405⟩,⟨⟨(R Z722 u110 110),(R (R Z4822 u8 8) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1500,Z6562,Z1500,Z1500⟩,Z2551,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z815 80),(R (R Z4869 u8 8) u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1525,Z6721,Z1525,Z1525⟩,Z2587⟩,⟨⟨Z174,(R Z3995 u8 8),Z174,Z174⟩,⟨(R u116 Z1019 116),Z5955,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6918,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z411 1),Z4314,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1194,Z6122,Z1194,Z1194⟩,⟨(R u101 Z1901 101),Z7178,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u80 Z603 80),(R Z4652 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1377 27),Z6368,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u110 110),Z7643,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R Z878 u85 85),Z5115,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1545,Z6753,Z1545,Z1545⟩,(R (R (R u116 Z2694 116) u120 120) u124 124)⟩,⟨⟨Z247,(R Z4026 u8 8),Z247,Z247⟩,⟨(R u21 Z1047 21),Z5987,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1788,Z6980,Z1788,Z1788⟩,(R u121 Z2945 121)⟩,⟨⟨Z469,Z4398,Z469,Z469⟩,⟨(R Z1222 u8 8),Z6170,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z7239,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3323⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4741 u8 8),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z6460,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2320 101),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z5432,Z921,Z921⟩,⟨(R u91 Z1580 91),Z6798,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z326 u5 5),Z4088,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1101 21),Z6038,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1848,Z7044,Z1848,Z1848⟩,(R Z2998 u124 124)⟩,⟨⟨Z508,Z4480,Z508,Z508⟩,⟨Z1254,Z6203,Z1254,Z1254⟩,⟨(R (R Z2035 u8 8) u38 38),Z7334,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3375⟩,⟨⟨(R u46 Z690 46),(R Z4799 u8 8),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u21 Z1449 21),Z6502,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u47 (R Z2404 u45 45) 47),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),(R (R Z5770 u112 112) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1640 80),Z6861,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2819⟩,⟨⟨Z386,Z4224,Z386,Z386⟩,⟨Z1148,Z6068,Z1148,Z1148⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7109,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),(R Z4544 u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1345,Z6285,Z1345,Z1345⟩,⟨(R u121 Z2109 121),Z7504,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3417⟩,⟨⟨(R u47 Z742 47),(R Z4829 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1504,Z6571,Z1504,Z1504⟩,(R Z2565 u52 52),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u80 Z825 80) u112 112),Z4907,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨Z1531,Z6731,Z1531,Z1531⟩,(R Z2619 u52 52)⟩,⟨⟨Z184,(R Z4002 u8 8),Z184,Z184⟩,⟨Z1026,Z5961,Z1026,Z1026⟩,⟨Z1726,Z6923,Z1726,Z1726⟩,(R u57 Z2929 57)⟩,⟨⟨Z429,Z4328,Z429,Z429⟩,⟨(R Z1198 u85 85),Z6130,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z7203,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z607 108),(R Z4672 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1381 91),Z6372,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),Z7658,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,Z5171,Z896,Z896⟩,⟨Z1550,Z6762,Z1550,Z1550⟩,(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4036 u8 8) u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1057 21),Z5992,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1814,Z6990,Z1814,Z1814⟩,(R u57 Z2950 57)⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨Z1229,Z6187,Z1229,Z1229⟩,⟨(R u101 Z1985 101),Z7249,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3331⟩,⟨⟨Z666,(R Z4755 u8 8),Z666,Z666⟩,⟨(R u27 Z1400 27),Z6464,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u46 Z2342 46),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z5443,Z926,Z926⟩,⟨(R u91 Z1590 91),Z6820,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R u118 Z2800 118) u120 120)⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,⟨Z1109,Z6047,Z1109,Z1109⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7058,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z515 27),Z4496,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6227,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2060 u120 120),Z7344,(R Z2060 u120 120),(R Z2060 u120 120)⟩,Z3382⟩,⟨⟨(R u80 Z700 80),(R Z4803 u8 8),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u21 Z1467 21),Z6526,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u57 Z2493 57),Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z5887,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u80 Z1644 80),Z6891,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2832⟩,⟨⟨(R u80 Z390 80),Z4256,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u21 Z1152 21),Z6072,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z7119,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1354,Z6354,Z1354,Z1354⟩,⟨(R u46 Z2124 46),Z7514,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3434⟩,⟨⟨(R u80 Z753 80),(R Z4839 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1508,Z6595,Z1508,Z1508⟩,(R u118 Z2573 118),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z776 u111 111),(R Z4847 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1513,Z6624,Z1513,Z1513⟩,(R u118 (R u116 Z2580 116) 118)⟩,⟨⟨Z161,(R Z3984 u8 8),Z161,Z161⟩,⟨Z995,Z5910,Z995,Z995⟩,⟨(R u128 Z1650 128),Z6903,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R Z2855 u120 120)⟩,⟨⟨Z395,Z4280,Z395,Z395⟩,⟨Z1173,Z6101,Z1173,Z1173⟩,⟨(R u101 Z1893 101),Z7135,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4596 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1363 27),Z6360,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2145 108),Z7531,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z5089,Z830,Z830⟩,⟨Z1537,Z6738,Z1537,Z1537⟩,(R u116 Z2630 116)⟩,⟨⟨Z190,(R Z4008 u8 8),Z190,Z190⟩,⟨(R u116 Z1031 116),Z5974,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1760,Z6950,Z1760,Z1760⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z447 65),Z4364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1205,Z6137,Z1205,Z1205⟩,⟨Z1958,Z7213,Z1958,Z1958⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z619,Z4690,Z619,Z619⟩,⟨(R u91 Z1387 91),Z6450,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2258 108),Z7697,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z5342,Z906,Z906⟩,⟨(R u27 Z1558 27),Z6770,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z296,Z4052,Z296,Z296⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5999,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1822,Z7007,Z1822,Z1822⟩,(R u57 Z2955 57)⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨Z1241,Z6196,Z1241,Z1241⟩,⟨(R u101 Z2000 101),Z7309,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3351⟩,⟨⟨Z677,(R Z4766 u8 8),Z677,Z677⟩,⟨(R u91 Z1421 91),Z6494,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z933,(R Z5601 u112 112),Z933,Z933⟩,⟨(R u91 Z1598 91),Z6831,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R u118 Z2805 118) u120 120)⟩,⟨⟨Z352,Z4156,Z352,Z352⟩,⟨Z1135,Z6061,Z1135,Z1135⟩,⟨Z1857,Z7084,Z1857,Z1857⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z531 27),Z4520,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z6249,Z1307,Z1307⟩,⟨(R u57 Z2080 57),Z7360,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3390⟩,⟨⟨(R u80 Z709 80),(R Z4813 u8 8),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1496,Z6539,Z1496,Z1496⟩,(R u121 Z2532 121),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 Z809 80),(R (R Z4864 u8 8) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1519,Z6717,Z1519,Z1519⟩,(R u118 Z2584 118)⟩,⟨⟨Z165,(R Z3991 u8 8),Z165,Z165⟩,⟨(R Z1011 u52 52),Z5946,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6908,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u80 Z399 80),(R Z4300 u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1183,Z6113,Z1183,Z1183⟩,⟨(R u101 Z1897 101),Z7174,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨(R u80 Z596 80),(R Z4624 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1369 27),Z6364,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2158 108),Z7634,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),(R Z5098 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6748,Z1541,Z1541⟩,(R u116 Z2677 116)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4022 u8 8) u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1035 116),Z5984,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1773,Z6972,Z1773,Z1773⟩,(R u121 Z2942 121)⟩,⟨⟨Z460,Z4380,Z460,Z460⟩,⟨Z1214,Z6161,Z1214,Z1214⟩,⟨(R u37 Z1962 37),Z7230,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3317⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4712 u120 120) u124 124),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1391 91),Z6457,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7739,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z5419,Z911,Z911⟩,⟨(R u27 Z1566 27),Z6795,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u118 (R u101 Z2732 101) 118)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4068,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1097 21),Z6024,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1845,Z7041,Z1845,Z1845⟩,(R u121 Z2980 121)⟩,⟨⟨Z504,Z4464,Z504,Z504⟩,⟨(R Z1251 u120 120),Z6200,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2032 u38 38),Z7318,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3359⟩,⟨⟨(R u46 Z681 46),(R Z4786 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1426 91),Z6498,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u47 Z2392 47),Z3599⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),(R Z5691 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6846,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2811⟩,⟨⟨Z383,Z4184,Z383,Z383⟩,⟨(R u118 Z1140 118),Z6065,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7093,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z6258,Z1329,Z1329⟩,⟨(R u121 Z2100 121),Z7501,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3408⟩,⟨⟨Z724,(R Z4826 u8 8),Z724,Z724⟩,⟨Z1501,Z6564,Z1501,Z1501⟩,Z2561,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3745,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u80 Z817 80),(R Z4874 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1526,Z6722,Z1526,Z1526⟩,Z2594⟩,⟨⟨Z175,(R Z3996 u8 8),Z175,Z175⟩,⟨Z1021,Z5956,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6920,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z415 1),Z4316,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1195 u85 85),Z6125,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1903 101),Z7179,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3211⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4656 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1378 91),Z6369,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z7644,Z2170,Z2170⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5118,Z883,Z883⟩,⟨Z1546,Z6754,Z1546,Z1546⟩,(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4028 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1051 21),Z5988,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1791,Z6982,Z1791,Z1791⟩,(R u57 Z2947 57)⟩,⟨⟨Z471,(R Z4408 u120 120),Z471,Z471⟩,⟨(R Z1224 u8 8),Z6178,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7240,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z3325⟩,⟨⟨Z647,(R (R Z4744 u8 8) u112 112),Z647,Z647⟩,⟨(R u27 Z1397 27),Z6461,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2322 101),Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z5433,Z922,Z922⟩,⟨(R u91 Z1584 91),Z6804,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u118 Z2797 118)⟩,⟨⟨Z332,Z4098,Z332,Z332⟩,⟨(R u21 Z1103 21),Z6040,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1849 108),Z7045,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z509,(R Z4486 u112 112),Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6204,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2044,Z7335,Z2044,Z2044⟩,Z3376⟩,⟨⟨(R u46 Z691 46),(R Z4800 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1450,Z6503,Z1450,Z1450⟩,(R u47 (R Z2406 u45 45) 47),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),(R (R Z5857 u120 120) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1641 128),Z6887,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2824⟩,⟨⟨(R u80 Z387 80),(R Z4228 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u21 Z1149 21),Z6069,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1878 37),Z7110,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z6286,Z1347,Z1347⟩,⟨Z2112,Z7510,Z2112,Z2112⟩,Z3418⟩,⟨⟨(R u47 Z744 47),(R (R Z4834 u8 8) u120 120),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1505,Z6572,Z1505,Z1505⟩,(R u118 (R u116 Z2568 116) 118),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u80 Z826 80) u112 112),Z5065,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1533,Z6732,Z1533,Z1533⟩,(R u116 Z2621 116)⟩,⟨⟨Z185,(R Z4003 u8 8),Z185,Z185⟩,⟨Z1027,Z5962,Z1027,Z1027⟩,⟨(R Z1734 u38 38),Z6924,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),Z4332,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,Z6133,Z1199,Z1199⟩,⟨(R u101 Z1935 101),Z7204,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 Z608 80),(R Z4678 u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1382 91),Z6393,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2200 108),Z7665,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3791,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z898,(R Z5177 u112 112),Z898,Z898⟩,⟨Z1551,Z6765,Z1551,Z1551⟩,(R (R (R u116 Z2699 116) u120 120) u124 124)⟩,⟨⟨Z284,(R (R Z4038 u8 8) u124 124),Z284,Z284⟩,⟨(R u21 Z1060 21),Z5993,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1815,Z6992,Z1815,Z1815⟩,(R u57 Z2951 57)⟩,⟨⟨Z480,Z4428,Z480,Z480⟩,⟨Z1230,Z6189,Z1230,Z1230⟩,⟨(R u101 Z1987 101),Z7255,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3337⟩,⟨⟨Z669,(R Z4756 u8 8),Z669,Z669⟩,⟨(R u27 Z1401 27),Z6485,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u46 Z2345 46),Z3570⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨Z927,(R Z5447 u112 112),Z927,Z927⟩,⟨(R u91 Z1591 91),Z6821,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R u118 Z2801 118) u120 120)⟩,⟨⟨Z347,Z4140,Z347,Z347⟩,⟨Z1112,Z6048,Z1112,Z1112⟩,⟨(R u108 Z1853 108),Z7059,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),(R Z4500 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6237,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2061 u112 112) u120 120),Z7345,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,Z3384⟩,⟨⟨Z702,(R (R Z4806 u8 8) u112 112),Z702,Z702⟩,⟨Z1470,Z6534,Z1470,Z1470⟩,(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z5890,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u80 Z1646 80),Z6892,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2849⟩,⟨⟨Z391,Z4260,Z391,Z391⟩,⟨Z1158,Z6093,Z1158,Z1158⟩,⟨(R u101 Z1889 101),Z7120,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z567,(R Z4576 u120 120),Z567,Z567⟩,⟨Z1355,Z6355,Z1355,Z1355⟩,⟨(R u46 Z2134 46),Z7520,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3436⟩,⟨⟨(R u80 Z755 80),(R Z4840 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1509,Z6596,Z1509,Z1509⟩,(R u118 Z2574 118),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z804 80),(R (R Z4852 u8 8) u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1514,Z6713,Z1514,Z1514⟩,(R u116 Z2581 116)⟩,⟨⟨(R Z162 u8 8),(R Z3986 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1001,Z5919,Z1001,Z1001⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6905,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u80 Z396 80),Z4284,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1180,Z6102,Z1180,Z1180⟩,⟨(R u101 Z1894 101),Z7137,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4598,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1365 27),Z6361,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2147 108),Z7537,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5090,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1538,Z6739,Z1538,Z1538⟩,Z2632⟩,⟨⟨Z191,(R Z4012 u8 8),Z191,Z191⟩,⟨Z1032,Z5976,Z1032,Z1032⟩,⟨Z1761,Z6951,Z1761,Z1761⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4372,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z6138,Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z7227,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z621,(R Z4700 u124 124),Z621,Z621⟩,⟨(R u91 Z1388 91),Z6451,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2264 108),Z7703,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z5348 u120 120),Z908,Z908⟩,⟨(R u27 Z1559 27),Z6771,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z297,Z4060,Z297,Z297⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6000,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1825,Z7014,Z1825,Z1825⟩,(R u121 Z2977 121)⟩,⟨⟨Z497,Z4452,Z497,Z497⟩,⟨Z1244,Z6197,Z1244,Z1244⟩,⟨(R Z2009 u111 111),Z7310,(R Z2009 u111 111),(R Z2009 u111 111)⟩,Z3352⟩,⟨⟨(R u46 Z678 46),(R Z4767 u8 8),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1422 91),Z6495,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,(R Z5610 u112 112),Z934,Z934⟩,⟨Z1606,Z6837,Z1606,Z1606⟩,Z2806⟩,⟨⟨Z380,(R Z4164 u112 112),Z380,Z380⟩,⟨(R u118 Z1136 118),Z6062,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7085,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4524,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1318,Z6250,Z1318,Z1318⟩,⟨(R Z2086 u45 45),Z7362,(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3401⟩,⟨⟨(R u80 Z711 80),(R Z4814 u8 8),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1498 u85 85),Z6540,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2537,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z811 80),(R (R Z4865 u8 8) u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1521,Z6719,Z1521,Z1521⟩,(R u118 Z2585 118)⟩,⟨⟨(R Z166 u8 8),(R Z3992 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1014 u52 52),Z5953,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6909,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z402,(R Z4304 u124 124),Z402,Z402⟩,⟨Z1184,Z6114,Z1184,Z1184⟩,⟨(R u101 Z1898 101),Z7176,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4632,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1371 27),Z6365,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2159 108),Z7635,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z866 65),(R Z5099 u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z6750,Z1543,Z1543⟩,(R u116 Z2683 116)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4023 u8 8) u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1036,Z5985,Z1036,Z1036⟩,⟨Z1786,Z6973,Z1786,Z1786⟩,(R u121 Z2943 121)⟩,⟨⟨Z462,Z4382,Z462,Z462⟩,⟨Z1216,Z6162,Z1216,Z1216⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7236,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z3319⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4716 u120 120),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z6458,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7746,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,Z5421,Z914,Z914⟩,⟨(R u27 Z1570 27),Z6796,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u118 (R u101 Z2734 101) 118)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4072,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1098 21),Z6030,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1846 108),Z7042,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z506,Z4472,Z506,Z506⟩,⟨(R Z1252 u120 120),Z6201,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7332,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3372⟩,⟨⟨Z688,(R Z4787 u8 8),Z688,Z688⟩,⟨(R u91 Z1428 91),Z6499,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u47 Z2401 47),Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R Z5710 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6848,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2813⟩,⟨⟨(R u80 Z384 80),Z4212,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u118 Z1141 118),Z6066,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u108 Z1862 108),Z7107,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z550 91),Z4536,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,Z6261,Z1330,Z1330⟩,⟨(R u121 Z2102 121),Z7502,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3412⟩,⟨⟨(R u47 Z737 47),(R Z4827 u8 8),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1502,Z6569,Z1502,Z1502⟩,(R (R Z2562 u52 52) u54 54),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z820 80),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1528,Z6723,Z1528,Z1528⟩,(R Z2616 u52 52)⟩,⟨⟨Z177,(R Z3998 u8 8),Z177,Z177⟩,⟨(R u116 Z1022 116),Z5957,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6921,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z417 1),Z4320,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1196 u85 85),Z6126,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1904 101),Z7180,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R Z3233 u64 64)⟩,⟨⟨Z605,(R (R Z4664 u112 112) u124 124),Z605,Z605⟩,⟨(R u91 Z1379 91),Z6370,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2181 47),Z7650,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,(R Z5134 u120 120),Z887,Z887⟩,⟨Z1547,Z6755,Z1547,Z1547⟩,(R (R u116 Z2696 116) u120 120)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4032 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1053 21),Z5990,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1812,Z6983,Z1812,Z1812⟩,(R u57 Z2948 57)⟩,⟨⟨Z472,(R Z4412 u124 124),Z472,Z472⟩,⟨(R Z1227 u8 8),Z6185,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7246,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3326⟩,⟨⟨Z648,(R Z4751 u8 8),Z648,Z648⟩,⟨(R u27 Z1398 27),Z6462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2325 u110 110) u111 111),Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,Z5434,Z923,Z923⟩,⟨(R u91 Z1585 91),Z6818,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u118 Z2798 118)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,⟨Z1106,Z6045,Z1106,Z1106⟩,⟨(R u116 Z1850 116),Z7051,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z510,Z4490,Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6225,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2058 u112 112) u120 120),Z7341,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,Z3378⟩,⟨⟨(R u80 Z698 80),(R Z4801 u8 8),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u21 Z1455 21),Z6504,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u47 (R u46 Z2437 46) 47),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z973 91),Z5874,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6889,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2829⟩,⟨⟨(R u80 Z388 80),Z4230,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u21 Z1150 21),Z6070,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1880 37),Z7116,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z558 91),Z4560,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1350,Z6287,Z1350,Z1350⟩,⟨Z2117,Z7512,Z2117,Z2117⟩,Z3432⟩,⟨⟨(R u80 Z751 80),(R Z4837 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1506,Z6593,Z1506,Z1506⟩,(R u116 Z2570 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u80 Z827 80) u112 112),(R Z5066 u112 112),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1534,Z6734,Z1534,Z1534⟩,(R u116 Z2623 116)⟩,⟨⟨Z186,(R Z4004 u8 8),Z186,Z186⟩,⟨(R u116 Z1028 116),Z5965,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1735 u38 38),Z6930,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),Z4336,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1200 u85 85),Z6134,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z7205,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4680 u120 120),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1383 91),Z6394,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z7688,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,Z5313,Z901,Z901⟩,⟨Z1552,Z6767,Z1552,Z1552⟩,Z2700⟩,⟨⟨Z287,(R (R Z4040 u8 8) u124 124),Z287,Z287⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5994,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1817,Z6993,Z1817,Z1817⟩,(R u57 Z2952 57)⟩,⟨⟨Z481,Z4436,Z481,Z481⟩,⟨Z1232,Z6190,Z1232,Z1232⟩,⟨(R u101 Z1988 101),Z7257,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3339⟩,⟨⟨Z670,(R Z4757 u8 8),Z670,Z670⟩,⟨(R u27 Z1402 27),Z6486,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u46 Z2348 46),Z3572⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z930,(R Z5450 u120 120),Z930,Z930⟩,⟨(R u91 Z1592 91),Z6827,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u118 Z2802 118) u120 120)⟩,⟨⟨Z348,Z4148,Z348,Z348⟩,⟨Z1132,Z6054,Z1132,Z1132⟩,⟨(R u116 Z1854 116),Z7060,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z522 27),(R Z4504 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6238,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2062 u112 112) u120 120),Z7351,(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,Z3385⟩,⟨⟨Z703,(R Z4807 u8 8),Z703,Z703⟩,⟨Z1476,Z6536,Z1476,Z1476⟩,(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨Z139,(R Z3976 u8 8),Z139,Z139⟩,⟨Z985,Z5898,Z985,Z985⟩,⟨(R u128 Z1647 128),Z6893,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2850⟩,⟨⟨Z392,Z4264,Z392,Z392⟩,⟨(R u21 Z1160 21),Z6094,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1890 101),Z7126,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z579,(R Z4580 u124 124),Z579,Z579⟩,⟨Z1356,Z6357,Z1356,Z1356⟩,⟨(R u46 Z2135 46),Z7522,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3437⟩,⟨⟨(R u80 Z758 80),(R (R Z4842 u8 8) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1510,Z6621,Z1510,Z1510⟩,Z2577,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34137 ok34137)
