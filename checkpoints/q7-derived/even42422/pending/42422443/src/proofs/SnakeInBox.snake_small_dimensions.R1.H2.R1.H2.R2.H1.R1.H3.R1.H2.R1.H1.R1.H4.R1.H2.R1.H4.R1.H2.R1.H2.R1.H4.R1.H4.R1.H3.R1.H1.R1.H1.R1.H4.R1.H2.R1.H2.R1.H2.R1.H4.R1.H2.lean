import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s33999 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 3288670217) (lf 9371954898024021098554) (lf 3288670217) (lf 3288670217)) (node (lf 125908377215173) (lf 8191147080333092323342) (lf 125908377215173) (lf 125908377215173)) (lf 16040943843)) (node (node (lf 97317584773257) (lf 837764098355052588) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 806232303759261710) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 8707863086577828479002) (lf 51132995625029) (lf 51132995625029)) (lf 8657969233)) (node (node (lf 405355854314045467) (lf 9150359765465805717532) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8120705081) (lf 1153024870713393212) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 9445804919216218685488) (lf 1810525) (lf 1810525)) (lf 1153058410315284664)) (node (node (lf 8191210140627843104918) (lf 8855392010868080934952) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 9445426594857286320136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101304993) (lf 2105473))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 12550791331) (lf 9298239982621621616704) (lf 12550791331) (lf 12550791331)) (node (lf 5436416009) (lf 999877188910710798) (lf 5436416009) (lf 5436416009)) (lf 139104127639781)) (node (node (lf 14295474323) (lf 1080969473349779520) (lf 14295474323) (lf 14295474323)) (node (lf 132503030833321) (lf 1153019920428040206) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007206597) (lf 9445579730438756728864) (lf 134705007206597) (lf 134705007206597)) (lf 2023669)) (node (node (lf 51129505521691) (lf 8412580074508629049372) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819341499) (lf 135804450734160) (lf 12819341499) (lf 12819341499)) (node (lf 139103053717709) (lf 8781650081564498575420) (lf 139103053717709) (lf 139103053717709)) (lf 68727731888189)) (node (node (lf 432380750814494748) (lf 9150395803058917769260) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 17114341567) (lf 8781442887394336833544) (lf 17114341567) (lf 17114341567)) (lf 827461) (lf 70926889394241))) (node (node (node (lf 21991843241990) (lf 1080969471201927232) (lf 21991843241990) (lf 21991843241990)) (node (lf 7315365933) (lf 9298240000213807661152) (lf 7315365933) (lf 7315365933)) (node (lf 14832738501) (lf 7231844337501482516506) (lf 14832738501) (lf 14832738501)) (lf 4649083970763082219598)) (node (node (lf 10671546515) (lf 1144046256412147824) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 98417028759584) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 8707863089876363362336) (lf 16711868629) (lf 16711868629)) (lf 2007157)) (node (node (lf 121508719763613) (lf 9150666010240467468316) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 999920075568562268) (lf 68723570860085) (lf 68723570860085)) (node (lf 3542202753600629358622) (lf 9445732872617296904260) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 141304224719037)) (node (node (lf 8264866511433774596240) (lf 8855446056262632734764) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862469153) (lf 999873890375827464) (lf 70922862469153) (lf 70922862469153)) (lf 8121016421) (lf 9482770506747171569856))) (node (node (node (lf 25290780827654) (lf 864777999537930270) (lf 25290780827654) (lf 25290780827654)) (node (lf 11879702695) (lf 806232303356608520) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 8117414153830718210074) (lf 16040714383) (lf 16040714383)) (lf 7584211053)) (node (node (lf 10805780631) (lf 9371657643955939688476) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 96765009854512) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 8781532981377116962864) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16443547829)) (node (node (lf 88521357615247) (lf 8264916056523206393896) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 6936615357632695353352) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329681) (lf 9445732885811436437596) (lf 70925010329681) (lf 70925010329681)) (lf 70927023726655)) (node (node (lf 54979071410210) (lf 9150449850652492824628) (lf 54979071410210) (lf 54979071410210)) (node (lf 141300197695649) (lf 7231817309306648477710) (lf 141300197695649) (lf 141300197695649)) (lf 8121098281) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (node (lf 3288670217) (lf 9371846814931498893376) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276696404100) (lf 7231970431693979353102) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2056427)) (node (node (lf 96767761850510) (lf 1080958478233501740) (lf 96767761850510) (lf 96767761850510)) (node (lf 62126769446953) (lf 1112496869630050318) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804051) (lf 6936768493214165762080) (lf 14832804051) (lf 14832804051)) (lf 141303419363565)) (node (node (lf 120407194837147) (lf 8855220867485170778140) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 135802840023108) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 8707746011679214305340) (lf 68725987057693) (lf 68725987057693)) (lf 8255266875)) (node (node (lf 1318945) (lf 9371954888128416448552) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 720650712538939400) (lf 1564735) (lf 1564735)) (lf 15504023779) (lf 70927023841345))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 128655344107682) (lf 9372081002112122585152) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 8191345238716696985614) (lf 13490495625) (lf 13490495625)) (lf 139104127590573)) (node (node (lf 14295670941) (lf 1008916277358231624) (lf 14295670941) (lf 14295670941)) (node (lf 132503030800529) (lf 882803943590625306) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 8707745996286051516448) (lf 1761367) (lf 1761367)) (lf 2007219)) (node (node (lf 4093911069) (lf 9371810766343270563868) (lf 4093911069) (lf 4093911069)) (node (lf 138001394393243) (lf 135804584968272) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 9445804925813288452156) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68727329366109)) (node (node (lf 123705863954589) (lf 8264979109117012951084) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 8117414143935113560072) (lf 12819226783) (lf 12819226783)) (lf 134156258156770) (lf 70926084087873))) (node (node (node (lf 92918464454791) (lf 774704907478728732) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812916909) (lf 8855473108646722584676) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 8707583863400931000346) (lf 1695823) (lf 1695823)) (lf 140203907735787)) (node (node (lf 1253401) (lf 7084252369413516525592) (lf 1253401) (lf 1253401)) (node (lf 11363716799950966136882) (lf 1112511164489383968) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430052505) (lf 9445795903220870905888) (lf 14430052505) (lf 14430052505)) (lf 8389566549)) (node (node (lf 18144022454287) (lf 9372062967922403770396) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 1062970466325332060) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 999920069864292432) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527069)) (node (node (lf 8265006124671490523280) (lf 8855464070661142249516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691421857) (lf 8191345235418162102280) (lf 106115691421857) (lf 106115691421857)) (lf 7584145481) (lf 3514795))) (node (node (node (lf 351306061715726342) (lf 1026907586123563038) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 97318524477583) (lf 1112496869227397128) (lf 97318524477583) (lf 97318524477583)) (node (lf 504455940260085832) (lf 8191237158922709663770) (lf 504455940260085832) (lf 504455940260085832)) (lf 8657969263)) (node (node (lf 1319065) (lf 7084306414808068325404) (lf 1319065) (lf 1319065)) (node (lf 1564839) (lf 1112511165563125808) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 1062946276331094064) (lf 8255168603) (lf 8255168603)) (lf 1040503)) (node (node (lf 122606352326807) (lf 9150368779262130241576) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 8190993954647226564616) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 8781713150650979549278) (lf 53332555735073) (lf 53332555735073)) (lf 141304358985951)) (node (node (lf 3154436131) (lf 9150593965840568942644) (lf 3154436131) (lf 3154436131)) (node (lf 9445602264933595545760) (lf 6936696425724523053070) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 540493534781308968) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 9371909865326282195008) (lf 101166882300070) (lf 101166882300070)) (node (lf 117661570236550) (lf 9445579720543152078862) (lf 117661570236550) (lf 117661570236550)) (lf 68726792478821)) (node (node (lf 1812127763) (lf 864790094165835828) (lf 1812127763) (lf 1812127763)) (node (lf 504438345926295596) (lf 135799216144398) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 14832804051) (lf 8191147090228696973344) (lf 14832804051) (lf 14832804051)) (lf 140753663541484)) (node (node (lf 837756402579759250) (lf 8855247889082935050268) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 999906877402497092) (lf 12416524441) (lf 12416524441)) (node (lf 558499136593936412) (lf 999902477678149692) (lf 558499136593936412) (lf 558499136593936412)) (lf 16980598971)) (node (node (lf 35736342749209) (lf 8855473075661373751336) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 8781370829800298774536) (lf 8523358271) (lf 8523358271)) (lf 15504007331) (lf 70927023743073))) (node (node (node (lf 11208302727) (lf 105562780491840) (lf 11208302727) (lf 11208302727)) (node (lf 401453) (lf 9150611991234194735176) (lf 401453) (lf 401453)) (node (lf 58280156708930) (lf 8707863079980758712334) (lf 58280156708930) (lf 58280156708930)) (lf 9298240007368015970476)) (node (node (lf 954862087250788484) (lf 1026943870007279712) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8855234388183685070992) (lf 135800021450778) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038163) (lf 999887084515360800) (lf 14967038163) (lf 14967038163)) (lf 2023603)) (node (node (lf 10805813403) (lf 9150548916650155622428) (lf 10805813403) (lf 10805813403)) (node (lf 9224227824150620029082) (lf 135805524607056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976408625308) (lf 1071964470836330564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237)) (node (node (lf 88521223381137) (lf 8265006130714777223212) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862583869) (lf 9445579717244617195528) (lf 70922862583869) (lf 70922862583869)) (lf 1892455) (lf 141304358969537))) (node (node (node (lf 110512261177481) (lf 954848892573876252) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060967) (lf 9298276037806919712880) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449862223) (lf 7231916395095520575514) (lf 7449862223) (lf 7449862223)) (lf 140203773485287)) (node (node (lf 1261025489527685128) (lf 8264898033328603856920) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1098981675520925874) (lf 1071955128343183392) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 8191201142220318539824) (lf 16711852185) (lf 16711852185)) (lf 16980582645)) (node (node (lf 52231030448159) (lf 7084360459103108497438) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723839311917) (lf 1062971569863491678) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 1062971565098647632) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 1368227) (lf 9372080991117006307372) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 8707863076682223829000) (lf 141300197744801) (lf 141300197744801)) (lf 6912811049) (lf 3408153))) (node (node (node (lf 783713206245908614) (lf 900812294115098664) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 135798813491208) (lf 131403519221903) (lf 131403519221903)) (node (lf 61579094270024) (lf 990876586591518746) (lf 61579094270024) (lf 61579094270024)) (lf 70926084202545)) (node (node (lf 101715631349897) (lf 9150341751067296202780) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 1153019922709741616) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 8707854091473201627184) (lf 16846135515) (lf 16846135515)) (lf 2089207)) (node (node (lf 87421577519247) (lf 8265006128515753967656) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 6493947543058389352456) (lf 139101174472885) (lf 139101174472885)) (lf 12987084341976316379168) (lf 140204578824415)) (node (node (lf 15503532199) (lf 8265006138411358617658) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 8191075022739054264334) (lf 565315) (lf 565315)) (lf 8255283307) (lf 3440955)))) (node (node (node (node (lf 89070240841860) (lf 3539315) (lf 89070240841860) (lf 89070240841860)) (node (lf 101166882300040) (lf 9298167925027583557696) (lf 101166882300040) (lf 101166882300040)) (node (lf 1646665) (lf 8707745986390446866446) (lf 1646665) (lf 1646665)) (lf 504463088763568172)) (node (node (lf 1728659) (lf 1008908580776837178) (lf 1728659) (lf 1728659)) (node (lf 132503030849705) (lf 1112511163281424398) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810645) (lf 846764696245076000) (lf 1810645) (lf 1810645)) (lf 140753663525040)) (node (node (lf 981886983952621714) (lf 9150422815860589019164) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 1071964475467087940) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 8191345264005464424508) (lf 139103053766869) (lf 139103053766869)) (lf 16846119099)) (node (node (lf 53330676293661) (lf 8855220876281263800364) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 792708306576998408) (lf 8523341871) (lf 8523341871)) (lf 7852630117) (lf 70926889590881))) (node (node (node (lf 1171591) (lf 1080950779504255006) (lf 1171591) (lf 1171591)) (node (lf 7315267629) (lf 9298239987019668127816) (lf 7315267629) (lf 7315267629)) (node (lf 1794255) (lf 9445795893325266255886) (lf 1794255) (lf 1794255)) (lf 69826572574827)) (node (node (lf 1677910023) (lf 1144037460319125600) (lf 1677910023) (lf 1677910023)) (node (lf 434227) (lf 806241101060374560) (lf 434227) (lf 434227)) (node (lf 1761431) (lf 8191345248612301635616) (lf 1761431) (lf 1761431)) (lf 1859795)) (node (node (lf 14832345243) (lf 9150593952646429409308) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026781) (lf 140749501890640) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 8781641078763290329156) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180221)) (node (node (lf 106113677861009) (lf 8412616112101741101100) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221944865) (lf 8707745983091911983112) (lf 35738221944865) (lf 35738221944865)) (lf 15504007335) (lf 141304224686273))) (node (node (node (lf 7379454317793297612932) (lf 1134992877669023772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 806222407751811080) (lf 61027123585039) (lf 61027123585039)) (node (lf 1958095) (lf 8707655920994969059354) (lf 1958095) (lf 1958095)) (lf 8855513644349823500462)) (node (node (lf 10805780631) (lf 8855337958876459368472) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 1112492473865175088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 882802289357127728) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980549861)) (node (node (lf 52228882882575) (lf 8855337962174994251806) (lf 52228882882575) (lf 52228882882575)) (node (lf 4575080794195117834268) (lf 1071986465699643500) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 1843297) (lf 1153051255569743952) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 6778429485) (lf 9150422829054728552500) (lf 6778429485) (lf 6778429485)) (node (lf 141300197728433) (lf 9445795890026731372552) (lf 141300197728433) (lf 141300197728433)) (lf 8121000009) (lf 3359023))) (node (node (node (lf 927837191354310790) (lf 1116985076229275688) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452239) (lf 1112518859460280328) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 1153006175592775706) (lf 14295916691) (lf 14295916691)) (lf 7584194609)) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 103362079621180) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 8781650074967428808752) (lf 14967070875) (lf 14967070875)) (lf 13872528070710259515448)) (node (node (lf 122606218043535) (lf 8486403086197690269736) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 8117261021547782684680) (lf 139100905971885) (lf 139100905971885)) (lf 17248821471) (lf 9445881521099734106302)) (node (node (lf 15503515783) (lf 9150449853951027707962) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 6936768483318561112078) (lf 55531042054213) (lf 55531042054213)) (lf 16040960235) (lf 3440961))))) (node (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 401449) (lf 9372026955618059157562) (lf 401449) (lf 401449)) (node (lf 1026937276964864197) (lf 8707655914397899292686) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16846282987)) (node (node (lf 792721505079378056) (lf 900814493138354220) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 35737416622121) (lf 806241099852414990) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 8781650062872800903194) (lf 64327672045637) (lf 64327672045637)) (lf 8657969201)) (node (node (lf 405355854179819538) (lf 9371720694350722990108) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 3825541145) (lf 107757508788275) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 882808886426894396) (lf 68725987057755) (lf 68725987057755)) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 8412724196293774934056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 6493974564656153624584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 141302345474209) (lf 70927023841401))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 102266259734690) (lf 9372026958916594040896) (lf 102266259734690) (lf 102266259734690)) (node (lf 1646789) (lf 1062927584633421838) (lf 1646789) (lf 1646789)) (lf 132507057823917)) (node (node (lf 10537345157) (lf 1116998270368809024) (lf 10537345157) (lf 10537345157)) (node (lf 106114751766673) (lf 806232304564568090) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 882793493264105504) (lf 14832804037) (lf 14832804037)) (lf 2056437)) (node (node (lf 4093878299) (lf 8486367050803601473564) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 122052099571763) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510330736797) (lf 9445732868219250393148) (lf 121510330736797) (lf 121510330736797)) (lf 70926889492573)) (node (node (lf 432380750814478360) (lf 9297969755648862617644) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 12819325103) (lf 9445525674049088651272) (lf 12819325103) (lf 12819325103)) (lf 7315693637) (lf 70926621089889))) (node (node (node (lf 39584029286406) (lf 1080987063388209219) (lf 39584029286406) (lf 39584029286406)) (node (lf 12685025453) (lf 9372026976508780085344) (lf 12685025453) (lf 12685025453)) (node (lf 15906480325) (lf 720660608143589402) (lf 15906480325) (lf 15906480325)) (lf 4132570630350539702318)) (node (node (lf 10671546503) (lf 1135043455203901560) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 87968916832288) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 8781650066171335786528) (lf 14430150809) (lf 14430150809)) (lf 8389599349)) (node (node (lf 14832607389) (lf 9298239962830412316700) (lf 14832607389) (lf 14832607389)) (node (lf 33539064438813) (lf 999920071542030428) (lf 33539064438813) (lf 33539064438813)) (node (lf 4649011904371877396510) (lf 8781713136357328388164) (lf 4649011904371877396510) (lf 4649011904371877396510)) (lf 141304224653533)) (node (node (lf 8265006124671624773784) (lf 9150593961442522431532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 1062924286098538504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 6913040457) (lf 9482770506746634698944))) (node (node (node (lf 42882966872070) (lf 900806796556959774) (lf 42882966872070) (lf 42882966872070)) (node (lf 12819243183) (lf 806241099449761800) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 8707709964190497603610) (lf 53331750412361) (lf 53331750412361)) (lf 70926084202605)) (node (node (lf 10268893321) (lf 6346436651858344083484) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 135801497845808) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 9445615768031868780592) (lf 1794139) (lf 1794139)) (lf 16443416757)) (node (node (lf 105014166282395) (lf 8412490009113151242280) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 7231763262812585050120) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 8781713149551467921500) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634747966)) (node (node (lf 54979071410216) (lf 9298023803242437673012) (lf 54979071410216) (lf 54979071410216)) (node (lf 141300197630113) (lf 693632413309550606) (lf 141300197630113) (lf 141300197630113)) (lf 7583899689) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 8265096213702441074752) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276964839556) (lf 846754800640425998) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941613)) (node (node (lf 792721505079378056) (lf 1135001673762045996) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 288257317273960488) (lf 78070694699022) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 14295916741) (lf 7231916398394055458848) (lf 14295916741) (lf 14295916741)) (lf 132507192107185)) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 990899682174271556) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8781532987974186729532) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 18144022470681) (lf 8486529186987256873000) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 8117288043145546956808) (lf 4362592315) (lf 4362592315)) (lf 15772459235) (lf 70927023808625))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124066) (lf 8855446071655795523656) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 8707854072781503954958) (lf 745551) (lf 745551)) (lf 9298240007368016167116)) (node (node (lf 810733705035399300) (lf 1080973871396290632) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132504104607889) (lf 84667764465690) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672278) (lf 8781532972581023940640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056439)) (node (node (lf 6241394717) (lf 8855337961075482624028) (lf 6241394717) (lf 6241394717)) (node (lf 12819325083) (lf 129749620490291) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 990899676335702084) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68726792364093)) (node (node (lf 88521357598865) (lf 9150422824656682041388) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325167) (lf 8191201120230085984264) (lf 17114325167) (lf 17114325167)) (lf 129757741859012) (lf 141304359002361))) (node (node (node (lf 92918464454789) (lf 810733704497758236) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989985965) (lf 9150621013826612281444) (lf 129754989985965) (lf 129754989985965)) (node (lf 6376005711) (lf 8781370839695903424538) (lf 6376005711) (lf 6376005711)) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 8264843990133075312664) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685090997) (lf 1062937480237834272) (lf 12685090997) (lf 12685090997)) (node (lf 15101239497) (lf 7231970450385677025328) (lf 15101239497) (lf 15101239497)) (lf 8389566517)) (node (node (lf 52229017165851) (lf 9372080982320913285148) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 1071977669606621276) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 1062970465587003472) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 141300197744829) (lf 8707854069482969071624) (lf 141300197744829) (lf 141300197744829)) (lf 7584145449) (lf 3547567))) (node (node (node (lf 87420906365063) (lf 1080950781652107294) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 74772159815688) (lf 131403519221927) (lf 131403519221927)) (node (lf 52781994590280) (lf 8707745992987516633114) (lf 52781994590280) (lf 52781994590280)) (lf 7584211025)) (node (node (lf 12416393353) (lf 8264898035527627112476) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 1062947930162167856) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 1071953475720052784) (lf 6376087579) (lf 6376087579)) (lf 974951)) (node (node (lf 105014166282383) (lf 6862999535715749363752) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 8707502788712033533960) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313249) (lf 9445795937305731367006) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887647)) (node (node (lf 3763342978612457652230) (lf 9371954894725486215220) (lf 3763342978612457652230) (lf 3763342978612457652230)) (node (lf 9445602264933595480224) (lf 7231844330904412749838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1925227) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 96768366002312) (lf 8412724209487914467392) (lf 96768366002312) (lf 96768366002312)) (node (lf 126457663258758) (lf 882783597659455502) (lf 126457663258758) (lf 126457663258758)) (lf 68727060930661)) (node (node (lf 5570256915) (lf 1008905282241953844) (lf 5570256915) (lf 5570256915)) (node (lf 504438345926279208) (lf 990890333842407438) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 14295916741) (lf 8707655924293503942688) (lf 14295916741) (lf 14295916741)) (lf 132507124990128)) (node (node (lf 981871590655615122) (lf 9150395794262824747036) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 1112511166905303108) (lf 16711622825) (lf 16711622825)) (node (lf 558497487125119004) (lf 1062952873400860732) (lf 558497487125119004) (lf 558497487125119004)) (lf 17114816747)) (node (node (lf 53328528793625) (lf 9150620980841263448104) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 9445453616455050592264) (lf 4228341807) (lf 4228341807)) (lf 1053968771944571042) (lf 70927023743041))) (node (node (node (lf 1122439) (lf 131951059927107) (lf 1122439) (lf 1122439)) (node (lf 7315267629) (lf 8855473093253559795784) (lf 7315267629) (lf 7315267629)) (node (lf 1695949) (lf 8781650056275731136526) (lf 1695949) (lf 1695949)) (lf 9298226494919463764140)) (node (node (lf 954862087519223940) (lf 1080987065535823968) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8855301943827497320592) (lf 1062947928685772826) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761491) (lf 1062937480238071840) (lf 1761491) (lf 1761491)) (lf 2056419)) (node (node (lf 103914654638235) (lf 9371909845535072895004) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548349) (lf 130853897093200) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1153029265336959044) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 106113677893777) (lf 8855301941074556616748) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 882780299124572168) (lf 35738356162593) (lf 35738356162593)) (lf 7449927719) (lf 141304358904033))) (node (node (node (lf 6198790635083801870468) (lf 1008892088102420508) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 9372063014101892137072) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 792718202181648410) (lf 6375989263) (lf 6375989263)) (lf 131407411994799)) (node (node (lf 1261038684137005078) (lf 8855193843688383250456) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516153) (lf 846773490995847216) (lf 516153) (lf 516153)) (node (lf 16711950537) (lf 8707709976285125509168) (lf 16711950537) (lf 16711950537)) (lf 16712114405)) (node (node (lf 52228882915351) (lf 8265006123018195828766) (lf 52228882915351) (lf 52228882915351)) (node (lf 33538661785629) (lf 1062971565836959838) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 1071978764487606352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 1859747) (lf 8855337970971087274030) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 8781650052977196253192) (lf 106115557171361) (lf 106115557171361)) (lf 8121098341) (lf 3424537))) (node (node (node (lf 927828394321764486) (lf 1008898685172187176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11745419407) (lf 990890333439754248) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 999883785980477466) (lf 5839167571) (lf 5839167571)) (lf 62129856716849)) (node (node (lf 10805780617) (lf 9297915703657241051164) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 882808893070671932) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8781641067768174051376) (lf 14832853147) (lf 14832853147)) (lf 2023655)) (node (node (lf 105014032031887) (lf 8855301938875533361192) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557073053) (lf 6936669400828223897608) (lf 106115557073053) (lf 106115557073053)) (lf 15101321437) (lf 140204578824383)) (node (node (lf 11745419427) (lf 8412580091001303466042) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 8707583856803861233678) (lf 680003) (lf 680003)) (lf 7449960547) (lf 3522875)))) (node (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 12550791341) (lf 9371954901322555981888) (lf 12550791341) (lf 12550791341)) (node (lf 5436416069) (lf 8781532962685419290638) (lf 5436416069) (lf 5436416069)) (lf 558507933760831532)) (node (node (lf 10403111059) (lf 1080966174814896186) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783057) (lf 1062947927880466446) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 8117414157129253093408) (lf 16443416773) (lf 16443416773)) (lf 1007733)) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051482) (lf 1153029268759904324) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103053766813) (lf 8707854098070271393852) (lf 139103053766813) (lf 139103053766813)) (lf 9372081034554964132026)) (node (node (lf 53330676293657) (lf 6862999537914772619308) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 8117360100739585015816) (lf 12953575611) (lf 12953575611)) (lf 7315693637) (lf 70926889590849))) (node (node (node (lf 1237127) (lf 864783491928686632) (lf 1237127) (lf 1237127)) (node (lf 499757) (lf 9372026963314640552008) (lf 499757) (lf 499757)) (node (lf 1925327) (lf 9445804900524521013262) (lf 1925327) (lf 1925327)) (lf 62129856929839)) (node (node (lf 5838675991) (lf 1080989264559079524) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 882803943993278496) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 8707854082677108604960) (lf 14967038163) (lf 14967038163)) (lf 1859763)) (node (node (lf 121508719730843) (lf 9371954881531346681884) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 140746079264848) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 9445723865418042146884) (lf 69825364451359) (lf 69825364451359)) (lf 139105067049149)) (node (node (lf 123705863905425) (lf 8855337969871575646252) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862567473) (lf 8781532959386884407304) (lf 70922862567473) (lf 70922862567473)) (lf 16040911015) (lf 141303956119745))) (node (node (node (lf 7379454317793767399558) (lf 756691608480841758) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567662002214) (lf 1112467182413004808) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695887) (lf 8781442897289941483546) (lf 1695887) (lf 1695887)) (lf 9372026984762365821102)) (node (node (lf 10268893321) (lf 8855464059666025971736) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 882803945067020336) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 8117450194722365145136) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980549845)) (node (node (lf 52231030431759) (lf 8855446048566051340318) (lf 52231030431759) (lf 52231030431759)) (node (lf 4575067281746565627932) (lf 5682236760618164142088) (lf 4575067281746565627932) (lf 4575067281746565627932)) (node (lf 53332690051153) (lf 1153052355081388112) (lf 53332690051153) (lf 53332690051153)) (lf 9445872510601273245884)) (node (node (lf 28590255439906) (lf 9297996781644673400884) (lf 28590255439906) (lf 28590255439906)) (node (lf 141300197728417) (lf 9445804897225986129928) (lf 141300197728417) (lf 141300197728417)) (lf 8120999977) (lf 3408175))) (node (node (node (lf 88520417992841) (lf 1134999474738790440) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384938639) (lf 1071955126732570632) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 8191345245313766752282) (lf 14698602707) (lf 14698602707)) (lf 70926084186193)) (node (node (lf 32437673631771) (lf 8264916049926136627228) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 135802303152188) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 9445732861622180626480) (lf 14698569883) (lf 14698569883)) (lf 17249018101)) (node (node (lf 122608365592719) (lf 8855337967672552390696) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 8191047997842755108872) (lf 139100905906333) (lf 139100905906333)) (lf 15101321377) (lf 9445881521099733975230)) (node (node (lf 1384489) (lf 9298023806540972556346) (lf 1384489) (lf 1384489)) (node (lf 46184320770114) (lf 7231916388498450808846) (lf 46184320770114) (lf 46184320770114)) (lf 15906726115) (lf 3522881))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 335881) (lf 8265042170506912530496) (lf 335881) (lf 335881)) (node (lf 954875284611965060) (lf 8781442890692871716878) (lf 954875284611965060) (lf 954875284611965060)) (lf 1958123)) (node (node (lf 87970662170760) (lf 1008900884195442732) (lf 87970662170760) (lf 87970662170760)) (node (lf 62125695688745) (lf 1112485874513608718) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287651155091538) (lf 9445732849527552720922) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 7583965233)) (node (node (lf 405355854314037266) (lf 7084333436405832597532) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 12953526453) (lf 107764152664132) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 8117450201319434911804) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675)) (node (node (lf 8191210140627843072142) (lf 8855446054063609479208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 6936696422425988169736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17248821409) (lf 70927023841393))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 128654538801314) (lf 9298276011418640646208) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490495625) (lf 1071934784022380558) (lf 13490495625) (lf 13490495625)) (lf 139104396091565)) (node (node (lf 12147990681) (lf 1135012668878323776) (lf 12147990681) (lf 12147990681)) (node (lf 132503030833297) (lf 1112477079225761818) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443482325) (lf 8117450185926272122912) (lf 16443482325) (lf 16443482325)) (lf 2007267)) (node (node (lf 6241361947) (lf 8855301932278463594524) (lf 6241361947) (lf 6241361947)) (node (lf 12685107355) (lf 122057803939920) (lf 12685107355) (lf 12685107355)) (node (lf 139103053652125) (lf 8781713131959281877052) (lf 139103053652125) (lf 139103053652125)) (lf 70926889492541)) (node (node (lf 88521357631633) (lf 9371756731943835041836) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325087) (lf 7231970428395444469768) (lf 12819325087) (lf 12819325087)) (lf 130307497681093) (lf 70926621089857))) (node (node (node (lf 39585103028230) (lf 711654512695427100) (lf 39585103028230) (lf 39585103028230)) (node (lf 15906250925) (lf 9298276029010826690656) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 8117288053041151606810) (lf 15906611405) (lf 15906611405)) (lf 4649083970763082022958)) (node (node (lf 14429708439) (lf 1144050654458658936) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 135800424103968) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 9445732852826087604256) (lf 15101255881) (lf 15101255881)) (lf 8121131061)) (node (node (lf 990895282853224602) (lf 9372026939125384740892) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860077) (lf 1112511168515915868) (lf 68723570860077) (lf 68723570860077)) (node (lf 4649011904371877330974) (lf 9445795923012080205892) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 141304224653501)) (node (node (lf 8265006124671624773776) (lf 9298167914032467279916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241696) (lf 1071931485487497224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 6913040425) (lf 9482770504547611443392))) (node (node (node (lf 42884040613894) (lf 954849992085504030) (lf 42884040613894) (lf 42884040613894)) (node (lf 11879702671) (lf 1112485874110955528) (lf 11879702671) (lf 11879702671)) (node (lf 62128917192783) (lf 882790194729222170) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257)) (node (node (lf 10805780617) (lf 6420223628153316507676) (lf 10805780617) (lf 10805780617)) (node (lf 1466535) (lf 990890336124108848) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 990888681219424304) (lf 6376104027) (lf 6376104027)) (lf 9298276040562678857908)) (node (node (lf 122606352326811) (lf 8855211866882985787432) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 639585919246123016) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329633) (lf 9445795936206219739228) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634616894)) (node (node (lf 3154452519) (lf 9371810779537410097204) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 8191048001141289992206) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8120770601) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 9371900858127027437632) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503909065) (lf 8191201123528620867598) (lf 15503909065) (lf 15503909065)) (lf 62129722712165)) (node (node (lf 96767761850504) (lf 1080959577745129518) (lf 96767761850504) (lf 96767761850504)) (node (lf 4132358929828213522472) (lf 98415820800014) (lf 4132358929828213522472) (lf 4132358929828213522472)) (node (lf 1745107) (lf 792721500716531744) (lf 1745107) (lf 1745107)) (lf 141303419363505)) (node (node (lf 102815008776339) (lf 7084360458003596869660) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526425) (lf 999906875724562483) (lf 12953526425) (lf 12953526425)) (node (lf 558499136593936468) (lf 9445615774628938547260) (lf 558499136593936468) (lf 558499136593936468)) (lf 16980599019)) (node (node (lf 35736342749213) (lf 8855464068462118993960) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 8191075019440519381000) (lf 4362592303) (lf 4362592303)) (lf 15369789603) (lf 70927023808609))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 8486529204579442917448) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8781641049076476379150) (lf 876623) (lf 876623)) (lf 9298240007368016167084)) (node (node (lf 954848893111255172) (lf 1080980468466057300) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 7084346957107568115856) (lf 98416626106394) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1540295949585891350) (lf 9445615759235775758368) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2023651)) (node (node (lf 51131384602653) (lf 8855392004271011168284) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845889723) (lf 129754385449040) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811278492) (lf 999906875724660804) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852675792889672658419772)) (node (node (lf 106113677910161) (lf 9297996777246626889772) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 8707709954294892953608) (lf 17114325151) (lf 17114325151)) (lf 134155788370116) (lf 141304359002305))) (node (node (node (lf 92919001391241) (lf 837755302262030364) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9445453626350655242266) (lf 7449747535) (lf 7449747535)) (lf 132507192058031)) (node (node (lf 31338296188937) (lf 8855139800492854706200) (lf 31338296188937) (lf 31338296188937)) (node (lf 16443187381) (lf 1062947929088426016) (lf 16443187381) (lf 16443187381)) (node (lf 16711950549) (lf 846773492338098224) (lf 16711950549) (lf 16711950549)) (lf 7852564565)) (node (node (lf 52229017165847) (lf 8412490003615593103390) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311925) (lf 1112519964609069148) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 1071977664975962192) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965)) (node (node (lf 319523) (lf 9298239971626505338924) (lf 319523) (lf 319523)) (node (lf 106115691323553) (lf 8781641045777941495816) (lf 106115691323553) (lf 106115691323553)) (lf 8121016393) (lf 3383707))) (node (node (node (lf 96217938927759) (lf 774711504548495400) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 98415418146824) (lf 105015240155279) (lf 105015240155279)) (node (lf 61578087612488) (lf 8781532969282489057306) (lf 61578087612488) (lf 61578087612488)) (lf 7584210993)) (node (node (lf 1253513) (lf 8412471988117571960860) (lf 1253513) (lf 1253513)) (node (lf 2023615) (lf 1112518862144634928) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 1153018270220681264) (lf 14967087323) (lf 14967087323)) (lf 974935)) (node (node (lf 122606352326799) (lf 9297969753449839362088) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021021) (lf 8781289765007005958152) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 9445804944504986124382) (lf 70925010214945) (lf 70925010214945)) (lf 141304358887615)) (node (node (lf 11342766243) (lf 9150666023434607001652) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 720654011073822734) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7449976939) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 101166412513416) (lf 8855446067257749012544) (lf 101166412513416) (lf 101166412513416)) (node (lf 126458200129670) (lf 8117450176030667472910) (lf 126458200129670) (lf 126458200129670)) (lf 68727060930605)) (node (node (lf 1237139) (lf 1135006071808557108) (lf 1237139) (lf 1237139)) (node (lf 97318524526737) (lf 1112510063769780238) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804037) (lf 9445525687243228184608) (lf 14832804037) (lf 14832804037)) (lf 1153054011731837104)) (node (node (lf 981886983952629915) (lf 7084387479601361141788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 1062957276212330564) (lf 16711622809) (lf 16711622809)) (node (lf 558499136593887260) (lf 1071960072789819452) (lf 558499136593887260) (lf 558499136593887260)) (lf 17114816731)) (node (node (lf 53330676293663) (lf 9150666016837537234984) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 6936768480020026228744) (lf 8523341883) (lf 8523341883)) (lf 1876069) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 774704902311346204) (lf 10134610055) (lf 10134610055)) (node (lf 4094042157) (lf 9150620998433449492552) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 9445732842930482954254) (lf 1794253) (lf 1794253)) (lf 9298240007367613317292)) (node (node (lf 954862087519273092) (lf 1117015862554853472) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8855301943827497287824) (lf 1071955127940530202) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1827031) (lf 1071944679627030560) (lf 1827031) (lf 1827031)) (lf 2056403)) (node (node (lf 121506840682651) (lf 8412724189696705167388) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026805) (lf 135805658841168) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 8191345268403510935620) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768189)) (node (node (lf 123705863938193) (lf 9298023798844391161900) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862583857) (lf 8117450172732132589576) (lf 70922862583857) (lf 70922862583857)) (lf 13208400242012121219110) (lf 141304224751857))) (node (node (node (lf 7379382255801213173892) (lf 1080949682140479516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61027123601455) (lf 9372081028500401651824) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449731087) (lf 8117360110635189665818) (lf 7449731087) (lf 7449731087)) (lf 140203773452463)) (node (node (lf 1261038683667218440) (lf 9297915701458217795608) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 466967) (lf 846775148047990832) (lf 466967) (lf 466967)) (node (lf 15101141145) (lf 8781496952580097933360) (lf 15101141145) (lf 15101141145)) (lf 16712114389)) (node (node (lf 52228882915343) (lf 9150449838557864919070) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 1112518865231642718) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 1153043558988234832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 3557138473) (lf 7084387492795500675124) (lf 3557138473) (lf 3557138473)) (node (lf 141300197728441) (lf 9445732839631948070920) (lf 141300197728441) (lf 141300197728441)) (lf 7584129097) (lf 3490073))) (node (node (node (lf 927837190414786694) (lf 1026913083681701928) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819226767) (lf 999897532694511624) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 1062934181703188506) (lf 14430150867) (lf 14430150867)) (lf 8657969261)) (node (node (lf 12416458905) (lf 6641602571436743295004) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 103359462211635) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 9445723854422925869104) (lf 14967070931) (lf 14967070931)) (lf 2023639)) (node (node (lf 122606218076303) (lf 8265042157312772997160) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 7231817306008113594376) (lf 139101174472861) (lf 139101174472861)) (lf 141302345490653) (lf 140203773386943)) (node (node (lf 15503515811) (lf 8486367067296275890234) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 8781370833098833657870) (lf 811075) (lf 811075)) (lf 8255299691) (lf 3375425)))) (node (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 12550774947) (lf 9371972915721065496640) (lf 12550774947) (lf 12550774947)) (node (lf 44535120437257) (lf 9445615749340171108366) (lf 44535120437257) (lf 44535120437257)) (lf 558506284292014124)) (node (node (lf 14161240211) (lf 1135009370343440442) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 1112518859862933518) (lf 132503030849681) (lf 132503030849681)) (node (lf 1745093) (lf 8191201133424225517600) (lf 1745093) (lf 1745093)) (lf 1007699)) (node (node (lf 2214830107) (lf 7822284264148849655836) (lf 2214830107) (lf 2214830107)) (node (lf 11585104751533025091634) (lf 1153057307447263300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218701) (lf 9445723861019995635772) (lf 139103322218701) (lf 139103322218701)) (lf 2072701)) (node (node (lf 288248520107065368) (lf 7084360466799689891884) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 12953575599) (lf 8191147077034557440008) (lf 12953575599) (lf 12953575599)) (lf 893029) (lf 70926889525345))) (node (node (node (lf 1368199) (lf 864785690951942188) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 8855464099248444571744) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 6493974574551758274586) (lf 1925339) (lf 1925339)) (lf 69826572574767)) (node (node (lf 5838725143) (lf 1117024658647875696) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 1112496870838009888) (lf 417827) (lf 417827)) (node (lf 15101255893) (lf 8781641058972081029152) (lf 15101255893) (lf 15101255893)) (lf 1728691)) (node (node (lf 12684894365) (lf 8855464061865049227292) (lf 12684894365) (lf 12684894365)) (node (lf 33539064504365) (lf 140754065293392) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 8707863109667572662340) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 123708011454609) (lf 9150485875051465343020) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 9445615746041636225032) (lf 70922862567457) (lf 70922862567457)) (lf 1108016365720846502) (lf 9482770506747171700960))) (node (node (node (lf 7379454317793767399556) (lf 774706006990356510) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 91277957943850287122137102) (lf 806229004821676040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 9445525683944693301274) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710)) (node (node (lf 1253527) (lf 7895918118056491204636) (lf 1253527) (lf 1253527)) (node (lf 1564857) (lf 96762392371248) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 8191237171017337569328) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 9371954882630858309662) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4575080794194715181084) (lf 5903597689503081414664) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 70925010329693) (lf 8707863122861712195676) (lf 70925010329693) (lf 70925010329693)) (lf 2089087)) (node (node (lf 54978534506530) (lf 8265006135112823734324) (lf 54978534506530) (lf 54978534506530)) (node (lf 106115288670369) (lf 5903651735997144842254) (lf 106115288670369) (lf 106115288670369)) (lf 6778593321) (lf 3440943))) (node (node (node (lf 97316511015049) (lf 1144006673993547816) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458745999) (lf 1112519958971924488) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380739747986) (lf 8707854079378573721626) (lf 981902380739747986) (lf 981902380739747986)) (lf 70926084186161)) (node (node (lf 261225272941174802) (lf 8412490002516081475612) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 4362543145) (lf 999902483382517820) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 8781713125362212110384) (lf 16846119067) (lf 16846119067)) (lf 16712114361)) (node (node (lf 7010483411371519295630) (lf 9150485872852442087464) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 8707556831907562078216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 141302345490593) (lf 9445881518900173848766)) (node (node (lf 2751782921) (lf 9371810782835944980538) (lf 2751782921) (lf 2751782921)) (node (lf 54980413792322) (lf 792711605111881742) (lf 54980413792322) (lf 54980413792322)) (lf 16846266603) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 8855337980866691924032) (lf 3825606697) (lf 3825606697)) (node (lf 1026932878649892996) (lf 9445525677347623534606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1925347)) (node (node (lf 96766755192968) (lf 1026915282704957484) (lf 96766755192968) (lf 96766755192968)) (node (lf 62126769446959) (lf 882803942785318926) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287650685304900) (lf 9445795899922336022554) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70926083956785)) (node (node (lf 102815008792731) (lf 8264925057125391384604) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 107760126132292) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 8191237177614407335996) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403)) (node (node (lf 8191210140077751713934) (lf 9150593959243499175976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 7231844327605877866504) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1153045214564941984) (lf 70927023841377))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 128655344124076) (lf 9372062987713613070400) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646729) (lf 1152999578523009038) (lf 1646729) (lf 1646729)) (lf 132507057627309)) (node (node (lf 14295474309) (lf 1144019868133081152) (lf 14295474309) (lf 14295474309)) (node (lf 106114751733905) (lf 806241100657721370) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443416773) (lf 8191237162221244547104) (lf 16443416773) (lf 16443416773)) (lf 2007251)) (node (node (lf 51131384569883) (lf 9150449837458353291292) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845873339) (lf 122053777408080) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811344076) (lf 9445795918614033694780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889361469)) (node (node (lf 106113677910173) (lf 7084387488397454164012) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 846751502105542664) (lf 17114325179) (lf 17114325179)) (lf 134706081079493) (lf 70926620958785))) (node (node (node (lf 39585103151113) (lf 756690508969213980) (lf 39585103151113) (lf 39585103151113)) (node (lf 15906349229) (lf 9372063005305799114848) (lf 15906349229) (lf 15906349229)) (node (lf 129757137707204) (lf 8191075029336124031002) (lf 129757137707204) (lf 129757137707204)) (lf 4649083970762813587502)) (node (node (lf 7895918115861830975622) (lf 6346382606463792283672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 999897534305124384) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 8781713116566119088160) (lf 16711950551) (lf 16711950551)) (lf 8389566565)) (node (node (lf 1302559) (lf 9298275991627431346204) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 1062970465587003443) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 9445804930211334963268) (lf 140202833862815) (lf 140202833862815)) (lf 141304224522429)) (node (node (lf 8265006124671624741008) (lf 9371954890327439704108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288176160) (lf 1152996279988125704) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8121098343) (lf 9482761497348356702400))) (node (node (node (lf 42884040736783) (lf 1008893187614048286) (lf 42884040736783) (lf 42884040736783)) (node (lf 16040468655) (lf 882803942382665736) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 8117450182627737239578) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946225)) (node (node (lf 12416458905) (lf 6862945485923151052828) (lf 12416458905) (lf 12416458905)) (node (lf 1466519) (lf 999897535378866224) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 999895880608383024) (lf 6241869851) (lf 6241869851)) (lf 991351)) (node (node (lf 88521357582479) (lf 7379481348182792060968) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665309) (lf 8117206978352254140424) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010313297) (lf 9445804943405474496604) (lf 70925010313297) (lf 70925010313297)) (lf 141304358985967)) (node (node (lf 6912548903) (lf 8855446060660679245876) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 9445426598155821203470) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 540493534781538344) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 8265105220901695832128) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 126458200178888) (lf 8707709957593427836942) (lf 126458200178888) (lf 126458200178888)) (lf 68727060930667)) (node (node (lf 1204243) (lf 837768496401563700) (lf 1204243) (lf 1204243)) (node (lf 504430099387744296) (lf 78073312182286) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 121510330785989) (lf 8117360113933724549152) (lf 121510330785989) (lf 121510330785989)) (lf 141303419347121)) (node (node (lf 120409073901723) (lf 8264952078723155656732) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 999906881429028932) (lf 16711688377) (lf 16711688377)) (node (lf 432396697558745116) (lf 990895278289190972) (lf 432396697558745116) (lf 432396697558745116)) (lf 16980599003)) (node (node (lf 53328528793629) (lf 9150611973642008690728) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 8707583853505326350344) (lf 4362592287) (lf 4362592287)) (lf 15772475619) (lf 70927023808577))) (node (node (node (lf 10134560903) (lf 94567664214060) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 8855464086054305038408) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 9445723835731228196878) (lf 876635) (lf 876635)) (lf 8855504637150434525356)) (node (node (lf 954862087519273106) (lf 1008923973939626070) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8855301943827497320616) (lf 84670381948954) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1540295950055694358) (lf 990879885126402080) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 2023635)) (node (node (lf 6241624093) (lf 8265105201110486532124) (lf 6241624093) (lf 6241624093)) (node (lf 16845856923) (lf 129750358917200) (lf 16845856923) (lf 16845856923)) (node (lf 9298154428528259072156) (lf 1062957271447371844) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658288700)) (node (node (lf 123705863954577) (lf 9371783753541599313964) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 8781496930589865377800) (lf 1581121) (lf 1581121)) (lf 134156258156740) (lf 141304358969585))) (node (node (node (lf 110511187435657) (lf 864776900026302492) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189316623) (lf 9150666050922397696102) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 6936768489915630878746) (lf 5436465167) (lf 5436465167)) (lf 140203907735727)) (node (node (lf 10330428900450345598984) (lf 6346436649659320827928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16443220149) (lf 1062937480976498720) (lf 16443220149) (lf 16443220149)) (node (lf 16711852233) (lf 8117414165925346115632) (lf 16711852233) (lf 16711852233)) (lf 7852433461)) (node (node (lf 52229017165839) (lf 9371720695450234617886) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221912093) (lf 1062971565098647603) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 1153042459476590672) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 811043) (lf 9372026947921477763116) (lf 811043) (lf 811043)) (node (lf 141300197744817) (lf 9445723832432693313544) (lf 141300197744817) (lf 141300197744817)) (lf 8121016361) (lf 3375385))) (node (node (node (lf 113810124972175) (lf 864783497096069160) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458762415) (lf 74774777298952) (lf 131404458762415) (lf 131404458762415)) (node (lf 61579094270030) (lf 9445615755937240875034) (lf 61579094270030) (lf 61579094270030)) (lf 70926084202577)) (node (node (lf 1515673) (lf 8855193845887406506012) (lf 1515673) (lf 1515673)) (node (lf 1368215) (lf 1071955129416925232) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 8191345257408394657840) (lf 14832853203) (lf 14832853203)) (lf 2040055)) (node (node (lf 122608365609119) (lf 9297996775047603634216) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 5903651732698609958920) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450596896) (lf 9445804952201567518828) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304358756543)) (node (node (lf 11745435815) (lf 9372026952319524274228) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 8117288046444081840142) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7315742819) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 828759099802173576) (lf 9150593972437638709312) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 126458200178822) (lf 8191237152325639897102) (lf 126458200178822) (lf 126458200178822)) (lf 558507933760831588)) (node (node (lf 1269907) (lf 864793392700719162) (lf 1269907) (lf 1269907)) (node (lf 97318524493969) (lf 999897533097164814) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 7231970441589584003104) (lf 16443482325) (lf 16443482325)) (lf 140753663541424)) (node (node (lf 981886983818403986) (lf 8855274910680699322396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9150449853405299277976) (lf 1112518863486812228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890977949) (lf 1153024867290447932) (lf 123709890977949) (lf 123709890977949)) (lf 17114816699)) (node (node (lf 35736342732825) (lf 9298239969427482083368) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 7231916385199915925512) (lf 4228243487) (lf 4228243487)) (lf 827491) (lf 70926889590897))) (node (node (node (lf 11208351879) (lf 1008892084880957468) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 9150666034429723279432) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 8781713106670514438158) (lf 1925325) (lf 1925325)) (lf 1957999)) (node (node (lf 2080579607) (lf 1135030261064368224) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 1112519960179884058) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 1153009474127659040) (lf 14967038103) (lf 14967038103)) (lf 2056371)) (node (node (lf 12684861595) (lf 8855446047466539712540) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026797) (lf 140746078945331) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 8707854102468317904964) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 123708011454621) (lf 9371810775139363586092) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567481) (lf 8191237149027105013768) (lf 70922862567481) (lf 70922862567481)) (lf 16040911075) (lf 141304224751809))) (node (node (node (lf 7379454313395251101828) (lf 1116978479159509020) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 9372081032898448162936) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827023) (lf 8191147086930162090010) (lf 1827023) (lf 1827023)) (lf 9372026984762366017742)) (node (node (lf 1261038684137005064) (lf 8265006119719660945432) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516119) (lf 846773494955343920) (lf 516119) (lf 516119)) (node (lf 1117015867253227720) (lf 9445579739234849751088) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16712114357)) (node (node (lf 52231030431771) (lf 9371810767442782191646) (lf 52231030431771) (lf 52231030431771)) (node (lf 2361457992901419434012) (lf 1071978769118249054) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 9371950412022486253726) (lf 1071986461069115472) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 6778429481) (lf 8264979113515059462196) (lf 6778429481) (lf 6778429481)) (node (lf 106115557105825) (lf 8781713103371979554824) (lf 106115557105825) (lf 106115557105825)) (lf 7584129065) (lf 3440927))) (node (node (node (lf 927837191354318991) (lf 1080956279210246184) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040583343) (lf 1062947927477813256) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1071941381092147226) (lf 14698586323) (lf 14698586323)) (lf 7584194641)) (node (node (lf 12416393353) (lf 6862963500321660567580) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 103366106153020) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 8707863098672456384560) (lf 16846151899) (lf 16846151899)) (lf 2039929)) (node (node (lf 122608365592731) (lf 8412616109902717845544) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 693629114774667272) (lf 103915996946589) (lf 103915996946589)) (lf 123710025212065) (lf 9445881521099734106334)) (node (node (lf 15503581351) (lf 8855301948771138011194) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 9445453619753585475598) (lf 1613893) (lf 1613893)) (lf 13355992209000642732130) (lf 3408193)))) (node (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 15772115117) (lf 9150666030031676768320) (lf 15772115117) (lf 15772115117)) (node (lf 4899512329) (lf 990869989521752078) (lf 4899512329) (lf 4899512329)) (lf 558507933760782380)) (node (node (lf 10537345171) (lf 1008911879311720512) (lf 10537345171) (lf 10537345171)) (node (lf 97318390276241) (lf 1071955127135223822) (lf 97318390276241) (lf 97318390276241)) (node (lf 2007253) (lf 8707709967489032486944) (lf 2007253) (lf 2007253)) (lf 111830139851395718072385586)) (node (node (lf 33537319477275) (lf 8265006121918684200988) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751532957909018) (lf 120958292295760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 8707863105269526151228) (lf 139103322218653) (lf 139103322218653)) (lf 68727732019293)) (node (node (lf 432363708182921240) (lf 8264952087519248678956) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 12953575583) (lf 8707655911099364409352) (lf 12953575583) (lf 12953575583)) (lf 958565) (lf 70926889525313))) (node (node (node (lf 1122313) (lf 1080958476085649452) (lf 1122313) (lf 1122313)) (node (lf 892973) (lf 9150666047623862812768) (lf 892973) (lf 892973)) (node (lf 128657491869900) (lf 6936696432321592819738) (lf 128657491869900) (lf 128657491869900)) (lf 69826438324271)) (node (node (lf 10671562903) (lf 1135039057157390448) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 87966299349024) (lf 1482931) (lf 1482931)) (node (lf 14430150857) (lf 9445723845626832846880) (lf 14430150857) (lf 14430150857)) (lf 9224480056518695862450)) (node (node (lf 14832378013) (lf 9150611967044938924060) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504349) (lf 999920069864292403) (lf 33539064504349) (lf 33539064504349)) (node (lf 4649011904371877396558) (lf 8781650085962545086532) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 141304224719069)) (node (node (lf 7084274890716363292816) (lf 8412724198492798189612) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35737953509409) (lf 990866690986868744) (lf 35737953509409) (lf 35737953509409)) (lf 7584145509) (lf 9482770506747171700928))) (node (node (node (lf 1171471) (lf 810734804009386014) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 1112473779482869768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972559) (lf 846761397710192666) (lf 14966972559) (lf 14966972559)) (lf 1974385)) (node (node (lf 88520954929289) (lf 8264852999531353325596) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 98418102501424) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 8707746005082144538672) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16443547861)) (node (node (lf 88521357615255) (lf 9372026940224896368670) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 6493893499862860808200) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 8781650099156684619868) (lf 53332690051105) (lf 53332690051105)) (lf 70927023726687)) (node (node (lf 54979071377442) (lf 8855301945472603127860) (lf 54979071377442) (lf 54979071377442)) (node (lf 141300197695665) (lf 6936669404126758780942) (lf 141300197695665) (lf 141300197695665)) (lf 8121098313) (lf 3522863))) (node (node (node (lf 97317584773263) (lf 810742500590780460) (lf 97317584773263) (lf 97317584773263)) (node (lf 8781505959783715618958) (lf 1153019920025387016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 8781641055673546145818) (lf 1744981) (lf 1744981)) (lf 62129722499121)) (node (node (lf 405340461017030674) (lf 8855211860285916020764) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362543129) (lf 1112511166368432188) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 9445795912016963928112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018041)) (node (node (lf 8191075032088930599054) (lf 8412670153098246389800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 8781343808202534502408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17248821469) (lf 9408965512754617893054)) (node (node (lf 3825606697) (lf 8855446063959214129210) (lf 3825606697) (lf 3825606697)) (node (lf 54981219098690) (lf 8117360104038119899150) (lf 54981219098690) (lf 54981219098690)) (lf 1941739) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p33999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec03f824d17a633e411c8dac84bb10cc2118411097212cc37a84130b6e16ec12e871b858a0b0c17ac01f0031097621b843304ba0bd437f86fb05e61afc38d87b584ee196a38dc437086a1ed4196871a85eb138407a80f305e60f443e2868d0c9a36f417a808716d23004104887085eb38746bb425d8ece1db435f82f30df603d427041fd88961194231844d089e156421981fd0ad2330c5648ac717e2108c01c8411082612cc25c85b70b76389424e825d09c20bd43b680ef05e50bd65638ac905ea0bcc07b830d011a1a343e242f5886e10cc13e865b0d1a03b4046425d886e10cc37f82f30eda09f46bb825d0cb507f622085590866357c5a28b41185232e421180390822104c25984b90b6e16ec71288d91aee07f4346864b011a03b412e849d09c1097621b84350f6a1bfc37d82f30d7e0e9438d41fd88822d045a28d5f16861e0421b84330cb6274c3b3876d0d7e0bcc36086fb09360bd451b84e10df203dc1868311103602345e48a0712f620ac140838d03fa1f6412e48d984e201b413e864d011a0bcc4ac80f703262362712c0750c9a22aa078c0f100a91486225844d089e10cc60b8d3f00721484589c27900f11486225844d1a7e059c69e8465085a14843468cdd04720b5a291c4990a551486219844b089e305c01c8e2700ea38942268d3f08ca10dc32c865b0b6e16ec3b3876d00722c3c58985591c5210342918e1d035606b437f84db0a421f1a714c433082212cc25c86bf05e61cfc37d84970f8e0c342704523994e2c3c5898559086a109c206808d0a4638ac0c08e290e7e148435f8e2d813a11f2715c559017e05c4634811d119a066c49287b10932136a291c4350a46149471480bf0182136c23e86fb0d7d38a617983df0dfe1f1a713c44b089a34fc2278279182d38960b3844690a309e403a416788961194231844d089e110c2228e2502ce214460b8d3f1a6a00e434485691156329c13c8d7702c206946348125125521464288e25888a110c225844f0ab210d42198217125a34ec60a856d1c463292496c44f0ab210d421985670ad230747118cac842f35042b38d3482cf1114221844b089a113c2ac84370866085c4288c171a7e34d45898b0f00721a242b48ca704f235dc03a86590cb60eb40b381ab081a16ec17986ff09b5214625a892c842f389423f84450886112c226844f086a10cc60b8d3f1a6a00e42b48ca7097e109c2678417042e046c0928c69012e058408942178d1210ac2ac82170a261c743de87c70caa06cc0d38070842f1114221844b08ca1134227842b0ab210cc4288e25182e2edc69f8d3500721a242b48855194e01fc25f84cf19ba105c10485bb0a2623bc10b871d07c21f1a712c4bf125b1114221844d089e156421a84330a9e15343b58d39183615a40b68caa90a3110c21a843310a224b43478689010e023469f8e23896a38860b6854e9c3f11ac215850e9c13007c2208e089b3b11146ce4e1d82ce05ac17945558ad211c22a8c5550872154270dc43b087a153a6f1c6f1074e378a3bdc6f10ef5386600e84290811385e0928c8e9c2b0b8416e81869c2715dc2964e1185de0ba40c34de59bca0b22707c2e105ba05f2414c82b10511c0637783130e013836275815501fd382e0db83ea9c13125420247fb8ff61ff44134e0781da01523f2c81f0fc91fbe41587ee9c0b0aa40444e03824a2dba700c0e9015937fe37787009bfb1a1c33e86711aad37ee07980549bc31bbc6f04df9896a153a6fbc0f3038537d624486be9be71bbc1898de09be31ad43aa47d78756196210cc2d904321f5a164c2b9059137be378870b0eed1ffe41187fe9aff35fc1644ded8ff2207640f881c9bd71b643aa4183875a05f20bfc17f05d6060a3e5c7cb0ff51f4e40f87d29bd31bbc36b83090e01204e3e780d28f9b1f34409869e9007200c3e74de785be0b743bc86b30b7937963fb87e390461f8a6f1c7170ef51fa63e687e905b135f606982d91afa1f3a6f0c6d10e01377e38586be8fab03cc02c47c98f921f526eec2c10de21c5c35f42d1857e0b426edc0ed00b13766382831d85760c72401c82b1005375e38587789bab16040748dd3827e07223adc4f302251d5e3ad86a30ead374636c87591b9f1acc2d445af8db61d622d5c2d91afa1fd20fac6f303ea16442de43ef8b561a942d743eb87de0b741f54dcd9436290c3d28a469b970b7417482149b93287c528878914a5371e09f8dc5894614a26e1c1651b83025c0894dbf93621e3c4e34dbd8622085a1efc3df079e0bca6ddc4b5082112be37684ae9b73097416c87dd0433207c3f5421384260b7c10c4db783ee16242de4db584620a3a6d9c07300ea015c02a80c507520c446bd4db18cf236aa6d7c2670cb136b6104828e9b57166c30c4da987e2369e2d183fc9b4b16746d1c20503b936860fa81f30cb1367e10280449b3b17fc21f4d9b8bf210fa6ccc1d30d7d365e07280aa9b2b0c8c0b181109b27095c0324d9189f210fa6c7c1ed042136360fd81dc9b171cac30e4d898406361e2d081dc9b0b099403a4d83862208426c0c6670c3135fe16c87e11afb20ac3f442d78b3a1862051c2d505ae0f1204fc09f014600626bdc6f303e20bca6bcc3a70e2e0cc26bbc46100f135d66ba8a4f0bae264a6bac5bf0b8a26526b9c5bf0b8628da6b8c1f10b790f0e17b83350785) (ReplayFast.packedGroup 6 0x35c63798d708b7b1bcc2de46b188c23ac210bc6b1042d23f666688fd1dc301fc76fc03908b6361247ecccd1dba23f210ec017043a045a76ec0811da700cc072801b1b4f109c02a48fd999a302c47e811b174e008c7698da69db7051c0314ed98b0237126d3cc0b1a26369c62f4ed788b210fa756c4f11d59369e5d380230b0203a424c8ed11a060fc46d3841909b212d46888ed582aa018a768c4231c1123f609f8ed1010200cc68980e50036014c02a842507de340c11f85a3127a0a8447e4dc588823712768ced118be2e9c0118ed380c6051c7194ed1974e008c031814702aa344427685771d9f115c6fc4ecd80fe16046ea80e909320f740e08e1d006e09a403a8433087214a2765c26905e5388622f84ed0aee3882764c4611d8f09c432c4abd88c22af2762c0f303913b0e2ce861e9d83007422084951d7f10a42024ebd8aee344275dc711045100c602180630192051c0e0402f805e00c41794eb983963ada02ec1350eb5016e02d800d00b93ade302826704493ad62158eb38e561442758c03704f601d2757c17105e53ab627786be9af335e47384eab8252048c62147ed85b21ff43f64e5b8c0e396a64dc2f3006e09cc03c4c61993604740958c609937326c0928c3e9d5308240234ea7858235e2752c01300e53a8e091812f18f53a860b08e328e2b1c543bd4e9f8e56186a74ec20905253a6e13a82f29d3300b400d80529d2f1db413e865a86630b041d283309d2b09e46bb4e9384060772748c56b0a213a3e1608330905709e430282248fb30b1c058425f903620ac3ec825e9d1b182435f4e23824a388c62f4e8b81ca0702744c0f3038d3a1e12582791d0b18141134e83838a070418683e69d0304d47194e7f88ea1afa40ac8150d3d39f60fd828c9ccf09e43028e669cf7128c2054e7982ea388a727c7c31c9e196a247c441091d39de06481c685d70bac1f2448f891e149a737c3ad0ef51b9637286be891f12842478e6e900f207c4034e738c1239ca73ac1d3003139ce30386be9ce309e471f4e1389da384a737c43f1cdb180c30086be9cd70ee40d04e69894614c2733c22b002a01e2732c01d0852101a731c291034209340a380789cc304fc2944e5f819202b272ec4f90229396e0e9822a83fb15f40fe4e598d4a1acc3ac4e578ed6196a6e3c4411b8d25be36d86be92db25bc19a896c9cab15742884e53858e078a728c959038d393e12683af0521393600a8e249c9711fc2894e4989f20462723c2c7019202aa722c2791c870c64720c6050496089a71fc6050cb538f6302843e9c7700b40464e3989da1dac2ba85529c6f10842384e33812e1d6a718c02d00f601ca712c6050455388e04b8c2f89f2044a54ac42d0c3524b637a86f10aad24ae37a86f10a99148621b827303a20892231c17b075601e210bc2e50d7616f20fcc0ff000201120b3c44f03f224ac10b844102ce118c2b68521185d118e0b38217088224ac2278559086a10cc4968a9317de2a5425a842308c6153c01e803b02de0bcc07a849d09b124b60b382170a4300e4231c4331c49059e10b8441125607e40b3844b08ca118c226844f1ac230a46af856d0072108c65c8e310d3233bc455807b1c462f2210bc92b03f2059c2258465089a113c2168559086624b42b68521042e305c69f8ca700722c4c69e823f086638cc4284e3582820722719c435034a186c38e85229c6310cc58ec07f157b09c403a45218ab210dc55e8447002a00e42908c19163a08b411c822504ce2fea58ec4350c361c743928e2918112af62ac8447157a10d421984b50a9e153420b816902da05bc3788521150e1dc42db85bb05e603d45f38b1d0d7d2f9e24b86fd09b52af621a843317d632ac55e8abb096a153c2a6841702f205ec3b885b70b760bcc5f386bf092e1bf407784da97cf10d458ec489013211f2496c92b03f2112c226844f0856156421a84331a76307458d8b1d1a8e350401c892d195a12d42a7854d082e051c0bc817b02ea1dc42db85bb05e631bc08e849901de136c37e80ff0d7e023c23e492d807210cc0b68b12925707e40b3844b08ca118c226844f0a02159c2b4892b125a085a495c559125600e45f38433198a38962118dba97cf00e42ac843317ce35b421184131c4a01fc03d8cfb0d322f54711c209042625ea5f3c4350866388a495c435086630ec61a8bf7096a108c2a7854d081e05943258be7115604940d2892a9c5f08040224e2b864a0452714c499028614aa10cc68d0cb5057610c815c96af12d42a641fd8ed6154a0fcc1fd02ce118c226844f085615640fc8b568e83007402c47358e6a1d0435f4e27806610942094dbd840636d25abc435086612d42a7854d028e1dac290803902da05d46dd842708462eec6558c6d023a03fc0008d9e8a43306c2208c2c83f311342278559086a10cc2808569088e12d4211854d081e1044378876b0ede07e401c803b17ea2a7c17980f504bb1bfc26f41fd82ce112c2328463089a113c29081fd04ba008401980391b3e2da25a2c0e9168312740564ac98b2a11fc20449d38e56274a563c0e9093a025c00f80ac93a7090430d425d893a09724acc3d107c20bca46cc2c50586006212ec4330846104437a84130ab209746198d6911b207c40fb807500f601fc5e98cf90d2608244bd48d996ae156421980e909c21bfc70e807300f2)) (q (ReplayFast.packedGroup 6 0x6c072856f18be202e0988ef68adf1e040c48af515f2040c080815501262044405856e8c23344c06f8ccd0472187c23f8595020a1d5c3088e191df1184602f8259810e092c44541fd81be3334689823903ce0414687818915ee2bd457c8afb0e3a1c8c38f87291a2e0bf412c824d049e094c3028e41104617bc30881fd0262025c6e0832f065613ec766cd731ceb006c07281c3015a02ac1f086e3005e39d435f41fd86322bd457c8c5f1d4e040c08080930122055434f87ed1a22115c0fe865d09ee16c4747839b040e1f0441ac6f70bcd208e6898ccd047204146878af515f210c44118c5f0262092c41a4e778022089217ec06700ca0a3c148802b00520e3c17e85ab8b560f126b9cd13199a08e441cc05f174e021c0118e9d04120ebc73b804081bf079c0828d0f1a2608fc41c80df0236049462f8dc10872167430f87231ae617ac68982670e3a1c8c30885091a2e0f8c34687c7147a1964762c6d30b1216a274bc71d0e46345c1f1868d10831dac3e140df9a1e08fc41c8267085e3a5c42080df0c3e144c2ca85a308fe386468140df81022bdc57d871d0e46345c1f1868d0f86071c15a876d01be3b92420c23f107210bc74b8841174d3a5e2ac8dc70a21210611f8ec308b217ac133871d0e46184468b83e30d1a1f1c32c86f70b6208142f348398502062457a8af90c32186c36387230e3e345c1f1868d04b210c41fa83f31072210434f838f0f960f1a12cc4e309ca07f468841e7820a343c6898d1503ce0962709c1470a76384c62f41e7828e17b457a8af903ce33347738e1318be049429d4e1381022bdc57d816502c6057c6888ee509ca10c41f88d03103f0074019842500ad14ee2738e1301fd09666898d15020a343c57a8af904b233340f3c257047217b429d861b051e0a44775864300ca019c391871f03ce0e3c17e86e900520b644164259903e0962744c6e305a13a1e23f850e9cf7139c0818e13801210c240fcd131a2a17b40828d0f103e186c6e3c7231ae7161468b4259820a343c68982591a2a17b411f86190c361c8c68b83e3038a070c04080c9174e008c02085dd0085096668a8d130bda0414687881f0c32186c36387230e3e345c1f1825901023a2212cc11b1a1e2bd457c8ba70046019412c88230262317a411c4e708620fd400483f30206148e34f87f3063904166898d7301ce208c08284490a46302c0b68d1108a2345401c8b1c8a4704142298d1109da15dc6898dc71a0635cc09f85231b633ac45d34d73820a11242168d13103e208c6b98c0b02da34442288d1500722c7466686190b2a36c46bcc441003e39ea6b9c81f1a2604142298d11085a04fc6bc4823820a11246b98c0b007201e441185771c25208e0828449007201e44118e139a22114413c8d149b6336c46814d739ae604126bcc61b0e3a384c2208efa820b160408243919d2e344a082c391020a197c09f8d1315ee198468a8ec5181611840b08ecd1af23a1a766cec518162bdc57d8ecc9d8b051c77380e70a47148c0408ec49dcf2e9c750c02300c5039e33c8ccc81b3036407382f2872316041c84e8b88b210421c8c1051a2619e41c848fd849a39021c8c1051a26333474b839118161ff603f827108c201da291c3e31d410e46689813f020a3bc474b8ccd072202047454391974e008c03181550ff904161c881051816207c0b08c5f02da344427588fd050204fc2c085229cd3116c01c88508a47344c73485ed1a2a09e472083310e321c442914e698862186c1f8871d1a061c0e2208e688723041460588fd103e344c1c88d150c8b09e401c8d76872314040c485ed0c3618643638ee705220a3c322839105fa1e2438183c50ff71fec3974ee7849a3af622d803900f1041677a814711fa0a0440f8d1300c6019c0018001049a095c68a8e411de6317c0828ee71d793bce1408e410c0a11647794105863211640a38af715f6317c19881050e321c44217848f1df7186477cc59b1a053bd62c08ef49def025c0564ef59df2207c47e813f1dee344c47e8ef51a2214ec68a8281027e09347208ef11dcf0c6477384eb00c600040824ef9903e23f402f8281027e2e9c04381c5075e3a7277bc291075e37da77ac57709da344c47e8ef51a2a11746fc4ef589da15dc22b85530eba3baa779c10f087e11046c48d029de338cc62f453b8bda095c775806500ce14ec00284309ddf05547068eed8002018a775c5ed04ae1912774ceb11a053b9e0a380f902aa3a9c688857709da11742a94ee5841608341794db388b636ca3fecd110ffa3a8633a8d169d2f198468a4e718046019271cc4571045379e2308e669b77112403f8db3807201ca6b9c44908a634442bb882389da37e240fc23f1a251d960168db28df3118474b41fd88ba07f2376c6f11bcd1bae22b8dba8b6b1bac2da43ff87e20fea1fec3f107fd0c7e1f883fc85770aec18f431b85760c6a255c6ed09551b9e37386f8895b1bb425646e98dd21d923b1c6e90ec520662e08d7287870e2c1e1481782623a8240ac4611ce11ff622e8e388fe71ff43f947df8ffa1f7a3f5c81f0fd50b6640f82d89003207c4004811904620522fbc8230bed1a7e40c869e8fd7205c34f45f7902217da16cc7eb05b13b8e00e84069baf1bc46eb4db78de636da758c41f1b511dde37887768eff1bc43bf47798de21de23bec6f10ef9) (ReplayFast.packedGroup 6 0x3c2c1268279051e19b468a46cf974e1b3c788ce751a051b3e02985ff1c86046c5d3869f048a3334605813f1a1e3bd468a84430d9e11641008023008203240228419010e084c78888770d06177c68b88791e261614030828b028e0ebc0e34f1390ee093432d82870f6221ba788c4430cbe188c34486250526100c68b887b0f423a1a34fc69f1d2f3a5c6814f0f849a3c1a786c7c70f8a1dfe385877e9e1701d40d280789e130e9c38b877e8fa320443e84f078cda36b2782c5890b793c0e3d587549e0310cc21d862e8d3f2e9c7218053088617fc34f8ccd04023c04605845b007210fc782824d04f20a3c68a865f1e0618ba782c22700f2042c6c84f03840217fc6d181cb0cda0894126828e9e032e9c666820100be021c77fc21310d91a7e02985ff08862e9c7218ee118161a7c75b868b0396368c317469f80a617fc34f4efd9d5a10fa77dc073006a0bca6d1c5951b453be62fc868b0c5d3bd622a80de9de7023c0814e439c86302c1168053046233342ff807f04ca089400a8ef188b601d2775c48b09361afa766c4e70205390e7218d030462333476680811d2d3b367218d031d2e006c7664ee789ca143a766cd030b4200cc18f84191bf53a5e73a8ba69d0712e40634e758b42107c18f4e43845a014c2218e750bf208c466682671d6e1a2c11380110c621c447218e8305660abc0408dcb1d1e042c76b4e838e220f341f18e8f026a1d5273ac053045a39d41188ccd0bfe020434f4e75845a014c2ff84430d3e391e00e84250066371c203840500ae16946b884c308291a7e68a845508862e9c7238023040a0934112804500221a7a1d1c3a31d1d391e7388ba69c87110c2d386330db6102a711c5a50d7d384e2218df9803a127475f4dc7884a00cc02a4dbb8ed615326c8c719066135fe06080c3003135ce0018d88907b084c423483b8b0214b241cc7230cfa187a418c01300a9044e0898c5e90470b1c2ca81e28fd711746c847df8cf21862367c4e309ca10fc22e8d108d3f1064309c49d0809183636f85a88b331c8c33e861a878f101402a84c308210e4625a840e83d316540ee41e788323822082c0f300b5039e1f181c481bf008c6c940539a26041468780df00a611240f483911a2a079c6058039163a039a0f3c1e70723114422a8d1102da302a0f4cd1301be014c0f48d15020a343c1c883c718150e460f481e79a2a10b42298d110cf2333411f81e70c2507a63338455199a36ec6054053872207a40a381051a1e014c2cc8c0a83d3037c689839103d20f1e3fe80e683d3302c1c88d13020a343c06f823f15ee2bec1e3842f0c1a183c0f4811b024a388c62f8d111b82025c27d84fd02220cac34f8ba70036039405680ab08fe1b8c28686bf0ab215740e981c31a2e00641f0802e8d3f008c7588d03003e08140208e4703c507a6307860d0bd610bc288851303d22e9c34f8d1108ba17ac32f86750cf2345c666876b0d9b099c32d469f8ab2157468b80f301ce0f8c04081c683d308fc32f8af515f200fc0118e711dce09341cb84590cb619d468b876b1a22056410281e303ba010417c86cf03d235fa1e3cd13047e0f1c309c59d0c3917be2ea85d700890f1e68981051a1e0e4422c85ef08620fc4681800b01be08fc309869f078e2e9a34fc033084a007433c8ccd0102363402b43c79a26037c0828d0f0722116460585ef086208fc01f8e711dce0e5c0738af915ea0fcc1fa871f0e521a7c3e587df0e46345c31b818905020f8c1e38831107a0a7c41d81e504b517be27184e51a2215ec6fc456f826237021c8c39101bf041468780df181617bc21584490ade05b40b08d1118be11440928d150072058462f8147020209e458e8e428bdf037c60581051a1e15bc0a3859982da05846888c5f09ca041468781251a2614ec08085ed0632345413c8e2508c2390400a8b1c8adf344c06f8c0b05fa333411c845b1c622e9c6d6824d00f200e460542fd80fe0bf21c9c26500ed0bf6132803900e1037e68980df05af10b40fec23f05ad079e3918e970afa345a06fc1e701be014e0a381051a1e344c57b8afb1dce006c072805300ce018c12680210c0a390422c831903fa317c092825989ce04020fec131012e043c19780ad0156006421f86e303a6111c24986be80a7051c77380e50036343c57b8afb010207f408d812518be058c0af80971dca02b4029805b005e0f7426581c883fb051c773808101ca006c11f8af715f6384c21785ef0be2099c12c8c5f02c6057c09880971dca02b40fe847f1a2e1c8c289425984ce2bd457c810101fe0c6400380010126389403480150726014c18e81fb0fe207742cc87ea83fb0f8c34682b481bf017c0828d0f1a26037c666823903fa046c0928e2318be344404b8dc109ca044438c84fb06560bf42b785590a1a11fc2c282588c23007c20542598eae03a4056801b04b115be02f8af715f615bc73a8839199915be2728d171d061574043850d0036039423f80ac85fb344c0828d0f0e46345c2c281051a1e344c3918d1703fa046c0928c5f012e044406f832b1b8213ec38c8af715f63b320fecd1301be333411c81051a1e07f42ac82fd0c3610bc28842fd83fa344c0828dc71a1d07f606f8ccd1a2608e40f381051a1e062457a8af903fa187c30d842f0bde17c4288851308fe1b34308878105fa093472083191ae6))) (q (q (ReplayFast.packedGroup 6 0x367279dc45108613cc657c8f549cbf01cc72f807484f709ec13e82f29e2312447a14ee78ae614a274dc2731d353b2e0bc817b05e5397e1d48eca9a2b157c7734d1180fa36125d3c139012e045a57bcba715ee3c4257dc55f09ca3d4a57bc05319323cec0958f31015e302c57b8afb08b600e437584110826344425484b90abe1394287847f1cbe3dec0a381731ede150406484511a2a007c04b85b70b76202420480b10b520b341794f7b815e302c01c845b00a636cc03c82650119397e00f8e5e9edf014c64c814702ea067c2af8d109ebb023c00380b3058e07827acc8210e59397e0298c990256140462f81451cbd3d4e22885409cbf014c64c855f02962be40cf808f1cbd3cee5d38f111e6238246874f2f840a011a757c2dd03012be60a58af589d603fa3ffc57f0a4d137601a803705e512ae0b98eae890b3d0c21f439988e612ac24287ff100902be0578d0f00a6326409584dd15ea2be4213839889bb014c64c8ba700463dc468884dd1e5e1bac00688091e213ba600f88098886184a26ec053193202bc687812b1a263d4c57a8af909ba0e6601986eb1a22114c0a7855f09ca3dc42a0854500ce067c0d0850f005600a41cc82ff08e61fb440484ac89bb3cec0298c991a263d4c57b8afb174e008c7b88d1108ae12d4375840f0026003401e803b1dd2127420485891eb205dc17980ef01620c2426e4f5989f23d8c08c8557074e377417986e101de02c279dc053193202bc687812b1a263d4c62f84e70292040407f83190002018c7b8806108aa34441268d151c9a1baa76dce6d0fd536c607780dd05e502be029805f1b62111476d811b1932047462f84f3012e1d6c7b08117074a12642948573030a0b8406e82d1015d3b6e6d88f5900a632642228af715f63b6c010800100461bac5d38d1108a6053c706806718be09342798f371a2a095c66685ff048a0894113801103a20cac79d84b903ea105279dcee505e603dc02c4edb888a014c64c8f3b1ee2344422b8573096a153c7ae8eda9b633d646898f6f1b62008c5d3805319323dec08d811d1ed6317a77bc0ed1ded376e00d8dda9ef73d646898f6f1b6200843758d110002383462f8023174e166c1fe847f003603b47bcc1391ded3dde04b8f649eeb036c1794f73807a0bca6d8c05319323dc468886eb006636c27b8c4531ed93dbe7ac8e091a053db60a780629ed7025c7b4c01b1ecb12647b24f6780363d9607680ac9ec712c423e4f61888a1d24252852e9ebf17e43f54f5d8892115421f85f91a293d6e20c8f169eb310642118f171a053d4e20c84231ea53d5e01180429ea736a46814f4f8c0a1faa7a0c55d0a19164e27381250205044e0e9859280a7044c079811300a601ec0168f410036015234fc30b0421014e08980f300a50986130822480a7302c0298d030d3e3d3c7a98ccc9eab1bac6884f538b4208c41018f171ca60ff27a7cf4102261a7c040801b1e9e015400986e381561b8c0564f518e220cc2029c11301e6014c7a0811308863b8c2d38595003a101434f8af715f638242498d0f1e863d3c66682310406077400381e3058e02ac04b8c5f024a383468884570d9d3d3e040805b00aa083400982d101553d360b6845f1c613d2e03d84610d6238747184f4980f63d1e016885188c221427a2c49901692c762308b1c9e8717f42fd86be9e83109c0894f3f848a3ada79ec1d30b593cd62798d9c9ca711fc1fc8e5301693a5e2fe85fb1dd5368e75686bf0bfa10fa089c1131e622e9c7708f1100a600e422d841108262e9c6668443046212cc79a85f90b6e388c74b85f915ee2bec2d38da30d7e072c38c8f3984f208aa79ac0531a2a07d4783824d00f205842ff822b1b22388a74bc01f080d388e221843e968313f41978116958f114c73841139c46343c08980871d2e2e9c66682090d3e084c563884682272e9c0898f1088f7007c5a04113974e302c798805302261a2c22c85f90886008c23d8f27848a18ba23dc443087e2bdc57d85a50b4e11ec00684050d9e3bac68884fd1e7111ee57b8afb0dd61044688847b08a61afc03184fd1e4d044e011869f00a6345422a8f3500c6005c00a81f5028e1bac2098d110872055408944d189a2072279dc4ed09e6344479ccc5f1dab114c76a4e239e62388a76cc21310e1388e5d38053088a1a7c57b8afb1cea340c2c08ed9092a14c427884ef08061d247114f378bf23b5a05ac0b5001e02ba79ac4551ce20934799c5ff048a0892798cba71e5f108c7884f2d80060772795c16100f1100622185a50b4e1004756852f0c4210fa793c15518bd3c8627d86be9e3311143158efd8e923bf2721c1610add2b1e0928ac718bd2d1600f8b448d9f101c20286cf087d1a7e34f8f211a0600cc78c8f271816390c68a8459082616ec2d08f2307fa06d40d8808108fe006c27080591e530c4c1084f279e321a7c0198af700f6116c209841100361d92721c69f1c863c64019818915ea2be422a8f2703620204666825700ce0194001802b00523ca40fd801b00b13ca6147828b03b619c41c782f70b553c9e34f8f191e4b00cc791c01b1bf53c860298e130d3d371e00e8dc69e3f1cf435f4f1d888a3c6e3a1862a9e33109c34f4f178b420c7a78ac081003a03cc6e34f1384de196a367c4f70b4a3baa34fcba71c86014c34f8245199a0804367845b0072) (ReplayFast.packedGroup 6 0x26d436886d900a2006c05880131b4d014638e903117b2014402584091a8a266c08d80b4933707ec693899b1992020403d8d5919fe30e411a9059089e40ec143905b883611b282ccd2719fe08d41498359051619cc18c824d20b1266e4cd8d58a0b339046b7499b83f6349c4cd8cff077241624cdc051053e0aa411d841b133541666938cff046a1a14149504d889e11aa818c1fb206202d428f84e0a06310640228001016a046c28f813f027233246438af91ad612d426d4e818006076a4dec1290246332464381ab1d0126ee0aa8ea0936b1d2439f80ed17b21b6436d81fb019226d420c8046936b26d46a289b98882100a4dacd5917b203240fd841d008d26760a180b491f3151c1d6877c91072214233888291ef0d3c1a9834313a923d647b833911ea0cd447c433991ee0ce419f899c92fb40c44be85c712f1266e4dd89b90ba626f247bc8f713360d2c4d349ad85820afc82649a3a0b226d44d183351359416682c89a70682267282cc33b069a266a82bc41d008541562278064a0a7106c2108a668a3303a428c50518282413e3a3852aa09b05041ed87470701412e101898ca03b4074225846ca093306469e8c6b1ddf114c7774e678b36399a823c6891fa1146609f8518a0831654733503b8d0a0a3a733c41b063d1ff637a86ef09b51eb616181d31d59146627884f30872146413c9041208e1ff473387432066364481d87aca08f1d1c81150458b6e105a821c6790d0a34ba820c43d08721bcc378865ca07f08c411d8cd2a07b3ab439f84970a5540ee39f86df0a5501860118060a0730ea41d28e24a033125c756451989da13cc28c843d093214ac3a187470e7e364481c818705ce0bc475687ad03a6099c80c503985da0ea43d65037889e019a81acd2d02aa304a80ecfd3182d406e80e901aa06710f421a86890c5540c62f085cb1469264e2e485df0bc6264a817c6f30de2195a816c023008940ae0088228a05300ec209502788423f4a28cc5192045409633b8adea047126429550218836166c51747ad9c4a396c1618eac8a33070c21e84390a321edc3d687b90cae407e80b84daa03b407480f85e30baa263a80fd01d132a1774526501d8bbe17942ec898ca037406c80e8a2f0bb628da80ec5d70bc228c280dc97b12fa174c4bb5019849608a280bc40d09c11ff627884f3086a10e413c87fd1cce36447204e6783863f6c73350159f021bac01c8082a02717b42268430a02319fc2374837906e403e3078430a01b11c430c84190b2a102210cc76b04313fae0998feaa01708e4333861aa013051c2a7500780721baa802c13d07b6070a801c12509ce03fa800c4350af23ffe25a8dba8a631304208452b8a5610d42984ffd887a043c1154311862208527fdc4f902ca153a7fcc01d084a1d921e3c01d078d3fde2ff82289feb11847184ff38b0a0f6c0e44ff181d63fbe16580aa9fdb1d1c1ed852b09821f043e3864b0d253fae21b8435064a3fa608b8fe7802e08a27f2c0970c6b0c9408b462d8c5a10dc31a4fe383ee16f2387c01911b207cc179470d8e1a1c3c21f4fe18b5a16a4404c01f084620227efc27d02d601da7eec441087d3f6e1cd8e8e9fb306dc1b783e89faf06040c381a51de300e47784fd58dba1c4474782dd05a137b6083833086031e6c18086e71bda0f127e9c44f08d93f462fc86309f9f1c2c3bd4e5589ca39527e6c4ed08ba10fa39bcead0e6e149a7e5c45d1c793f2634584610cb13f1e0ee800300893f16226866b08d93f0e11f8fc18b3a07727dfc017002202b27dec55b08d11ff6132860508c22c743fe843f002a05846c88e249f4f15fc7d34d0f9a1e37027ddc07f02da071a7dcc4ed1f493ede21e862e9f6b10f42944fb38aea36ea7d8c489092e3d0a6ddc45d1b75370e0988dc29f5f117c0b680729f5b15a42354fab8ed615427d4cc63181e39e468f4fa78e86149a7d2c45f0a9d1b8e37186be9f47114c0a780669f43004c02c4f9f89f206127cec5f90cb53e6e37082d09e73181479c4f9981de02b27cbc0c901613e5624e80b09f2700541124c0b89ee302a7c8c4f709ea32627c7c679051d3e362d183fc9beb12e420844a5894a37d2057c49d015d3e2e2a084a908213e2612b80668ecb116c01984130eca10427c0c033084e1baa6c9c4551b253dde391856b0a293dd625a85bd082d3d9627684b50ae6105c328854c874f1c5c1d387789e63051c7504d0f874a045a1e3c02d084a116c1e34d0389fa13ec64c4ccd8c023baa64cc5a50b4e1afa62fc6f7062d302e304843e95ef05247504823892a02be211840480a7014c64c8af7003602bc08d811d0256317c7bb8d0e815f2bdc00d80af1816116c0168f75199a08c44118d031e62025c00c81cb1b113cc64118d031e62317a411c0af1816116c7ba8ccd04622bdc00d802d1f0202bc6058af7005a116c7b280531eea333411888229ecb2bdc00d8f6515ee3b047988d029f0f168c6c04f31815e302c22d8f75199a3d6c0298c9904622bdc0168d89000e3cc27c2c5730a4d3e0e222862e9f03025c00c81cb1f01208e0a2801b085203b424e8059081202d40fd88229f03006c21480ed093a016420481fb03d13dfe0a38dc09efb08c46c44f6598be025c09c8f649ef70b1c0ed4d818bda36027bac0af18162bdc688c02d1a213dbe07b8f749eab1b642d44f5389da)) (q (ReplayFast.packedGroup 6 0x3f6c111433f93ba076450942ab802e0044058415d9362270c4df82a70bb6258207dc3bd121e35e409c8ca901f608ec0ae40fb853e0a9407d901b08320c7a0aec3af133e270c6df83351d4e26a207dc29f054a03ec0eb89e90f4a279a07dc9870f4a2612027c1390556057406480fb0236013c1a183bd067d0d0e08d81a3067f33046248eef17e601f46599061171d013e1f5890f1416284c1fc8a05009e0232155c0c91af2046c07d8ca9077a068a0aec0c901f6046c0ae81a3019203ec0ae811b189232cc155833f00fa2e3c82b841d00420004235842b089a03fc663814704e235da19fc3eb1926282c509868707f211c20aec53302360edc1de83bb0762312464980c919660aac03e815d171e415c20e8001133611aa155ccb3010a2fcc026804f089e406c0ccc65f08dd05765658acf00be01f45c79057004a009c0ae40fb8236327c6bc81391a12318c0d1819f190e051c0a581491a3e303c22f807d175a014c82b841d08e20084337807904e2349205ec4d500a21b743a486db0db21cfc3a68501016a0e6429484ed09e635e437680bd193e347c6318565023a23ea05ec6dd0db61b6436886a3120203ec0cc80bd0556277482c8fdb133e0d0c4eb42ab877a0eec3d2834f1926279c152899e817b1a8c360834b067e0d4c1558a0b142627c41fc8d911bc628144a98a1b099202f450742aba0b23f6c4d4419993d20d2c1a98a1720b2270a07dc6dd0da21a8c07d82ab122627843d4819907760d3c4f68c93054a2682489d0591fb626841a189d885570d2c19f8353055641647ed89aa855727e46c88de312aa289c0c78539198103ee36e86db0db21a8c3d3878d0f4603ec19f835305560fac4898a0d143a27f41fc8d911412255c264818f142214dc66049139bc637bc4fb89f30c9617044fa42ab8556244c6f189f7054a269a489ca23054a26da155c9bd1fb60aac1d08a0281f703ec1f589bd05560e844f740fb93ca3f3c6f183ad13aa254407d818f1891240636e86d111f6240448987a70f46243448e891092031b4448c87a90f4e0ef41dd83491282324c152890092331b4436c89210d46248c49390591fb6240419e891892471e343d185db0b8224c449489251246192c6f7493187d60aac15388ee924324fc3d387a3124224f448ec2ab07d5243e1de8d1291f71b642d089348ddb34246548d3d18d604a41de85650296247c46f839f13790e663a6873f0e921b7402884d508820e646848ca91a5e04a41de856d121e247c1f59059054e23ec0ea88ea87331d3439f86d90db61d2436e805109aa1b4405a843508660324360850101da0214376906707320ef406481a3033a15942b681471aa23ee42a984c9123a0e844de439987e22e3c659841d063e0fec0239057004a41a42b08cc1073212d42ed8930a0d3176c49c5067810a04a45c78cb3083a048c6248e79198241962258fa98ac211aa376c08500be327c5d680530ada1074376811d20763ea2376c56d12721bb40d1491d877a04a448e5063873e060417083e889ab1b7436d851f09aa02d2689c3bb1925321e64f83c119a526e6227851c9237181476b46ed8f4a11c228ec41b08d5135628e851f00a21d2436d86d90e7e1d3436881bb01da26e43768c871a122ee41de84d51a5e344c094891a9a270fac15382ab2035246e210891a990f1354368874d0e7e1b643a480510a3a1b6c07681bb13721bb42ac8573190e0ef48318052990f032464390651a2535be01c8d6ea0cb04a40d15063975a347c830c41d2077112c2354d6f88b61042643cc870cbe332620d8470817b14f405e8398990f106c64383eb054e406a643c681140d247648d891d07f224824dec30d07d11bb60dd8ca90dda32ca4dcc4d508051bb60dd8b8f09aa107406486ed203607ec02349b58d0211c2376c1bb0cbe1564237844b0ae63302028c7490e7e40ec02880ed17b10146028851d20761d2439f86db0db235642ac80c90dda18446a246ed883a0c7c02385d708e11a8620e846a80a31d2439f906117b2356436c86db0dba1d3469380512076032436889bd136a332435486a10252419c61c89b9004236cc22d8147017e01d40cf819d0ac60ee46b58cff09da12d472f8271082e1bb42a649b5990e11046a29067187226d482b4c87a0ce30e44da804320ae106483249b5800236cc0b08c87024626d24decbd90192349c4de8cc9025235bc27684f31ad6321c0a590629adf349c664812920d235645ec80851ade106420e9065880635126b7c0470086008422d843f1ade11b4832865f063e406c2118d449adf116c225844d1ad63d946b7506997b211046ac808d010a351420e9057063e011c010800120ca10ac225844d1ad635bc1388d77028e05d407f8c86a0cb175c23649bd9a4e03240d881b920d230e403f8d5919fe26f483285290882351420e8ea8a0d71134339846ca0cb349c11d8d5920ca0c6412588f4a0cb13cc64384e30206000483250699ab2419e01189b9a0ae010c6a28419137141966bc90571a89418e0cf85631ab14186076903aa0bf1104205505d828e35da82dc44f20b5416615183eaa0771d2439f80510dba1b6c36c8d791a8a39d45ec801b0162004c818cf5b00b126d60118c391b66051c0b680ff09d635aa4cdc42b01fd0146368873f0db61d2436e89b500a240c45ec40518e7e1b6c3a486dd0e9a) (q (ReplayFast.packedGroup 6 0x2ec47d68923089e113466b8c111c5634a27f2cfe51a4e419c836cda91a193f967f28eb91a4641a622e84ed088a366a833cdbf1d822ec282cc67708d9415e22b843ea0931a144f9501d8cee27ca80ac06300ce15042a28021095218f420884591a5100c601180309fdb11fc1ff4fdb8896156c2354f838bfe3e0a6dfcdbf1a1a014c20e8fdb063d3f967e28d289fb736fc2d08d0c9d73112c75c4fc380463dc27dcc4e50a213ede21088aa9f4f3cb40204f8f807213526dfc8091a4e08146df4dc389f2370a7c5c68519ad3dce64c8d789ecb13942894f3b8bfe0892779c45312013afe00e8ebe904711044114d91821e364275cc56308d539ae25a84d89cbf113c7d64e3588a6018a703c4e51e7536fe2ce823f1b7e34a46ecc5ed0cc218626dfcfc3047e16740f181cd0006182c6df824b1c0e304471a8dd9176138d62ce8033050218dc22c8d17089e19dc236806300ca10641cb825b08261f742d8881d05f6179a703c60b047e3f0c6df824b1c0e2ec4715c02d00fa2af2703cfc30006376602284211a2d36fe30281cb1d72089466b824d1f1d36e604b81109afb16b422185a89a4b1df46f183a107051fe6382872e830f03140c347f58fde376234dc7f50fde1fe43f282c90d360c72689c6cb0591321e1828b178dba0b42362c7a705f71b1417d4a1d87561df2361c44f1d410c06361830094271cd43e04a0d8e8e14b2374c7070dd10b662eb831e8057283407f4029805200ac16c4a11873e0fa24fec68508d902e605c80b713fa28362158062867f1a3c3a2863083cb1d3c31841998036381a07bc6d30e01027e04f833f1f022ee204fcd3d033232a469780f7142228340f2833f1772027c32f8b15162e11bc80e85590ac210646a280f30066116420984110c9a192c2db85bb097212cc4ac85191426070c7f681c91c820e940c382f3065e1bfc35f804f0f81284e08d8135209106666978a11067e06645dc40f7867e03dc5dc4a11867e2ee422780f7183128366978a0d1a6d283e101828e941b0cfc5dc865f130e275a400c8010fe10cfe6978421067d18d6279863493d31cfc4f444bf882e12fc2094a0b8e9a1afa504c4f3027638aa502c20104620a4a501c325022127f604880b701fd27e609b8fe48537009414d49f5897216ec17949bb88a626ea4f9c56908dd27c618c8ef293630eec4d849e98e661afa4ecc45b007236cc20881470952150219fc09f19be34bc100803f0cbe36d47e9824d1832116c01c8ef100f211b4046844b02da34f20f2c09f0d2503de07b8d2f00f6109c0f2420b8c0a19720f2cca913b2027c32f846f0896405469e40f78072116c04f8ef1084e104c3268692813f079404f841904162c5458b845b0072104425c833f00fa016c07b8e5e83cb027c69781e513d10e4622b839093df12d407d433f867e027a4f4c421177107966978c19089e027c20c8d2f0416197c23781e519520416040810483cb2764697409f9a5e197c4f789e8808739c40f2802300c6010c05b8397013d27be697865f13de01fc654846d089a350c238868d0ada35124f7cd2f0cbe11b42268d4313db09c477849e99fa630624f2c01503ea104a224c0330825082e1058d2e8533378c32e420b962e2c542248ca905520a644f28bb904163064227865f08da112465482a913ca2ee420c8f2493cb0a6415489e11de230624f0c65f204d1126697865f05520a642248bb91de2409c60c49dd884211b2224cd2f05320aa40198449033306644ecc56313af3e0469e49c389ce052408044498892113c03a8c18937f0e346dc420b805a08341058e1d00e126f612b828e93631c9c1ac49ab87ae38d24d4c00101fd269e0968e6a934331ac69e81371cf1267e09e83db070d06a60da81a91b65266e03c81af00e9191e0b684b500f2105c2a8824d0b621d7432349878ab62586225846e82cf11b40b3847092af0f6c1eb869692ab11342258d3e92a710d47db4951803a102249fc72b0bda186a49ac461007224c62db8412924f1134332846e92471a142384921864a089a48ec44d08d924662fc84451f9a1c5421f491389ce048407f490f825a157c2728eb2920313942af8f71029e00847c548fb864a08a2376c42d047e1862373c12b0a211b5e0b68db289ab108c37544c98e8a18b21dbc4ed076311147d342d58d0a36b206bc2f901a5034606b82d501a10bee17d86e6873300ec7b94353816a0d3e36b830905a10d0e0ba8118867f2ee42108d2e81f713b422b854c817b1074011844f00ca018c0229057016e0e5c0f2809f860635f2028c1231ddd013e027813f0dba1b6c07480b4809f1b643a48051009e027c07d856d0179057607684e081f735e465440bd9af234ba04fc74d0e92014426a80bd0a4a013c07d851b02360574064809f077a15942b6819d1aa2051c0768085096a3ee204fc0c9196603b42b08085171e330482b845f004212d421f809f082e3d940fa429b804e1fa20aec4d50db61b440ae40fb993e15b4029404f817a135402887490db61b6439f874d0da2013c07d8d791a1205767ad84e081f71b443a6873f0db21d2436e805109aa02f407d815d07d60cfc12589b082bb1b443a686d90e921b7402884d5017a1cfc07d815d20b20a7c50b8a130bb625c20aec6d10e9a1b6436d87490dba014426a80bd0e7e013c07d86a302ba04e4155833f0536) (ReplayFast.packedGroup 6 0x84402c8011207145e63029178a2fb3e043878d510462168410181dd000e072c8b982790c0a31d48bcce2522f208928bdc3c1034545e6192824aa2ef348c6a94fab8af23eaa274c5f509d210c28bac4f3023145ce08e8af8a01f403c288515d889a45728b8c0ed093213828b7c1410a5545b62258d68a2d719ac67e51698ada11c28b3c2c1058638928b2c00701fd458e16580b49c63116c718516188a2432a8afc45f02da01e208ac133087a0452589c161162545762f68642a2b7051c6d9507b8952051c83d4e518b0a39428acc59b07de22ea8abc6f50de215428aac59b22a708dc395861ea2a30584504514f827e02b28a6c16d0c89452e39581270a21452606c89590385451e7538e409f7b112c7de5145896a154202ec16100b9450e37784dea2832c5c05a513f877632da89ec71d0a55047e0a5811ea277051c15e411f823e067289cc8a1118244de1d0877ca26b123489551338cbe2052898c14b09d61512897c5bb082d44b604b8180a25702647b150b588c209e440a90b500f144a674d8224a1e312642bf90f10a514176010905ca24f156c5c65125807212d420b47d186061f4406a4f97833e023c7cb5123887a27e2105c4610de21bcc13c820aa2430b1415f80b0a23f15a4677511d8b36187a88dc76b0af21f1206dc01b01b602540565119805a3a5288bc0eb0596267288ac137022d43de03a843b08be006411580710183030487b511382f6444613e8ebc9cf3116c73c4e9f846e3a7a752c45f02ea3a9408c510f883e2f0a886c41f1731442e18c8258a21309347785107878215940d05105803603b404b81370159440e0a584eb0a813f2627c8fc8a2030c941c150ff8466186287ec13b0a5543ee1928180a1f340e40c050f7874a04340c050f587820a4a879d0190a521d3475650f1a0321cfc75650198a5a406429550ef825206825d3c4f3174d43b62b590eb877a0682874c129025e32ba873cfc90289439627381250a21438e21a843d0c6139e637986f50072105a630c11b0252318473c8d18a1c3139c2728b7aa1bf11342258d5e9fbf156c2b38bd49d33039474c40c380fe09c484f8fdf0bf21184345865b01860acc35b83e30ef54376124874f0c59436e5c9856717153c9e2ff8f2682f3151c2a584da818f00d40bc84b7012a037406350d98ab6159c66250d78de6105a86ac24903c9368e2228da2a1a704ac68a50d1888a18ac21e8526a12310cc8484469889a19ac23450cf8d1e117c13885f91cad433622590cb89d610c2864c4e709ca31ca863c4eb218b052c08050c38bfe099411350c18a22145421583f908d542fe2ff826512410e1615f82c1070942f616282c1022d35862b1856d1ac142ee20d89fca17316140e150b782c238c421c8e42a16b051c3ae8544a16713cc4fc50b189fa3c82857c02d215b01ec79143a384520e8c11250ab88be3d4a83bc5ff20ed42a600b8110a14f10d421e8632a14b106437550a38ac62582850c42b0a21427e22f816d00ed427622f80789f93025c08c4efb886610ec3194d7b8d461acc2d642b19c3a3bea061c27108c217e47e48abd0cb60ac4159807701860eb41858d7aa137122429750998dea03141794fcf8e8a3f3a84bc3051421425615882b306160852849c3df055d34962ff8f3d0451344622d8d108d370cf434d493f848224fa47bcdef1a490ce647b83389eeb115c7ba49938d0a409a4bec99312f93fc600d8ff08a33160c28c4fd9860a3f627e4c2711f9132861238ca08dd30e54374504588b24112828c58320a13f561b48fd49fbf11847ef4f6389ea3d8a057c01f015d118e22f8462990f0dc464341138c0e044a848c43b0c61079622281e4a11f02041eb82b6a11b1a1482d508b8e9216b2844d07d00a53dae09c8f6aa10f02fc0c2508588ae3d4a841c4f3026a14b2840c74f1a2d41fe2ff8630a0fb106c7e2507b89ca150283cc63f0a8941de1928fe70221343631e85448e1f106c78b41ed8066109c6ed801b012e00640f6907282bf025c68683d7026227e41928243087a36e4114837d044e057c00a801105961c3a501c1471405058e09881631b720e6c0e15075845a3ada839c01b012e3c8c072813101020164055830704213bde00d8ef6a0e3099c490506f8036039440547d78fae195a836c09720cf279400c50158b1235c2501c097140515de2bb8528938704ac4e14f8b884e376a7c2c56708dd38ce22790589c570da41a74dbf88363f6a1c3c13d070d365609f852a8c27007c3094d29883a11b215ec1391c650ae615e82b903b5349e2788c989a4708cc7c34d1d89da3e1268bc4f3027614ba686c1331b29335e121832104c6088a650c5ff0642089a03ec07d1a2d2ec612b8db480fb01f46938dbf1762106c6868ec101e63e0468e8dc71a4602047c58986982300cc3ea407d9a4e01f420d8d0c96033dbc02c407d994201f4608844f1a4e10646df8bb11d8234742b48f811a46053c272901513e51d96016807b1bf501f603e8cd71a4e36fc5d8841b0d0a34347c08ec11a46261c68e407d9a4e10646df8bb1160201f420d8d0d003a1d92693cd29194236fc5d88f171a1a349c608807b005a3ebc6918fdb1c55349e7e98f8b1e2e349c6864fe58d0a3f4a715cec11a39349e6df8bb11c56384c6934e2b9a5232846df8bb1010203946e3906c9a533f9468e85691b7e))))) (q (q (q (ReplayFast.packedGroup 6 0xb4905521388322762908c02d241f006c46c520d803a2362866c59d1175430e12290c28c7313ac0a5845122e6002486685450c72428a905c429033148262b6846ea40f099479942ad84ca0ab26f8c6a71be13da60a18f688a5b1d3c2228d17099614b258bcf9b162e18b2505c4ed088a15d45055205818a105a630c12b18c1480e24c83b09d1f1c447474fd58b5a1b8436f82aa9d1f3f54747836d015514b63a7852c94171d0c7f6473b8e76282a441c883111135862b48d60a40315ac6a451ff84860892701ce03025604745bc51fd92fa28dc51985cf12f539862228e60a3f704f43a790229f1700cc7c54c6398c6048c0978c7c98c7318c0928d1aa3f30ef41ac51f79f3e045a8fac377016147ce244847c9227052477689129f0f12647c341df858e077a8eec36302313fae7f591dd0c5d47c611d8052a3bb17fc8ee51ef824a3bba380c033084e016438084e09d773aec1d14fdf9fbe2f242b08bcea3db0914318457789da04fc2bb51eb86323f228f4c12f23d143062b38727218147a63938e549cd715ec73551e782962f8a8f2c34f09c1478e12282b68993092426451e1887a14ba8efc44d186514563938514a3bb0c94318874b1a49476e04b813101551b8e2ca8f26817f074c05f86e2a3b30da405951d784c632828eac4f913f1474e2b68bce9f7f1d3c22286329c07380c5c549898bfe02d47ea8fbf045125c64c289890f2625c28e7c3a5030909ae13591ce9b8304dc6e051d188be05d40394daf8c0a36ba8e7c26f05e518d609d8634a383090c8e051cd84ce38928e5c5791b75472634691c78ed638fa8e2c44f1eae3a840c9904c9c7f099c71f51c39d6e00546bb51c193f210f449051bf84ca3af238bc7171d6d46f61ec82aea2d319ec8b44faf89f215e476746918d2201fc7d78ef0a377107c5e3471784e2389440a82430e2e0cc284fc2c1058608aa7ddc12f024631c27d7c2650d210ac603f909f04da15ec0b691571f5e00dc22f80d905620f747dd51a780fe4696132909e956f17b42184ab5956a2adc17949cb88a610c2348c9cb1cce3ac43488edd178d1a46733859b047e1a448d380528d2336a411f86911d62469404080f3083219d46d585eb0066015413382431ced4696733859b047e19d48dd91a500a546ee733859b047e3e3433a847f2376187a089c5b7022546ee38e8723233e2efa8dcc26704860aba8dbc053232b090c75b4f25854222ea348c23f1b5210644e58691048646dc7339195178a020479251b78832107402991b71ab6309439285a300461874216842f00c63e340a3847f01d245fc6a6812f1caa14446a985591cd546de20e85ed0b46186430e86630e56309c6a7802308aa018c7c6814708fe45fa348c23f1b52272c30583f70d220fbc20d859b1392198433a8d5aa36b0d4c27051b3806610528d8c47d002610428d7c6d90ea146b61b48228935716040798081135546ae09f9022a35317b43308616a34f19d48d2c7250c3d468e12189c8a3430b2c179519f8b0245ba156c24305594506074813f09324504811519b827a07224e5cedd1395466637786f10f89272e7338da913961a3420f8bc5232b08fc69149cb9b5210642c2860b07ee0fbc2cd83e3083e29b4538823f1a462f1422c89f5232a1c74223870d2336187c2f585df04ce196432d85bb0eda1eac06c89cb09c2090c2d75195883229c4536858507c611644fa91990bd6099c8ca86590cb616ec3b687ab01b213828ccc23f0b0a10648cc519d82ca04cc1928e5ca33716148ccca7114da166c6d5861d0cc21c745e289f588b21f1c3e186ff0eda0e6420889f50825465e1cc86eaa32b116424b84891cda196c32c87670b6e1afa8c9c5ed0cca186a8c8c5ed0cca18628c7c5950c39463685881189ba703946e9518b839608aa737ced70cb63f342788e6ea30b03bc24f84e0a21f04ac7485107823a052c8834e918e463a427cbd17302963e5a7f6cfed0a4d14b6279813b0a593a361158e5b1d192476332891ca21b3a9c6f34fb98abe3ee287ec74721f942b61268db4a09f050c2954f878286413a2a0cf870e1e150467480391b521064856910c9f0f1c3c2a08ce9047e1c3c2a08c8d007233a42d18da908321bac673910d0036376c0fd81dd000e072c8b98019012e314a691c5ed0cc236aa2a0d10f1a46443c38785411f0e3ac473c845b007229b45e280e904f23af44cd8f0b0b3636a41fe841908fe104c27080b50b760c2470e51838b0a1f0a887c70f0a82443c78b4f878a821c3c046918304723e1c3878541011a460c7589184a31312642bf9016a30f0234734512d812a44b28c2c03910a22f128c1cbc31cd208c4778824d1b5a46063368d56a0471604811517f81d2160409f852b0386321c05a514f81d212648a7517d811a21422a0c54122f301ec76945418e1e1504659859b084e116c01684130b62080c33c82391b7a45de30f829303c6179c1c6834d060119162558ebc8a83109c7c0870f0c8a1a4c076845b005a104425483f722f208e433c83ef0b3645dc46d8619085a10bc1018293033606442a0517988b600b420989e507ee355c33683ef0b42080c6da88bb131a09340258d711cb6030675e80c100311916076864522fa166c1fe847f084e116c01684130b76104425c8f811cf245fc0c0827922f20044161805909560c1c155517f85ba) (ReplayFast.packedGroup 6 0x212c43f8a9b047219fc540818f049a2a7c84f844d086e10f48c8919313e611bc38e8a930ab2149c24a85a3150d21fe0c7824d109603fc16182c104ae21fc33f82391c4a427c56885eb086e10f422786190c3627cc237871d1696156429384950b462c6243fc2c3058238945ac418f909603fc140818f045a22145668a9b0d0a21fa442c0ff0cfe36f243fc44f00ce0a440ca846e909b11846bb8e3b00ed212e07f882985860b042ff822b0fdf0934396c6851b79185611682e287db091c171c2c305823fda111c44b2175063e17282e305860b0411182290c0a09fa0c5c18f0326062c48f418f91ae063c46443d99122225c1a088a483b3080453d4109885e144a07fc1d907b21fbc41480ff02120f943878a86821303fc54d83ed089a04221f6ca5905cf108482c4109905a2a7a07fc10901fe113c0a480630042483a07fc109029204742278063000203fc27180211dde1b0c17182e701f205f40428a75214a113c2358f1710c6108c396410987da042443f8a5c82130fb422786bb05ca0b8c17388210236212c43f86150042001442681850212220453984b50dd63dd42b98dbb083245a453f4881889e4072426c2c1058a213408c8a7309c615a480789f28c2b0b04162861490ff10848e2484b94ee008c3618f71028e212a426c2c1058a45d2425c2c1058a2acc7248b50905b0b0c16091cc905320740ec438582860e12410c2e305ce0b0416281111f3e42f230acf7100c6185453a47ef8e1e2aec1f287ee903b0b0c16082451fed1fbe530842114c20f6454086b78046367a1ecc1d907b2344453086b7157610741618da9240e2b321ecc3d90d6f0b0c162803905e9149624e9120870b1d3c1c243d98a4a07641ec86b7161e00e48528b0f09da00e439682c3058211ac22687ef16311cb635d82e50ab215b458d84b51b763dd235bc2c105861adc3f7872c8ec7111479b472d85861cb49038b508e5b00e435d82e51ee90f661ec872d161e2c5458580391a221aec1728f7520a6433c2aa868116351cb668890531e2d1c262b689b487b3344491a83d91616445453943d9858215a435b8b0f1632485c0958aa909ce4394748871d0e562c6c579868d07b21dac2bc87c28d6f34448298da88a4b076429282e305ce14cc0c086b70c7313ac0a58563089618e48b9811d0012024c04890cb218e440c2a287090342428c1c587930ec620b440384ac8d6f0b9417182db05ce1adc55a82711d791ade1619235240e2aca292c1d90d6e1494396844b1f591fee13884610bf21a2c32c472d9a221cb23f7c2711c491cb616182c50072006400f90528d6f0b045d3452583b23ae4688842114e507662928ae7089607642ac83ed14c61adc46c801f0d422b6a35bcab90a4a2b9c01080391ee22a0a292cab91f02298c2928ae50d6e00e454186e98842397a35bc8d91f02298c00f8adb0d37107478b462189f23a921e1c02d24190bde17b83351bca0f0a30ac1471c9114962b981d887db00cc90743e580664832169c0330331076655c82e305b648440ec83e507da0b4c2b48563103a2b92169c2e305b60fb43c083e506662ae416082bf1132224c29288b70e0a1b2c31083730c2a182c396882510421f943f782c905a60c72310c853025604745729245154d185657582c30582221430a88b30452181434945258e8e0dd4572812b10a5076655c921105820afc2928ad50dd21fec572856902562264449885307160bdc41488b706f622140ec86210d360f0a310c6b70d520b0c16087810ea2188411441d995721fec5728569242204ac429852515aa1ba441488b706f6221415f889303b222c2414c2bf11260bdc16088990d520b6c414884d078520a63658de48ff72ae490885250dd22b5416082bf0a0220a444c889310961c14365887f0ff60f0a43fc6a905b621363c0879b1bfe22d2425c8b70e8e1d3c5788aeb0cf61a64459482995aa15b42b18af1103b2b9c3a384ed1c511ba656a82c1057e225c448889f0ada15a42b18af115ca2b9c3a388a50e0a1b2c39788251042207441482fb0dd2228c453876b0f5e2bbc33588a08a4b2ae490882c1057e04a4425884d112e224444f833d068215b42b48563114a2bc45728ae70e86149428d8aeb23263f2c577484d95724844426856915ca158c57384ed077a2bc419982c124062bac120887f0496220243fcaeb0482484419982bf066a092c43f484d85820afc44c83351125212e16082bf109a212c19a884ea48b13cc85e52438a820222908c08924220232920cd911d7948fe2108d9ea47b19949195115883a36a2194c0970652445214ac2951d7948ee0ba91bea473090430e5231a46236ca91bd12d1d7941b622d84230072007c83652358cc248ce2f681fca4630a7475e458f8b1e16f2917cd4f0abe35528f9c4b323e548ae22f922aa45b09948e044018886050c3a78e09094635e4200852f887214ba7eac1d31fa948ae2768573125613b42228499226a34743a48484a3e702748f952299dd61012913c17500f13e9627c81751f4948963479224a1a315fc3a1844521a23ec43154d2789de349a912c7430c5939de2018409086e39da911c5ff1c4548862b18638a43f0c6408c521d8ada486e337846ea43337b47cc84aaa42f05d47e450bf849242fa90ac0972229048627381211d2147e639291f88ecb00742148764a417)) (q (ReplayFast.packedGroup 6 0x3472806c22b1c93005c08c4dc984fa35da4edc01513ab378c71247af83de39223bfc6551b6d193e15f830705e50eae1d5877e86ab1ebc327434586aa0d144ea4349865e3a3219bc33706a20d244ed4a559cba372452a8a2280af00cc212801d1b8e015c2619015236511a62348cd49ff300e4778915f01192aa62218aa89f970074212803300b139763ae8e5c9d3309e48e14d1f8dfa461268dc49922fd343e12390769a1315a486c4707812e343a1cac3950e0d341e27d91f289931a3c2644cd380f63a6264fc6051f952b0607f8ac0965b0764596464788ae191a480c90100a53276389843e981f08244234bad84023e9a480c70f1a1232745d6801d1046346c6838c9f0e1e342464e8bad084a3e04060844b1a3e24046078d112092334a68fc43315763afa64ec70f1a12108c68f8c0f200e030464e8d1b1a0e327c7a5c44b1bf710847d64d1f8842113c6838c9f0e1e34247688fad1a35341e68f8bad193a346c6838ddd9a42030217ec16105f934862108fda9a3f00cc3878d091a0e327468d80c101e63e7c0408cd31a331a144c34d078e1e3424668c42301d212747354c9d8e1e3b44684480b803e03a424e880a981b3e040604bab884e066257fc44f0d412bf62ce8886907f114c21880051ee120d6332915c8a07049422a81490a75086622e8218878f143c23f900c82cf09e40ba891481e30f8c8c140c18182347c2818d071c262eaa060c5031a0e2eac2148bab107e346402980f1181a113c33b89f3193a03cc2818d071b8e020466882390182348422c803308de159c03e85590c16007457f8afd0826104402c85b10b7616dc25984b903f62564147824d1c82059c24d8eeb0a62377438887c082cf10242708595106903c62818d07175603c47608d1881e32bf457f8bab018234842818d07003a059c20c80f1193a3444668905300a604ac4f98569085610b4287847f1d7e110c68f8239201903c60168f4b00f603c20b3cbab1a22334482985031a0e014c41f8d1902ce15541e3483f9756140c7608d06878f327403d83c68a071c3c02940c180a62eac0608cd11a2230342818fd30a062eac0198053018233442268419107e341c00e8ec11a3227cc64e80811bf520fe20d80528a0719ac02940c180a62eac57f8afd00664224683801d084a140c2218e6516b21654101872d046207741268257039608ac6068ff900f60302281cd1f047217b45d590891a0e014c3398281089a18dc125861b2322249c2ca8e650882346428184310d2620fa82bc41902092eae5d58d0720ae202468f4bab9cea2eaa84ec421116141c62108e32a0b319ac8134ff788c23fda82bcbab00a610844588052a0a71a140294ed98502108410484231db1411e1e0807ca01717b4805502384ae36f280ec68321e9403e2458404954f08fc33185ed154d3ffe32f8dac9fef21443028279002a10fc03b8d911c493e2622a8f888eb700ec04d8411018a1d6a7e5c24320e13e7e00e842900a920c600788309e6f090411a8cfe9d4b314466e815517f5193e32783ab0ef13a7e52a8dc914af295452b4e5d9d3e372452a8e5c9d3f1e2c3c987851449295e3cf8a5694ab1e943c78a549cbb1e2c3c18a2094ab1e6c52a4e49875242624d9c9b3139a1e244e74e3b8086011271ac4f3027214a2329c65303ee163a194c4fd065124364868d169c533e6c3154de5896613fa643cdd5027e149464390228763125486885a70b4a3ab41d84d9789da12547734d8f806616242094607803a3b8c20286df0c0d30462a0808696b317f421d80331d7e2aa423a84108d9f00343674b51a1ce39725a5c4f920ad2c6e6bd862a962b00b48e84b0f8066104c80a805696170fc4273843095e717fc303c6070b512bc62f686671d3d2bbe26a800d10452bae0ba855295cf1a2c572c45d238d21062be884095a303a47354acd8e8a411a2ccc2390b3210bc8874abb88fe434a55cce650c1a3afa55ac673156711342374915805a4272486c143012e47645d3490b812e363c00c48f5846208ec665433991ea0ce448a890b066e243248ac349067a2452523cab3156a285c3c98a46956b1e443d48a2695671e943d1878b143514c62678530955332647324aa78e46186a550c4411f992a7e03a83a900e51c1e383831c953711143a19046952715ac8bd4a87804638d253fc1d9116319dc0fe842d08d920a601c845b0825149609f80e91e89076629288b103b220a453f4a8188c210fa53fc81d15b529de1268a73889e39c246bc01b1b2d0766458881d03b1059627c82c1058a05921fdc45d1cad07661fd81d90d36235a530c74f22dd235e3428a6283b30fec458852520a61c6c126846d1fa6113446b8db5040207641618a5891af2bbc1618a82910b081444248c9840236d21fdc01b01fe0394890847f07e20b9416d821107f603fc20c8c10916314943878b14912f34442a04525803e03fc0748524910b080c531416582ca046243fc023247d212e126871b8bfe427a0c7c24d22cd03fe07f82811096063c2a0887f162a1c6c01c818e90ff03fc0c7828110fe2214448c08d1de122160c782c301fe0a04425818f0a820f0c33f9233163121fe07f867f049a36f2161c2c305823ce20c7c18f01fe212c43f8a9b0cfe2a048518a97112211c42aa888509da2a4a448cf8108422962442c5590ada3ffc550418f81fe) (ReplayFast.packedGroup 6 0x2ab244ac895066a22724c5c3fd08fe44f430f4397872e02dc3f4497d8046113c8e28e3a890b169c24249798ace15ac65148df9922237c647497795e6089a43ec78310f917662ec81e492df25bc2d6494b8a82337a4a3d21506523c823fcc44308150d1e1a387f89267110c30848f191da23c42e988ee925f005c11548df8abe156c64645c7994a158c69545c38b86171a297c4330a5d237609780bc8aa710cc21a855290333a8c060407d80fa03042b080528bbb00f422c912e8b97172c3cb87831289176621b91e08baf3aac02945cfa366104422c81f48b9b1bbc37887bc8b97250c4a3878b129517262e491fd12fa17342f289908b9347f44be8a4f0ba226522e1c8190b8628d42e98a328b8f171c2e48a490bbe292a2e4c5cd0b9229322e3ca31145a171c51745c38baa176452745c1a3ee04422dfc5c11aea29342e78a4a8a7b074401b90f68a7314e44c885c312f514e62e285dd146514de29b85390b96178c51645398a6e25dc2e4898a8a6f16fc2eb85d512f114d629a8537125e14f449d45378a7214dc499453591be237429a88e0937300dc134807088d30b4c670866519b10b4e33f86671a6102f62348ccb19fe02f406082d3172a3484029446985a602f40608469199e014c2ad8cfa8977114c021c043205911a61698b95017a03042348c8900a6112c20e89b917f212ec2a049b99372301c48049b985a62e5402980bd018211a46448aff19ea317205ec05305a62e5456c8ccb08d232244dc8ad715a61b5c05e8bf895b311a46688c8880b703cc214805a95ab00cc0798da692df35f4202446988d2333c4b78ed1199525be4b78b9505a7109c169496f92de014a169c9b905a511a60298ad5172a11a46068cca95ab11a4665896f8836313a234cd0d17f215a456c8ad5003e366c5ca84211f5a116c22584690aaa25bc0604d9b9a1a2fe44dc920a9a1b113c6868dfb172934366718ccb137203b46e34ce38836397a66ac14f09ca113c2b480671a1a27ca4dcc05319aa366c6658ce3199e373c5fc8f810182156c4dc4dcf9b36332c6718ccf19aa01ec6448c0d981a106c7d64d9b99c6333c0298d9b088624046e790d10181373e7c08cd49b3737e466acce3199e2e54029808719aa332c7c78ddc99ab014c5ca8087011a338c667841d1fb603048a68fc519a925be33b896f08862402680c7231ca933b60ba8ebc92df197c33b8681120201f41b885f90ed613d427b8f910cae102c31585b712dd338e6768ec119c533b65ca8053011a021c7688ccb182233b420e84ba99c7332c0298f8119c6030267fced1199d33ee8308b9489772b6456a84bb018233d47d4807c99eb1d0c8d544bb888a04fc22d84ed1c423d8421f84bb1e8533b6226844b089e33540608bf920d21502671cce31cce2402671c41b19c63ae46444ce38b02109c8d58f8b22e21d0c6f94c0d8896303264ac43100c6138c8044c4f831200fc029808d192a333c0958fad1cbe0c7c215844b17f2030401c8db30aaa47440a385d703f2313a64ac0531cce3ae483e8901018241a466a4c5d8ac201f2603ce6700a52e8e09581a29407053c7c4498f84ce3a12389c7130eed1b3e22b84d508461b3c01e858f0721057624e815c92a71134485c66b13e507be0f7827e913f11846cd48998b06224e3a1852a830719dc48040fb8ae613b425a86eb1d9e03ec01d818290cf10dc7da48538bfe089a3ebc71907451ae61018205173517863518dce8bb71ae435984fe856b372c15a45cf8b96263a2e0c5e10b9e26342e089908b9f176c2e78a488bc317842e385d313151a862ce85a1195112167c88484814b3e444a9405599da015467d80a519c6414c78b4577893215da052c0a5192a01546688cfa86e317e422e8e22814b02941b8880919fd0dc667a8371174633b4206c5690cee38da1b8c0551f0233ea052c05519f6128c2768441014a050c77340a5814a33fc02a8cfb19da35e42ca807d1e6e464468086051541029602a8cfb19da382420c90691f8a340202ac37119ea029408d8125025e317403e8a0319da0dc467a840d180e3f6c20c80a5024a317404b812f00fa046c02a8c950896018c54380211746006c0728ff112160162052c0a519da015464a837119ea156c22584e50fae317404b850f08fe41bc5d186a1168a338a3ebc40d1dde301a052c40d180e015464a81311dde317202ac40d180e0dc467a8ced0ab6112c2998189029e161c3eb8c5d011204ac361886710a62e8c7d68137020e006c019841900fa0fac44c8055113e0cd405288928faf053c0c4853301f205fc0448866881b1f5c2068ba319da112c1b88cf5221e32548698fad08fe106c671916788863afa887c40d174633b41b88cf5215e43d620c8fda881b10343ebccff06e233d48688cec881b10344048ce2881b33b41b88cf50ab641821b8cced21ea32541b88ba301ca12647c58427235616046f984e086e30dc4603845b0842112c87a8c9508d611b47e285590cbe19dc68084990a4a03a467f8de90bf2136c270840d0cae1f5c48c4371807e43d464a813f00be021c1b850f5a1ea33b23adc2bd174e04e43ad91cea207047477750f59d721064704841b19c543666f484e086e303a429291ab0b0237540e08371060a0e7c1f350d18cee261a85ec4f91d9d42263ab88b6a0ef39b45505053883a3e045d15049892e))) (q (q (ReplayFast.packedGroup 6 0x3fa2497c145016900ae0a4802a904b1a0402a447d801a003c259847d087210423fbc4a51ec51f9e37784d68fc70dc422184068ba302c4621834e8a7314e4517898d0ba229223e4c2e90eda16f210cc26f0431045e49781168eb3199c11c89bc84ef09dc302822b044a0c84125434b8e161b443d5875285931c443ac40d389f2117c57540a386960b243f387e30f921fdc05180d2871f02dc1c787e88fcb20943f28d1281ef03dc31647f588521d023f0c7e10fe929de1cc841694bf1b5453144dd89ba01e23fac2f91a251f863fa87e094bb1bcc0fb82f28caf195c0fb865a92af110c20245158ad614522ecc56d0d0211ba284c3b90525124e37a914281f7401c07d41c983922dda242c2470c6111c63a78470880311fc1fe41c983920b54701812908022dca238c1e514ee1762200c4010e1e2dd2200ca5f14ba38242008d2716f907266868b79025e2dcc2848247023634345bc812f16e614240e4848508e241045ba448588e2297c52e801f090a1ce464c849312ad12162388443003e12742028419090a255e04c8e00890b169c2218a5f14ba32647a184850c6211844ab8327070512162218a5f0b4e29747a186310cbe12147de8b7a88e3297c52e84711df6429c3878b751c463a5c4994b5b82da070a238ca5f14ba1d2c39c874517022d6c2388b71187e26246ee90c288e3159c52f8a5d0d0e261c2388a3316f610645bf893522561afa5adc47f0e8a2e0438e8a5f14ba30fc6cd8b7121862d6c6eec32101b1366e2b386870a1a10ac2374b5ba40e430c00b801106423a3a0e4cd0d16f22d6c2278d9b03923e145c041c99a1a2de40978b7307b6366c5ad850902363f4c6e784190ab2141c0748ee903922dd404383fd0b2a13226cdc5091a1a2de40978b731b361a045c04d9b8e8a1a143358b711b362dfa6e7c44f08dd14265be823f0a1219dc76145099a1a2de40978b730a1208fc3918b810e3a167433b86191bb210b45bf901116e2366e12183db0d1a46e44cf82cb1d6e074410a4d0d9b9e2df46868b710d22366a6e7c445235615dc3a18b7b1702369e34089909a1b46ac6d38b7d0e8634345c04da79cce366e5ba8d759c12349e20c88b09a1b1a1c222857713222dea67fca3f14821e6c50a4a0d8b06283267dc4270b6e1122667c64b0f81332e2258c898ac24042442c47f110900162f68431000a364a62ed01921e6122439d4c4f8bfe313612381e498971bd4379840e9893349c8534bad84622eb2623c68b1fa1311617082dd0309310e8fa80ac921b007c22084a312190dc67c88370988313943918f40987f07441398f3a987b1084797469d8d3a12b2180c38d060130361dd8c07845e0a425fcc4e513952f7611c8d80972b04e427982bd0e0e06125b7c545049a1d7432d4b5784f23fe258ccebb0c612bf66db882895e7089411381d3064e3baa56fcf8119612b6e192822903a6251a53bc43d1ec23c420f9c1f304fd0b5616a8a77046230f256cca9f03010b5616a8c42954700f42dd841285ab0b543878c4085ab29dc61e868505aa3e047608aa3188d0b5653b8c3d16de02344c982d522122f72552c5951e392a8e4c38c44950716546c04a77950629dc5b78c43084e22c46248ee91e2e3102541ca7716de310c20c841b18823b047748f81188a31248688c4694ef310c2108a771892445433b8e33188211b45ee844b1f1e311a53bcc4308422b647e28c4b08b22a9455185f90d1629dc2db8adb1882110c91f82050006008c0ee8bdd0b2a09c444f862b1e323af432d871d188a2a0c2a48a2d188d2b6e34d8c4295b3310c2108ad91f8a312a56ccc430842116456c8c45136a3f6c62691c9188d2b6611f823b189230fc56bc5f90d164352569ce2523fe3a9a541c70f188231146888e031f1e348462349b58ace26d253bcec70cb229dc5ee4a7f88ba1a2472b4a63861e37fa527c4f70a9929361b790969007200c06a4a4b8e2637bc3184a3588423f12519c44d0cde3e12420c3e3108122162ca83fc905b17b422a8430903b20b4160881d165a17b433081fd165920b616086a9110a20b45998b190d220762442c2c101fe2212416c82d05811aa61f286a89463053c42248358b6220d2516c4e50ab61442514c1b314411aa635482c0932b15e45ab46bb823a052442246a9905a207459686a90cee29fc21081fd0bda29ea354c2e505b6085414686bb0d522ccc5368205103a2cb42d4866112db16744c64343868613945924885905a2cca160c2c107ca2b6c56f8e6703b11c6e72e8e9f14510b0635d86a9058216a4305899485830b042ce89948583265417282db041e2214146902513190a36146822d05c60a3411f8b2c851b0a3440e8b2d0e360b0246bc24d04551c6e2f6865f03f90b061468a2d0d761aa459980ff03b2182c38d8a7b01020b0415085a915f91c6e5168b33084229fa160ca2d16660a3407f905714fd0a3614682e505b60842146c2c104060a3215fc2bf058a235a160ca2d05810a36516828d05830b0456f428d945a0a34160c1d90c161a4a146ca2d0d26197c1f6871b05c6014c1268625051a0b0415f896d12d70b0415f833b069a25aa516c65f145a063c6de4a2d8586197c516882d15be2a0c8138a62945b28b4596882d15be399c1f28ada945b182c345899583b22b7a4c8c44b113b1584237434385820b1427184e70686) (ReplayFast.packedGroup 6 0x7640198edd1f02109c67d8e8b097212cc78f926b1a0a319c0288d34a4d72094935526d883620947e9526b9b9e261c2b38d40904b1a144124f1f88b2312c55186890b0a256478f89f49d131a2c122898f1bc638fa159c08107ae1a2c13382450565003e0568e5303f6003a6c1c23b046202f240fc4251b8e207c5518d82879b0074214848b12ad09be13783cd05651fe61068dd71d121fe2706c1271c19246648c926984f220544288ea71c9947d622284f3113d43ae7e7862c9d57159487549198bf2214412391f48cbb11842fc82790cba19643448eab12320eb46f3439b829e0e6a933d1fb1f3f16047cf4885888a18ac4428526a4cb165478d52639ed63192930c4450e9e1224442862aa1b316048d5852501d212643a190d8859b127c16680b0a4bf0584465525d99463dc469649b1825e26c292dc1671a5949661e0856b034129260998a48993711840a3806d1936151256dcc9f18c902ce4fc8adb065213e424f80b2a4af34cc3418dbc9cc704ac1e08e62a4ab3c5c5d9525384623c5c1018d33203a328a353cd7b0bb613fc35385ac81671a9c16784ff012e04dc05952518bb610fa53fc097003114e653f8c168a6f14dc29c524f9a0610fa79bc6831e6d49361018876a27f014c823913f191937ae6bd8deaa49721dc43a85d310f1492610282031731491e12390608e0715fc3815245824a0722919c5fd0949489e8518bb6a43b1a145cd521188823d3a88ac49d01da02d2840c189134e0ee40a3911505151ffe39987fe8913111484043b789120eda907c08d1fed081e10383bf0525482e7758771149d3c6e22286891e35452e273914aa41315ec7fd512b8bfa44aa8fec27914fd47de2ff8920a3eb00548304921848e24828f9cc99080547862218e64922b485c11089149feb05847fa4bdf8182370c5ef503d8afe40f27cfc445093238d42bb48938afe224a381c7470e051da66288b971ed6336a398c08101e63e7a078c7690e6203c24bbc24512ed47762b3867b1b9d443616580b092ef01fc861920704ca0054159807500e20f5c84881611ea10cb6122832d12ed326e3ae8f9c81eb443440a40e181ea038464d41098e5604244e951d98cf648228e8c6871f09473e00a824b20c1473633d85611b9d29fe2fc8a7ea39316246be51c78d0e159c6e751c5849622228e1c24b110546b621e83faa3273bac20151858ac2337287bd0f71855460e3ba865aa2ff41f4602494b9296300a8bdc56100a92c662ff81e5163118ce31786330e8a1a5a8bac319131d45ae2ce8bb8a2d30dc477c51438632214a8a0c67722d544f630f871d23550de62928379235515de2bb912f9a3638548a0512b89ee10fa894c45f244d4456126884c8cab19543df510f89f2472a87bc5411a6d43ce2308e3ca153110485450ed8bfe091c7df4fa19f422ee278dc5f91e3542a62768e3c9f9b18147e65047a08e01541de80bca0931e244604d6d8ada158c6b647498e92412284dc0ed012e04dc23d4e49864a2484114806d1c913e8660c8d1119bd003e0078fa0a12f006c0168097003207442ff82471f7a04dc8494515825a1452849c0db05e603ac8b150478772411a830c2790449415e124862c98171174605505384ae1cb239cc68b0e7141061228a9a8e73092439c8fd0a04b051c8015009864e089a7f6c70d09fd3fa609282d49f7b0c8413a82269f6b19fc2364c2f89f247746174cbf9a1232fa7d9c017012a44a27d4c68d1b5d3e5e3468ae49f233b046454f638b5e138277dcd7b1df51f5e3eb822883e708a41d481f29e4308dc2ce82031e412c662ff8b189e83005c75d4397872e1f3a26ececb09b93cf62768fb287631a241d84f3787760a4a797c12f1d653c8630f81e3069a0a4a78fc7311e3d3c762708e7f09bd3c460fa9206954b021442442f5812e0bd21d5c6550755232e0988db8832b17fc115418d8e8611147f6831f087a2a920c5c18b032a06440c688ca9cff1b7c73f4f038cee11ba773c41b13693b1e66e854118013aae1d390691bc5375e1838f9a993b1eac6eb45c98b9236dc80d48138e2a32743bd438f85fe0e3c40949238842248a751c6d30936254270bce1705a9333e66787c69d3f00cc22c842708213a3e1928133215208aa1b2c22b06ca0892737cf3d04491f9e1ed87c68fcb1bd43f3472f8fca1cba1d0c3a1061e1ec41f442eb85c20baa14ec2a50539397e38586d11e0531862d0859d013d1b963b386e487171504697431d8e0a0e2c19d831c96ff0624630402b823a00aa524c5ff149128363438b7e9083050450645cf8d1a210219fc249067d14f601985ce86a309cc29e415d885205721a2c3510689295e3c98a5699f7116467d4a4d834e293271cc5731c712a8e22c8aa29caf04747cb4e5588b239ba4fad19913e9191e01c86469c7713bc84d4b59886e2d6252bc65f14ad1d4e226921c89d3114427443e7825a43b21cdc15505a90d7e1cd830506be0f9a1b4c6dd0e220da43a9429d853a089271bc13702720fa4508839b21cd38ce3698a629c4319d43408d2e84ff09fc1124e0386f246b2700c3ad1bad37ee03a81ad00f1377636985ac9b371a2c793497992f234ac2b68ca485b3178c16c4d138ad2373a686c65f08d900ae003800300552e06772909296ff19ec3378cfc8c0f10dc3034b7389e61d8a575c13302c2343a524c325048e)) (q (ReplayFast.packedGroup 6 0x34ca3fcc533003608c409590c90abe143c23f916718ca2be472b8203000e3dea372c16703be34447098cd8892f0cb40b381df08c217e447d8d2b0bf2118447d925b0bf2118447d8d1119b2080c118812b203a34cc34486f9160a39e4016855f21a63ee4840847f0e3a014c2138cfb11ea3a2c5518595096612e417986ff07aa406c3df83070dc90cb60b381df005a344424b91f520d21fe41968c8d0462080c00d8d870396006404a90f92231125e0b381df005a125c3fc82311e9232bc1018d87000e072c50882d5204a44623fcc1df02ce3d247098ca2892f34447a48c8c82cf1c3c0b342b3892e17e434486f90afe060468141678566077c0b387f9046200b42138e8b09723e040c4872d0d0a080c126850921463af40608ca103011fe60ef82b31a22398c22585630ff211ba731c4271f023ba466e47f983be059c159802d084e3a2c25c8f81031234442fc865f104a1be43fc4d03805a34444268dc904f63dbc37e84e095b32b6403942b38e1e3e040b381df056600b4688872d049a3bc475e807b084e3a2c55184b903020b7483242b38566077c6888f491f22323a159c16703be0acc6814e17a4263f6a159c5011a221cb41268ef100f6384c1594d038a0234447a3807b05aa0acc70b88df09ce110c7438ebe95bf109c7c58e8b1546084425c82dd0ff3060488c43398ad21a1c731432d9e92077a0b3c70f03be059c19681df005a344423085f911f647d42fc83390d0a080c3968231049a1424851892101810ce666e8cdb0896158c272846f0cbe42d2196c1df23ea11842fc88fb02ce3fd4688870f05673294645826f9a32329a0efc1df20d209bc63381df054f11648208e8883bf2b7c19682b303be307c63891031f0235220efc2b3054e2b7c1968f810b4204ac22c831f08320ff423f833917c6308457c855f00363e2c0038e5703f6077a19ccef318e605240159003003603b47c5808f03f6077c05842b3854e168401983fd08fe03b47c5801b012e284405881fb0396077a153cadf065a3cb41538c131a56116468142a780660a9c90682b2854f110c75f8033084a3a2c137814509860cb40298459084a312c0198e8b088639942d28ebf003a09bc6e38fcb01121fe414f82a707ca311c19c87111cfd23d647a81dc9e5b0cb42fc845911f634ac56f8c131a07340c7c08d2c9a07109c77948fb8066110c90688fb1c452b7e137832d195e2fb468182d5024a3bbc56f4d03865a09bc7098ca30b4200cc50881cb1a0632341188e929a0700cc196826f1c26328c2d08a110396025c00d8c9f00a608ec53fc0ed03c123ee73284251896340a196c70f08b223ec7a98a7f11f6182c0ec826f065a2b5c1598bfb17d6305c604c68521450cb653f88fb16e609bc796832d17c2305c604844b0ac645cc11d846f000e11ac2ea85e303b93cb67608bea94ff1c3c53f4ed38afe27d253fc8fb20d229fa5d5c6851b9d29fe22c88fb175609bc5b9817f065a3b4c20c8c4b154600cc745860b03b22a247c584b90112381453f4ed3889e2dcc30581d913fa413475c8fd30e1215646348cdd0cbe3504213814915361d0c43182a313e90666044819898cf02245444bab91f611647a988fb04de111422c80331756106422485b71d8206647c58089053e311c8458ef8975709bc47d8b7305aa113c4fe8ec1194e322c56b8051192d23ee38788fa951300cc5d548fb9f0223ec30581d908b200cc137832d17d62a2460a8c170ad2112c2378fad0cbe1a1420c8bfb1d162a8c25c8a7e91f71c3c47d4b8188363ae253fc2671d1238fc122876d1701284600d8a7e91f723ec30581d914220acc7c08ed31a6a158c0a7844f00c611bc000868522e6336c64f8c669da7113c22c8569084e3bcc237868519ba244c64f8c689bef3eb420c8ef294233e0447d844f14220cb46828d350476053c2b1846b1b9e018c2ea85e31e590cb601984271d1612e422c8c4b19f6182c0ec826f08863afc7328eeb0dbe130c6e38fcb01120a5c1968ee4942323ec2b4844f08b211bc7d684191de6030411d86850baa178c0ee880903963cfc66e48fb9f0223ea159c26f08b2109c62580331d16110c75f82b3098602246e348fb8e1e09bc47d8809194923ee137844f08b200cc2138e8b09522024653855b09ca261c29f865f0d0a1d7471f8c8a8fb3311450843d3877243ba159c44323c20f3439c8c9883c30ff40f0847f0fb109be01984271d1612e422c8c4b15460acc137909307a523d60e5824711f509be140881d0d160204124826f211d0ace01984271d1612cc25c8aa308b2112467d82b31c2637dc47a80f30b423b4c7c5821107fa0c4c183847f24e3405c937c1b50169424e16d906584223e2a47ac053160a336447a8f1f04063cdc6994df78066109c74584b30972116467d8f810502207478f8e8898bb014c6998cd911ea1a0c1dd8203052509be1378ee48aef106c83242b38566111430581d90aee050422c8581084e33ec6258c5c8aef0acc5b984450aed14e628c8d9c87a73e041e942b38a72182c0ec845900660acc7c084271d162a8c62583d39f1604f40f6821105ba0f4c70a9093097a37da935c98719b9450e12691428a731c3c70981ed24d63054604823b1dba2fec39682030d0a3cdc12689870a723072935c60b03b200cc9358edd084e33ec74584b909663c7c936526b8c16) (q (ReplayFast.packedGroup 6 0x108459f8b4319de08c4342872d12463aa47178e9d0006009401382ff071a07740ed829b0fda165c40d880f0d8a16d42f441e982ce2d5a0adce75040a108422c85f90d1640bc30581d902b607a43728c1483d3108434584590bf200e41388b1d219e3af47ce85491c4632943848d3a82b711642fc868b205e182c0ec8c291a6a00e413887fb163a110c7118ebd1f3a16dc65c84e3028e0eb4409833f16fe07e463d842309f9011e138889f1d7a15247ce400b82ce011c0f4800b010e084c588815a84b720245cb415b88b2182c0ec815b0e1e125c20c8c4b04b6080c34291c7175621dc3448bbd0dca3f7a24bc44f0c1607644fe8a6504b72e743728b96839f03a47f9415b8c16076452d8b690e1e1b945b1400b83d2116430581d902ce17e4140868b205e1ce447d85330ab613946df87bd1fb62b94221800b045a18bc7e8924f0e3a4914516400b889e17e430586371b9e17542f1849703ba05640ad8003001607340e790551396093412d8f9d0fba1f6c3ae88070bee1a7429f4ae588321a2c22c860b03b22e1c1228daf1d123adc2db80150ba63a2a47dc8fb08322b9420c86eb002a3cfa572c70f08b2182c0ec832d176d23ee38784590bf21a2c817860b03b223ec82685670dca1a2c5728bbc91f71c3c22c860b03b217e45db8443209a1f8e3f18fde8e7307a402381670e1e2d8c39c8b690896156c22c860b03b223ec2354b0d87c642e23dec44f1bed07a60238167084208140f48087205a10843de844b1b7e27f44048bfa8f7b08142108167042621c45868f1708461ef2586c205161a1a1449188770ad2159c3448bf6961b182c0ec8c01150a39d43728bfa83d310847ed8205084240b410280471cea07a458687bd08b217e4345902f0c16076491f80210dca159c22c860b03b230d42118e8b082616dc2e94b0d83d208143de844308b217e4345902f040a108430581d9247e11ac001842b161a08b46238ef90e3a493c87286e517c92c3634585f903ba165477c862b04921c748728511025e2f7a3decc17084211642bd84b51ff62f844b481471f5626d460e41e988b217e4345902f0c1607640f485690f7907a622c85f90d1640bc30581d903d21ef65f586e517e107a63458205084217e40958fad0856144491f89b50e3a000c01087bd0886311c315822d03d11ef660b8c1d096a15e43b58dbb206641146ee87bc95bf108c19648b591661e5c45a404782ce011c56f8b0d1623156c2258dbf08d6106468c8ee9172d2c36272855b08962dba56fcd21008d174e25984b91e3d011e0b380470ba6084c56f8569161a09343968b9d229a2e0a586c5d315be3bc475e8ff9011a06940b08b9d1fbe2dec10186850d1204944774adf96ae2e74101872d049a3bc475e808d035e06940b088eb024a2dea2e9ce79007211642fc868b04e22c747ce8ebd028e0eb456f8b8d0ad2174a56fc2711d7a11643458f9d0bf2433c2a4854b1c4635bc20c8f17136a2ef22e9c60b03b22e34095870f03422edc2218e231026138c19f851101821c7419d862b04b2493c5bd404782ce011c2b485670ba6084c13c820508423bc475e8ff9011a051c0b08f1712d231a462b8d03190925a6092871589ce07e22e9c03908b2182c0ec85f90d1609c43fd8b1d1f3a3af42db8e750ba6433c2a48e231959174e73c84590bf2331465384230ece388c6b784fd1bc9011e102842108b2059c02382130ba62b7c491827900723fe47858f2b133623ac0928c568ba709e41028ef11d7a3fe404681af034a058447581250e1e31a2023c205084211642fc868b04e23e7475e83ad008e110c71184e30a921c5419f80c1025e08ec28880450e3a000c0f4862a808f09c475e87fb0b7600e458e8e79028e09c43458205084218dc73a8047219e05d402289b50002400c6374047828e0a04102842100be182c0ec8b11161a329c09580471c3e032406580cd08fe01140d089b50aaa000c01383af1a8226fc2e9842b1f59174e0a3820503f231a425586ff1b0e0abc4b4822d0ba607726c3c3070556481a64dc7e3102513f6221924f09fa464a5b7c0390d1609c455e8c9b1d7925d6211897516de16144124d038d0a108c344897a96df00e422c882912f625d4326899a95bf0234211887092df04f48b147e3867e1f8a47dc419065b0cb43f1c4430bf21a2c8178e3f048a263c793924f1d4d1ce622c85f90d1640bc30581d90dcb1354211800d0fc5125e2278b6f206d122e0938eee865b110c22c85f90d1640bc12487391df232642d285a7091611f44b742b3884227f20efc0231ed9059e19686e511f6077c24b90690ec647d473c8167005a08c41598b2504063c5c80e8d89083235540e58e8b126a40f413c9119207212e47eb42b3865a1b9447d81df092e059c118876309de41a48fa81891cf200b423082031e2e40746c48419000e3a2c551893522e62ab463c8da309720aca372c1df092e34441608e7908c21b9247dc49703be3b0483491f5065a059c6888c651a5a336408e814b0462080c80e8af51a66001c0f48f1a8ff3072c92346e58ec613bc2138cfb1f1603b45518da304220c1c68f85171e89125e19681df092e06240168d110dc9125e24b81df0b4200b450881cb1a2217e47c581fb04f207744908d828dcb3e0456f4497865a1b9424b816703be08c47098d2b0ff2080c696901d23fa) (ReplayFast.packedGroup 6 0x11643fd8271018616ec2db8ebd1f3a051c10c804708e6152c2218d6f1a5610644b44219875a1a2c0b38fcf0c5a311c6be86a30ef6327c8de818105c20852032c00b092e11642fc868b205e0a0440e8167054e01943728205050220743458459182634ac011902d0082106406486eb096a08640098d330536319409284e7065a39ac2bd847f09be144c28786d51bfe0c3c189879d0f4225ca196cd2b194625e4015814907ce43940ee80530e3a165482b429b89f24824651812b0762014c12481371549019624b800b054e019419684190502207414d432d888608143458d9f00061b8c0ee42b9888611642fc902f249e388c31584070806003436d84130b6e42c2032c2050502207422c8c131a5a008c816845324ba019420c824d067e3a22153c4590bf21a2c8178281103a002c01c87fb04e22c742db8ebd1f3a051c1d6875d054e10646b784a90a9603140c082b909fa388a15ccd2b19460cb469642a780160ae4345845904e23e7475e83ad028e1fec2db8039163a2af41028969054e34ac221804685731a2c22c82711f3a3af41d681470ff616dc01c8b1d157a11cc153c2050572367c00181dd0b2a167c2cb82a688e709c475e804702ea110c63242a78d160a9c12490ea854f1d742fc868b205e0a0440e805321d20a9c2218e2310263be4315873d053e1eac858814511e10a9e6958b07194634b42af90d3054e13942398542895b00e458e449782ce39d40058497095a2e6411892490b422dcc5bb8a7114da11141fb84590bf249540ee84190006072c8348bc11daa2d9401c893520c23bf42f144ad96e62ddc5368ad7004a014c5b2812320d23bbc5e044978016059c73a8bbf092e49241098b99046216840ee8f1707fa001c0f184ad010e21b443a82470c4618a4029887710f63cdc2ef8505069a2f1c43c88730f7621ba256c03904f221446bb808d028e05848018b76892f059c0058e75177e059c00585a1092e0c7c20c84ad0dd6005483a8a6d0b420c7c20c8219178e1bac00a83fd08fe2b445c491b70e4e04bc2b583bd07ce43941ac814723d62dda256c1670016168418f84191546125c5b2868b14da11645e084ad045a099c7449095067e0212256c31f083211641fe847f1de62e2407484ad07ae04f472981fb237112b6074805323d2122c5e38b770b0a04c48da44978d16116401c8271163a3af47ce8b89028e1d7418f84191ade401c254832d178111ae2af908087631c9c1f383bd028e487c1ac42198dd600ec1c885b7096a17e42bc8dbb0432443c7d584f51e3e05f219fc5f90d16116432c85b71f3a2a8c81785850eda0f8c2e980d913ea1eac26f432d89ca157c2a142a789ca157c7dc8543033e1c7405d84ad0c5a201412488110e42014a0f3c14f02523aaa005c00b054e059c196846b04260ec424b808708360cfc0f38b970462080c250c24710d90cfe22c841918962dcc30581d91b3a0cfc27884ef1ee5125e22c832d0832312c005860b03b211142fc89351dfa227c27888290762112c299846b16e6059c25085b5092e18aa2dac4191ade00e4625860b03b239fc8cf84b9011a2b62250c459065a1064625800b0c16076422285f9126a3bf401c846b02ce16d21d8c16708d6084c196841900160a9c30581d908360ec40439069176e2e741188685040621b443b86231af10ec622c8c4b088a227c49a906909e213bc7568bb719321284201432d80160a9c0b3832d08d63c5c1d890690bd10ec622583b11a1a17e462643b188962dcc22c860b03b217e4236865f067e40bc1d888248bd32e747f28b6888d7056c005433f96c62dd40288ba4865b002c15384450c1607640b38e79113e009483484f109de0cb478b844b0c1607644fe8f73172d0cb673c860b03b23c5c7b98bb6854f002c0ad82a7065a10842258459088a182c0ec85f91cea0cfc159822d1b0610fc54d874f104a409c5fd8a8518910cb6210800b02b60a9c22c84450c1607642fc8f17087e41a427884ef08d608c4574832c88d7081419f8fc7089e16546bc8c16854f002c0ad82a7084211aa2f1c2470b69125e73c865f0c9a11bc7788ebd0ab2125c04645b59fee3a5404681af092f069480c446b88960cfc1168a9b104a277219fc20508da3f1c9328824822739e422c85f902263c62153c00b088a227c27784f120d2182c0ec8e7902b617e473a832d08420a9a196c22d0462360c66e8c991f7d0a9e005815b040a3f1c02285950006076c61e80c921da0b1c0058f1b104a059c30581d9042639e401c84450cba3fdc74a85b10b7602340d68e1d18be17a20add069054d009622c85f90d1640bc22280390ff609c444f8abd0b6e3af42778da31dfa3c6472a86d30c620a8c2bf8cce8017059c005802502b6106c4048bb485371164196415b82ce002c012815b1792112c3878bb5053627f45cd429b9792110c22584590c1607642fc87e308d5056e3878bb502b62e6c90e872d1fa609347fc8b6682b7110c0238b67089e2b9c5e7868108d9011e3458459008d00962108205205a009473a844b05660814210800b02ce056c5ff821319b6182c0ec8423126a35bc43884b90966023478f917b12e9056e0128e750842002c0ad8c1508b2182c0ec8ade82b700e458e88090896171c235402590fe002c0b3863702b610841028213004a07a40438f1710e2108c60a4025840a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3619f8a4714461e3450f478f940e28dc3c78a3a866f0cdc3d1879112911e5e1578fe30b7d1e4e6a6855d1aa51e2e3348d308f07159c2b08d348ef722fc46087830f0e22f426688b28ec747a46a945c9852e17222e5c5cb12811d26334868319d5152e3be877705ba1a8c6ff44c7898e134c20841b7836606dc2a5427d88c209f48c146459cf219120c8c50103211af611a89b081e31a3c07846ab888a2c62238c1311c6d065e35e86aa8147065c0514385870a11c21a4c6b5069117a63c085e8868b1bc41a2473d88ae265239cc4f10ffd1c8637a8e7e8e3710f43eb416788b6059a37bc4450e911b962148ea28dc7126482746cfa13e2bca357c6e50d9d191e2bd86468d571abc3fb40a385f2028a238c14308e1142611a850886931aac1a446d586821f822e5c6f70b951b162128b588d630aac05a8a1102891a960978510894b160407984a509c11a7635286b30ea913f61dd84fc8d17109c76945f78066109c3ea41e983d217a42fb920119611a261cd91e717d9197632e8c17194e0524634465d87362fac0a58be08cb31164019846b084e2a8c580451b947e146c52045178a2e19643cf87a511851966451879711490a263ce82888c47116455185f998960e620f4c1e9245e32da2fbc5650aba32ba2f4c56d1a12158465c45e39a56157469645df899610422e9c5d30aba159c67345d590b2215c3cb88548ba733bc2b08ce48b2f237c2b1911e8a97165c2a545b5917a23043c188be8b3f290c52087891429165e2cb88c10f0e22fa2cbc7a30f2223121ccc3991bea0bca2a5c8b5116d14e64509049117d146e3c18a4287b30f6428d87a50f26231228dc8bd0f1e230228bc8bf117a1e6c45044fd93ee277c1a08a20854f2a8c15344f5825e336a1b8c925122e0cd448842898f461ea4512428588b20dc48884283850a2494477828312110a161448287050a23a2144c8e50512241226fccff09be29143d28a1889bf1e7c3ce8797142d0cb619691bb1a6512ae43d887d10f1128620b84c50825125e24f80b488e705cc6e4446b8dea435a201d18500a90f6645088a30f16229a1a6c3d9112a0cec1a6888e871f3eec0294371875a0ea432d43458db6377a19fca471b9a28fc3c78a14866f24e43c5893a85830b044d1834513c60cf44fd432d8842106c5de42c39cba1c6c52a8a570f2e289a160c3af066e268a15cc56317150a9e84c83991d1507a66b08cbe832315a486d4167807220a4262841682b705bc3ba8550822715a4893404783220e3a015c5130a1e1e843ce8a04804b0cd4766400b808e002c0b3802515ae1d3c92482130056044c0438763094208c4571822d0c2a3122089c04700560b0c222889f09de13c473c8f728057059c023802515ae084c0059249092e336411882a7092e002c0238b7318ca00943a7802b023a46ac651402b892e002c023802515ae33641188167042649242fc802b0b2a1fe40ee402b8072002c56b8cd9160a1d3c22c8f1b022634cc32f901d051e0a4c651824d0282266c47987a111d500960238b73092e1164005816700a608ec012815b2492084c04390690ec613c427781e90572048c423851b0a2e0b0479b832d0d123c6c2e685390b2a32640ee8a8d00562b02196cc271dde3552160cae305810ae65b98aad15623dca0f4cc6518260144696415b82b6011a012c047057211147fb8167004a111444f84ef09e239e404681e9051a3dca0f4c4590a7241a4222827903d10b061608f72804b0a0440e80248573002c029823b008e111424b845902ce2ecc5828205004a336479b8d330a72483a153c0870941011e404804683d3116475e8f9d02d6204a07ac279018700e47788f2b0119019632f8dbc808f059c02382130016492424b8cd91a562ecc118806503d2021c609886d205a106425a80c318ca04944238247072216dc375803b00162c1462e8145226a3c7a061cf5f221e189c699868310ed019624b800b02ce2ecc66c8231160a2c2492485f91a5a01940438c13004640b44dd845324ba2a1c020841918ca39c40a380c91546093449080531e6e34cc728803b01363a0a032c4970016059c5d98cd90462084c9248459007201946328125018603d432f86891d3a36b469983c1049a15746518f0b133623aa07acc65024a00e466c823108b203d413c82471e16238a14dcdad11de08661268f0a81eb023448c40c3801633640298f3708d634cc651868924d209e407a8f0b035a23bc472828711d1019601c84970016059c5d98cd90462084c924845900ca0864061865f0d123a746d68d33078209347958ca2818717e4005849702ce492466c823111ea165401c8b051612084c22c80c30c563cac3a2824d24ad086666c823100a611ac5898ca280cb33641188b05161217e421a806500a623d4524808d0186189c43640c38b2a023406185d510ed030e04692530d6236cc92586ff0955019666c823108d6390c6514047892e002c0b380651766011c5b2844308b217e4345902f050220740618bc106e2366a061cbbf018647bc5bb40c38d160a0440e84230571011e2218281103a1a2c22c85f9007209c40238d771f3a0eb464d40658016125c10284590bf21a2c8178281103a0194116823b00a6030c10c829b088645a214dcc131d6e0054852902c843308642218acd1d1108666098d2d00463b5456d40c38d16) (ReplayFast.packedGroup 6 0x1ec44441bb8f02002c6af8c830ace139c092803908b617fc1238fbd0a221df438e813d0b96131c49b41b99dce357a0d9cd3f146634d20a9c02902a606cc22689770ba611ba0d9c02b0052069e00580ce82a700ac014800b0cde033e4bb8cf88057069c01581530ce2033c3c0800b0366014c0dc8053077619c43af8a23118206b468d41b59bde0b7471484fc8367313c0d3c02b02a619c4067875f0052002c0da8053077606cc0d38f0924bd069e0298235139e05840d38ebd0236086c6dc41b3836a014c1dd86710ebe1e0400581b303731df478491370eee37bc16e86a305a213f20d9c38f128a288c0d988c080fb01f40d3c9451446069c0d98db2836b19c43af8781001617fc1238fbd0efa08c44e741538122033c014802b036a054c3af87810016116c62780531b3a13c4279877718a6048c09f894482a7033c0488ce50376033c0488ce5036a00ac3af80290f02002c2ff8247056e3ef4629877d02a506d60148781001625dc2554153824a04f44a24117824a314485784cb20dd033e1c3802a80fb1df450e816b1d79011652589ce805700a4005807d019e34c401580530776002c1408781008a2f142558a048057033c0058c4f0f26033c005802900fa34c46a684e500562f14022cf5b215d00ae1188201027a03a4015847f1ca602d402282c71d0100ae005845b007200ac1fe850d024a165438e8c770c5a497c10d8f2a819f01f42b0844b062901f6014800b00fa25dc675407d8052002c03e409192ee00a203ec57712ee3382014c00b036a01f40488d531842339c12b8671005230340604029866601f404887810016354c0da8ce70ce2308412b8b23164e08c45d881ff189e0adc1238d4918e626641488d932192049450e83b5000200a44e781030fe20e52048c07d0f0206e43af84910ce2145c29b8c4f00a60eec2c6824d04aa094462780530bfe08c40058a05052607fc0488be3026a13cc15e8117074e23040d68a228123048c067815301222bd2067cb6515162a3c0c487e90f9e033c09f80e5119916363388c4f181a014a28bc491037201f42c680530a2e47a460f458d83721244338875f0f02002c1188247139e14e63be8a1d194114de24881b90a2f095c3388dbc892306e403e81b50a2e313c05e8ae317fa207422885ff00a2314c09a84f30a6e00cc15e814700ce093408b832f20de3d842488d99142114de5fe805118a62e6489d8a868a2f06d403e8bfd19ca47a402982b723de314a0dcc07d036a002c6988ceb184a114c11881b9189e014c0288c77099b0af40a3833f9ae6018a0dcc00b1a9a06e402982b703df47bc63b407d836a07bc19f800b099a145c03e907d182d01f6226866f0f02095c2378c0d189e01f228bd07d19b9134e3ca878706b9133669f8cf9098b423461943d9948644dc50a433f801606d419f83878cde264219fc44b0ac20cfc2b083870d0e373a1c3c57719c107be0da800b03de0e1c83e8cf91abe471c61943878aee07ba19fcc05062b1a1c23742c399e607b48f78c5a83df06d4005878312aa486c0f742b7848e17fc7f541ef99c2306c8e38d38836b06d40f78f9e84ff1c4c3bb8def163507be222874f02820924871883a83af2eec8138c1a83ab15740dec7270d4906ee8f48052836b3b740da41b98ec635320dbc4310c7639c20dac7810502207400581b7036a06e402981d5037608ec12288891cea06f45df8bc10aba27020dcc00b0d021c3c0dc41b5850220743c081b7001606d402981bb03aa1684122823b1392075c6bd877683af1e044d98deb1391075669585e31a5a1c9c27286a483771e2c3348e75178906d63c0800b036a06ec3c68516837706d43c0800b03761df43bb82e91b961acc6bd85bd0b7d06ee0da8781050220740058681036e0b0c19f81b908361e3c262869d1bd617fc1228f010f2e35c414b8f93082d06e63c081ef037506d600586810f02152c0da85391be6478a0dac00b0f02152c140881d036e0d3c37781ef0d0209fc0dc8df10da237846f98f430eaa0b7c18a86b30e2216f40eb8229002e004405581b503a9075e3c08df3069e18a40eb84d30a6d075e4f3897103ae28f20dcc59f09a6106c0dc427f80161e040f786810377255423741b7801606dc6f783d704fe0cfc1ec81b5035e06ec124874b001617fc6878989099617248ff8e6f03ea170a13fc3d7049206dc6f48de11be60c5415b827f036e09241eb8de1062a37a409e837d03860c9470a427f899a49ba0f7cfdf1cea1e0a0eac9c113ce07544b841b7801609fc89b81b703de12ac1c384850a1616d40de815c8a171b945314485810e0f26109924910ed0e1e005913709560e1c2da81bd0a36174c2b085671abe414c61443878886298c52f85a70c2109fe00581b703de12ac13f854b0a72021c3778443079a1b947a1848484ff002c28b82c3010e1df400e82e905ba08442fb41ef8886092483f41b99472281c3c48a3a836f0e1c00581b704fe145c89b84ab0b6906de0db8387001609fc123862d1af61ddc16181b907923f5479d81ef1f1512ae412874884ff0e1c13f41b7870e002c043821304fe145c89b81b70956175492486b9104a22fc3bd850b115909fe123800b0c5a1b4c2d68dff0b1a162c16f82dd04fd0e1e005824907ae18b46bd8777058637a41c3478d9bde0f6219fca47067e1e343d3879514a5)) (q (ReplayFast.packedGroup 6 0x6e612589c8834f354c6a48ce71aa219e40d380c10e5608dc12589cc836b10944fa41a79aa235240b3cce70b3a080c33c823303ba36f400381cb049a389418c83250b2631ca07bc4431c8d033e1e68aa881231e0406780910eba142c28d40cf8f02033a048c7810122167a03ec809008b01f40228029001603dc6a98cb119ce19c40b38c4f0182062e101850882cf011407b8029196201f467383c10016354c338878103d2161c6a481a707b228540958761126e0dd41b783631482279c4ff86d5034503de022807d01ee002c3a9856d1a7e33e43438cc88223113485d407d80fa1114022802902ce32c408880c1077a062c13f8559093238d20c5c04502ce34b40148cb10222030409483bd00fa31cc0c5819d019209147c186ab0b2a005c0e58011047607820c5ccb1028e05248df8c2082cf011407b807d02ce062c060856d077a09fc060418b850220743a7824921aa4374244818b212217f42fd87210de614b420740f7808a00a400580f683170a0440e82490369059e0228029001603dc2b6811101820ef43a98c8321de051c0a491bf18650446627807c81ef330c83e8ca680fb00a43c0858703d2011407b807d02223524095816701821c9c28884e3012e08ec1d841678256002c6a981370cd224da088c04500fa002c0b3407d80520114005807c81ef00a43c0858703d20114005807d01ee030440c8145077a24dc48f9137066e24ec18783e9073a241c31e81111aa503de0058029008a01f43c0858703d2059c6a98d49219204ac07b86690f02002c89b8249126e0dd43168e330a3503de095800b04921e040c580f704aa1e7c288418b8256062c50a87890a21062e3c2851082cf1d4c088c1b91a7d01f63c081e9198632c43378ab2808b062c088807d008a15946d3802903ca1d7c0ff8c4f00a604a43c0904707d613cc005829102ce1e041f5813912510a46005829083ff369c014804500fa04440c581e5189e1e0482383eb08a21d7c2228565001644c4629867103fd0a4650d87131bde22120f2c00b19d6441c63b83c1166a2ccc2b281e500a609fe89d90ee83cb12247d89260836b11143a78489027607943168e3b0dbe3d0a0c5c11100fa01146d38029001633641e08d310ce21e043af9139011a441c93141679e121c4c50e88f920190446122807d0052369c022818b0222002c627805302ce11143c0800b14961d7c6278053077a1594094913b036a09fc0b991f1136e240c7ec851f020e26944e88341135d09fe8f8894e836b292c15b8a1b127625740838a4d14020cf44f54111848a04420d9c2951b650446627800b00a6059c3af83bd088a15943c081b3001604420d9c00b1496286c83191be8317002c6d3804500fa00a4627805302ce1d7c1de85650f0219a41ec818b048a11140058a4b227606ca0c5c00b189e014c0b3875f0f02175c344817f048a111452588e10a3e41fa0b3c3bd0aca43bc0a3814b057a31da088cf1102cd01f60228da70222014c1de80290f02161c2b2800b00fa1d7c33483d880fb15940058d4d09ca04b403e41119b4e011401487810b0e06d400581110ebe15940c585391485062e3c08587022211443af85650ce2339412384e50256002c29f85450952051c0a58c53026e23dc29a41118aca002c6a68ceb09ca04ac373871d220e49645498c77028e032409b80971b82062c088836121c506d601487810b0e01142b28da7001609240da80f70ebe3534272875f0aca04ac49b85110f1204dc0d0814b18ed03de3c083d914860ebc6f78a1d09be03dc15741b5808a369c334800b049215946a684e50256144438e879f21c606840a3814b1b8231da022cda700521e040058cb50ebe0a442228045191a19c4627805307d644fc511877d1e121c4c0da40458052369c3c0800b196a1d7c148827f189e09140298445001608ec02242b79496271a148c7810b0e07a40058cb50ebe09fc1ec8a430efa3c246f78a1d13fe290419d8ca100a509fe0058669196909560058539143507fe13f8a228377230450e888c8367257c3ec8a22834f0fac8238a1482a7463400b8348824f09241c240cf948644dc6f780918a96137a03ec7270a2100ae0958a2d0f7a1c748484029805200ac067807d0122002c6a98ce70ce2313c06083bb046a28145e0807b03fe3bc203ec0cf0052205c01580290016049c06081530d0e0eec11a807d0522093483e8c83024600e422d8dfb1e16249203ec0c1046a0eec343878112aa31a4091803908b601f42378c0d0f0e134c1268359058e37ec785831906e1054e38781ba824f313c067c02b0052033c0938d4915d603044bb8ce70d7a0c6492f4127801600a401580cf024e05840a980c1034e437c6af866f1a5238c45e441a78ace1c9c09781a70d0e42847c241a79466069a0a9c02915d6033a093c2fd03663372067c02b0052033c6a48c73219235240a980c1024e1c9c0058d5312ee17fc67383bb046a19c435e835d0a260c64163847f01d20aac502822b178207fe1268e7d19a5054e6a4800b1aa625dc6738671048e04944bb8ce7046204f447f40cf805600a40058153019d06ee4bb8cdc819f03043c080cf0d0e0eec11a8291049a06cc0dc906b156a10747ef807b1de106ce4aa91d11a69033e0678a3312ee33ba0a9c02900561e0400581530d0e06cc0dd844d08de08c46948fdf048e) (ReplayFast.packedGroup 6 0x1cb42ce917686030c042f343d98cfe261a1e2c4c3078a39921e6c3b307390f162198410868318141a043b3893a0eca1cec167036a0e7404683c50cfe112c21188ab08422e4c1e4c56320210f1633f8239111203fc211824b078a0f246bc857f0e061d1c2ca88b306e627d42b1919117210f2622582b908dd0f1633f82b68573156c15c439d873a06d433f816708960f142378ed11fbd0f1622584211f690ed66b7907b1d790eae09e8b44873b06d433f8585084608e400f80e9015e1274270843308123b144148413010e004c2e8888886df46641b7439988422d9a17dc7c707561f1210fc03308f211d429e8018836b059c10f81b507323b045e18201011a32cc10983c90cda355c302845905f63f7461184f3029e05fc42d43999966352c869847f07320074019842512a21654118820303ba001c0e591730032025c63a4399996608c4869847f0abe04ac5968bc3011a08047e18c2308b600e46d98ef1153e051c4d3819f1202032400f912d084602c46218d6f05961ebc436429b8b0605041ed83cb09a241420dac21f02ce35640da8ed11a9506d614d84250c0e00cc00e8b2d166203cc2fb8585073219b46ab8cfb1d162a8c25984b90422256437f81b509c20d161a287c48733161407982030eca308c212803304622cb41478293176209341d78d57069206d422c8cfb1d161bfc32d84b3068a138214dc2311786080414d8c23010e114c0118ed5150e39c477a8c75028e09346ab86051d1e092c77f429b84622f0c1008b2d1662084c14d866d071a355a14dc03908b62f0c6d6829b049a04940618c74871b11642118585015e12740748aa3086e138437c86ff07310dee39a89f486df0c2c4fa421f8cf2087a185cd6f126a12cc39a421f9da20c2c1da821f090a48d413f81cb06dd087e9248213084608cc4b2824b066606242c283db073a25cc1c6837b1302121422d8039105214c410f901a871b08cc5df85711b5a1674406838d175a1f2c17f83c486f7141c28288ef06f6265a1e5c5830e8e1f9a1dac49d06160ece70c8429003a10142198e270b122b540798fe104be1b84937815c873b084c9248984872b1674825430b861619e404683c886173b0424e830b070f3afc219801d084a102440f8b0e861710940198ebf0866104425c801d0812389c2c48c4b086e02247c580ed202a07c414282111e52193c7aa830b02ba02c42c3912d0f7e1dfc75e43858412084c43b4375839609fa1b8d2351a990dbe6ad827913aa20521b1c1e911650bee17d8851102a09e44ed42fb8c0a0bec8e7885085f7181442882790df2005401a884d21f63892148c00703b9097e00e8ebf081210cc7628e26833330942288ab682cf059c0cc8cf704be399c66e425f82ce066467b805504be42745ce425f99ee207412f87651802007433b823f0b3a48d46e78cf90ab211642fb861f0692389c189871d07c2333a12fcc910cee07f421689f31d8233ba0ccc16704be06641488d3d05f62f42148c19904be059c33f82030521066612f816703322f4421082090d0a084c211897a8333059c33f825f0332084c17e8203010e108c01c845b12f620a42108bd514ea16142ce8dbd246a26341268bd30b1237ec7aa89f4866f0fbc866425f866e059c12f8167066e19fc0cc83ef01e6109c2ce88bb145e01ec20d8c1706c307f42f58340866f059c0cc83371ad62cb43b28c310d0a10940198b550c0e080c6e78dbd176215641268d6908b23a2c67d834901e6389c32d86ff0ece3bac80b4349885211643028cfb0c46389c3e487b4866f1d9407984290c0e19fc19b8341889e19fc6e78dbd04fe1564126800303960894115806304960dac0a3836103850cde2148607186a2a6454b8585006636f413f9235049a072c61982251d1633ec12584b307b61cd40da42fb8a82264c618429187de084c4b6421f8b12183210dc21f0436490421f419982ce0a440cc825f8e1e34f20ccc16705221a140cc808d056e2f420ccc167052200cc21281990462109441485b100be33047608d5d0d0a27cc226849d1c3216546de820303c60a4c0ee85e705f60ecc0e6825e8523059c1488337011a19fc11c8e67176e264c6d69109182d0cde0b3829118ce399c19b92351a7d0cde2138d6f09720cda19ec4270e8e1a2c1ea83cb0c450cde7338ca70cfe36f40fe827f040609342f581cb0a123af4115828521f6030218acafd1af10a460b3867f05220c3e04682fd8426493215bc4231f6d0a460b38ec105220abc91a8cc30ad2357a157c67f05ae11ba148c291052b022440f429182ce10a400e8ec108b211240198e8b0966312c67d8aa301fe181c14286590c463dbc189830b052219fc07f8dbd08de09342ac81e90cb6405c1a28cce852319fc16b427f8472080c7e042558afe3e1a0f2c6670bda095c22a8bdd0eb2171432141679aaa059c0f28d2d1aa2166c673867916522c9411c831f17ba069c20c841f1aa61c745e0857f08b200cc3458aa31d1636ac1d784b90bd60a4c4ac8e4f0bca490c3d888bc83cb35440f292351aa508de22c85191c7907966a88ce702ce110433c8d55040616740f28ec109090796673823908c209e471e84e30a3213cc658884d18e6051c08e916503b9059e0f2816683ff108c6b741e5a46a35420d3c2390c3d059e0d38d531a92339c6a8867902ce030411b8dd10b3a))) (q (q (ReplayFast.packedGroup 6 0xa4454442fb8abe04ac272854117fa1444881883f18a6183c09b88548523490c66c8ec124863364044802d08523394646849d2136376c70c8c5303f616540a580a3847e0a44801409b8096013402a81670146026a0e7c0e92335026e17d8b99061e073c04d8bfc861f021c04dc58507b62074211836f01350bee5cc8cd90a8230445fe81cf80463b546298133039d028e025804d0146015211ed051079600cc10ec531033710cc21c884081470f6c571881d0b0a109c1bd809ba46a33aa026c04b00aa059c026809b0146066c11e808d043a08fc16bc57f0846470a11ecec10332322a0cdc19b0136028c10e881d047e06c62208583092a108c6bc87e50e72092c44180871052162476290f103623c7210ec44b05ce2e5a0cdc09b1d82066a0dcc6f30829066e051809b0b0608fc0cd807b0496109c441419b813602f45fd8051007e14043b440a381363b4466c409b8146026c05e8057191e066633b90a28147028c22580bd00ae336c33b89dd17361d945ff80bd00ae01440f68c548147336405e8ce515c62074051813b071a33aa0c2c27b0dfe0bea09dc661127d028e05e8ce5025e1cac11f8f6508fe1394797855901462e64043824b040a3bfa051c81d085203cc70c84e10b2a1bfc8d4834919d501360258167009a399c2a0924317fa32340a78a8715122e62026c04b009a02f411e83f70cee166c0dc4031883a00c2026c1670096015402680a31d622e62051c0bd0a822ff40288c53026a08fc2c1803315c620742cd8da91a460ff420c8ceb08fe3a2c29584b319f627a2026c04b02ce0134733809b817a33944878c8c809b012c0b38e670099015e272855b1e5d01362a083f1017a33945fe84e50e5604bc229882d1e5e144c675855908fe01346298e0d02aa0404000831911fa01a2026c0e915ba2b840c4813120de0d4c5cc84e1083212ea025c16700ae012c0cc804d1a8a34bc225809b070e32a204dc3d91a5e026c6048ca88137240469780a318d6048c7778c190276026c6a1413b9202048c7778c190ce604ec51a8bb8827701ec23c40a39a5e112c7b586851a5e27745dc409d9086404a026c04d061d026e13c91471029013604d804d0332012c02b81670896027405183c90cfe112c656846f0e8e156437140a3846619fc1f5409d8cfe01ec23a88331e9245442448c6f1a8e13ac809409b809a19fc0cc804b0a02015c0b38233014603fc044847511120ccc0cd80f909e604ec10e8a09064a18d442a889b013a026c0c282ed07120ea418d8e5b1d1a1fcc39d86c1104e0d1c45f419b82fe197443540a388960f44051819b07b231bc60e8d4709d60012051c3d107b2028a0cdd0b307a1028e60e80f30681013602b819902ce012c69980a318261214651804d0cf20b5a026c233005a0fbc33c859d04060e5491a81fd11760a4c0268d31085e236c0cd90b4890b01ec24244898b060f6c6e9448584720a6c33c83eb8b3a06e2051c0570332028c1f5925c8147015c025823907de19e42ce8203072a0a4c0dc88bb0c3e078c02681410d96236c051893c88f340fc8e241ef8ac62ad20ccc19903dd0f467b5912e830f160c09f91ab093203a46ea87b709b607041e8818688eb092c119888887b3126482841ef82ce07bc025854118460f6463a833f82aa114c118833e87b315046118453046213320f7c05707b207ba1f5c00304fd0fa633c8f2087c319e442a43d9809608e433c859b227906e61f781b88097015c0b3804b07b234bc68c8d3687b3012c02b83d921ee42346a543d982ce36fc0b3804b07b232cc2a08c2308a6490c0ef8a8917850f660258e751786012c0b38541184647bc63a83d906e246021ecc541184647bc63a83712046355a1b8c0331e2e106455190728333088c0b3404b86e206640258057084e19fc1f7902086e30664025867f02ce112c02b83d908de11b42e3841901e642bc60a81e5068234e20ccc04b0cfe015c0cc8c1122b106660b380570096112c808855b05662ed2025c16700ae0c3c0258541033207be921867922b10666119859b063e10640cc8d4f16422c7c1b8867904063c841498053075e16141bd41998b3608cc6c083fd08fe0c7c20c83f10066139400d80e51e4641bc02c82fd03de066217ec45915463a2c2098211060e0c4c938404b888e34ac272804b1826114c00291ef1a6231943028ed70cf209fc6de8f210006072c126805324ba3ff4747404b87de0bf433c827f246a07f42ce8dbd039634c42f588bb049a446413b8ed700f6012c7fe8d7f03010c3e02b830e836b16140da430f84260fbc17ec679072906d609881c080af015c76082fd036a1a1418742fd836a1a1402b84951af2108c2c082fd010e20a42c48ec51eaa13840d8852a878b156c2b18cba868b3e2c80a8e2680af0d140da805702ce112c1e28cbb070f1a141c343c5836a34640b34345878a06d402b8b2d02ce34646b283450d0a1d946e78c2a868b1a143b28c2b003a17dc0fd83e901e61564212803308b23a2c67d83491c4e12cc1f086ff202e0d144fa43e99762358a1bdc0331d1633ec259837a879b1084211858514550f161e28167036a1a144b043c5836a015c0b3844b0ab60acc5e5439d8d961cba1c3c56308dd015e1e6839d006610941f480891b8e207c1c3805707890fa61ce8425105216c40b381b50cfe428c11c867f0406) (ReplayFast.packedGroup 6 0x149400b8e0281cb009402cc00b0496181400d8f6b229e3d048d54025a2f200a4148802500b2305469c865f20450166014800b088e01ec22c8e3d151207b408840258522016401280290cbe0afa02cc29b05220094014865f01ca006c7c080591a3234fa14dc025052200a432f829b057f3e044c38c16853700a401282910016197c04f80e506c1045e146811685231c3c012411188b200cc072801b0b0a17dc2138f811d3e0bf423b8aa30892130427f869f0e1a333a03dc69900161a5a012c07b004a45e40058d310052197c8118c12804b01ec7c08025009b002c0148697048e1d147c08f8b133e0c1c026407b80521a4c7a48f8100521a6414681170052197c029807b0221045e01984271d161bd425c8aa312b216142598459082633ec39a8ccf0dfe419203dc05300f645546118d5109160dc463a41119a5e34ac2ce915280f70fa46a540298052384c03d402980f604447c0802880b33f4c20c805880f70ecc03d409b9b9e2ffc4c38c0080f7026c03d811719be04447c0857719ed045e03d82910136044433d878105362fec7a68ec708060fbc2ce8a3d0b02336c08b8d008537373c7c0840280f701ec04d81110d0e0a6c7c089911a790a6e387809a80f7026c148811105361a1c7c082bf00f60cda15fcccb182d0a6e04d811101e61a1c1b042919cce026e04d829b19b233a411f813d01ca0a4214dc09b022233a433a8111013633a40298725047e447466c4291803636a47c68419001f11fc007409b81360a441c58c22852304443c0829105ae026c1488239022219f40798447003604f40d8829b15aa01ec3c08c1f17c61c8c09290e50c36250c2ae85ed0ea230846058c24853742dc609829b183d026e04d8d2f1f0207b4161409b822219f4079878103da3e2c148813d03620afc16b81fb00be08e43ac809a85af04f407981b10036160424c8700813707ec2138f810066026c149828f08b23a2c67d8aa3075e093423584b309721afc736865b1bc61dcc385864f07010a460f681110cfa109c3c080530e4a0a442c085251bd245c2148c11100a60eec3c08757071e0a4442a88bf027a1d5a161cc75067e354214dc5a310710a46514894280b3095c3398db503f6016410ec0211b2507e633b893e83e33bb480141df83ea00620e7c66d180d04467c0811083630b3c24b41858e86420a0b3c44f23bd04460188e130222109c86c80308223059c02a84270062002c8578185022234ec68c8d40822304448468c3a830b3e2c0fd8427215e059c02a80310016356c613866d1761059e0188427036243642c2800b02ce06142c2800b017a073c27a8cdd19c2336c335855b126e109c54490af03da0694752895a839f06140058427215e41f460282c319f106c601885850016059c018842721b200c40c28427215e00c400581b11f1607ec0e7867303e2305c0ef80c083e319cc4c38d05182a077e11a89bc839f34fc68c8d388363002c0888223098906162c2800b030a059c673842721b2014c2138ce5025e42bc5fe818783da3bbc62941858b0a002c0c2816700a608d4698866d084e3e2c85781fb137a304a0c2c42721b21614005802502cf0f6c3a287c70f861bec78482471a4a18b204dcc2518ee35348f78d52809b0f6c2c2842701e63e2c09e90af03da084470881c2804b014c11a842700163e2c85781ed03f60e3c026866d137a0a4c60f8be30b423df40f18007004901366128c771a9a122c6a9403182ce012c0268ce900aa00c4649809b030a2e7c046863918b2061c2bf849521fa40fc16b418799d2158c4a58aff19bd06166748c930ac63b0466f92430afe109c20d88a88137012c0268ce90062324c0b38563089633c4272809b173e02347d681df08322764601409b809601340188033103a015404d8cdf093a2a247c580ed1c3202240f88dd70d6100c6026804b00aa059c0c28ce9103a00c47608291207e06c2018cce90b06112c4a58cdf00be073c5cf8c11030e04d401841cf806607e405e81ed00a231620c2c1670096015402681cf19d233c42ad844b103a108c1d98b9f043a0ed42118d6f097220a42c28aed03ee25640c29141079908765cf8ce90846161404384211151073e6748cf11b7e337a04ec5ef0c39026e9218a88809b02740b3809b009a012c02a81cf011a095410e842321a22e6c33b8fb6843b434410e41cf813a026c0b3804d0096015440e8c67039e07c62138d6f097220a473c8df9093a426c7c584371c3207c412f901506161be4108818107aa195475e41cf8a8219dc4c3825519b5027604e804d009601540e78291a0a20f2c0cd8531053600e404341cf809601542c2804d039e08f6211813d015e007c074849d168a10cc20484e100263b1420941cf809601542c2809d009a0f6c0b381cf013508767338cda839f112c09e80e9039e070c608808702c2336c62884e50ab60494516883708dd02760b3809b009a012c04e805483f3414410e83ca813b08f41d9881d07b61614213919906f619dc7338ce119b613942ad809c813701340258167013632341488b9905f60c3c66c8b991c12243420c8c5309d6052c08e924903f10c3e64685411f862ff217dc09b02ce012c0268291011a323467282fb19b233946468b9921a611fc7e18bfd011a2b8c40e801f084636cc7788d6f10520ea40fb84b914ba44b46d8910c8523)) (q (ReplayFast.packedGroup 6 0x113c23785590479060e09e833680af20240c180570cee2f5c5b58b8f0d022f647cb84590f7a2f4202bc05716c2344c5c2405786a609744e9842d13e6015c0888b8d1f2e06421a9cb6d1a262e420c1c80906a6060c0b78809070e19dc5b543878cee202c1c3435390120d4c5b08b6b00ae0e2e0b78b6886a70e2c0b7c35302dd0e2e1c5898701810e2e227880b21c2007c280837d070e3cbc23685591fbe106434683e3093a10246e889f4870f04bc5e88eef16f90df65eb805717a509765b58d13171d07e640e825d03f219ac5598569246a2e3a0fcc30b03f109760fc863702dd07e60fc8113124e108c77480af171e2dac5e884330f79039609983d704860c9412e837d0dba03920fcc1f9003e04f42118b451dd202bc24e80e9047a004c219840903624724250431b8ab62f42072c7510c1203920fcc387089a0c6c33281f913e62e1218dc387003e18dc21180af093a2024219840916d62e3c3de831b17a10e1e1c381f9124e156c66880c0871317fc8f64387901614044048b6b16fa318c7778cd117a1009e51a802684d3108c6b784b910523e3c22d82490712108c41492311d7a09a41c343818702475c0c0438983020ba42de858f0bb6388a1c3c4431e0a163c317438185de031420b85bd0b1e49421bdd0c31b22488a1b7d0c3021f043c911431b863613521b0c1d304490d1e211900e84bb04cc880416f8846115c26a84b50af60e44625800d007a3c142de84070d6610d4767854d02de1de48cb80d904b90cfe2c2823c8617110c2118360804f000c18580271dc20cfc2068f8f198609941b8433f867e3e3c7a58346804f000c185909d004d05ce3ae8e3e82e311841388079019b00548ca402784e23b841b880271f1e032e005836f1901009e75e8147007239e4230800b00be05d40b9817119822d4c5a785690256067c0d08421040a48fc06480cd01961554013801f012e02bc17a849d0162197c4df8423086e3684327896686e3156c22590f507690dbe2108205247e41744b4407184ca481c00a807086c7112c2ad84e51c2d0c2e43f830a86c3115c62586ae86a711741a4842318950cde06c83528617000c185881d213a0cdc210800b153a0d247ed8c3086a73bac056434988462a8c22c857b096a0e440ad85b701b2482c735430b810a427418586e9067e002c5658acf084225f21a3c8091ad10c2e18583370ad2002c2118421136a3f6c4548c390af230c21a0c4b50af2135a19fc809198d0cde4048c3686370e4401e8f0486172fcc0058bf48593116c01c84b9096a2b62161c4351efd07b6272883e81e317fc5a5400383da000c5d282c317760b245d282c3177607e45dc812f04760bf45db8bbb14662ef42be84570d1e09142ff866b1f8a222447f8419034a03c44f290bd07450bf633589868593254c5c342c3825e002c5dc872b145a2edc1858b6323ba3e5c5de42bf9e120a6e1228852800728d400182fc852315ec76741d783ae350a001c1ed05220afc14d800b1a1608ec15f812b0ad214042108205247e30f47d687091c3e000c06489551a8e11fc0ed8579096a0b1c7d2892e85370b24138840d1d7a108410281471d7225a414d42bf992e32ac097823b001632a415f82e68523062403f89ed052107b6161831b16c60cdc5dd923517722eec3358a33130e3f145db8419214a0e4401e81ec866f002c5dc823f23ba2ef43468bb907de19dc2ce91a286370c2c5dd844d1dc2242c5c3430f8cd611ba185c00b095a2ee45c383078cee167437689f2858728d416182fd85ae002c43f8c1a85af427416b41d78cee075a16bc87f18310b0e51a82c302560b5c00590bf237e430c63682fb828e442a16bc2c3059209c416b8ebd028e10841028fdb12d2268216bc40d05850b262068d4285870b0c005829085873b8484e8ca8857f1cac75a846515290a6e63581751a790a467708caa83db0cb478284c883372c5427c8e48830f01ec2c38362830b00b40ba89151421050627c8b5080b3187c30d8595085e392c204402980b200a403d802508521614774823c822f0b24720411193a610bc797410989463652079c12f22a62b240844059804a2024012842901e600a403d858509260a343498aa31d3e116425c8e2712b2193422c8e2708522a8c760801d0bee1614079824b04221bfc2708ccf09360b247424025a2f20092026c4e7024a143a012c02900f60094146865f009a336402c81110336336c7c0926a822300a403d81170d250166012804d19b22fec014807b0cbe016405e8dcf0ab23e0466e855b00a2336c628844503090166012802900f61a4c66f823f017a197c1258c610c3e04443958cda809b013401280290cbe016420d8fd322fd0166012804d0052197c005841b1fa636a44a5404d804a00a403d828d009a01640cd802900f605042c185a10cbe33a411f898a80b300a403d804d0b06016434984450e864214841912e80b30164014404d804a2ff4014807b19ca061c0f68029009a1a4a0f6c02519ca061c08b8028830f02f40978f81030e339a0b3c44b02cd03967f38b40804b009401480e50d2633d403d419b81e6160c2138493088a1d0c0a090ed0336363c80c4059822e0162088c583006611642358605051a3a7c2138cfb09722a8c22489590c96193411280110bee084418984a50e661f02072c0e5004a18142c086e31ed2) (q (ReplayFast.packedGroup 6 0x2f45cb800315de2e6a05ec0a5017a0d7c05e80a5037d06963a98030817b029405e8315034a0cfe22081af8072181413c885121e63a54046851900f639520d2c315017a029473c845b088220746bc82210846030c7788ebd10520cfc0d781a50b1203d47aa9018862b02940018315001642746784315814a000c51a8cf2817b3b44052800317fe02f4005907119e102f6052800319e641645ff40a5817a02940018bb5062a002c5dc837d007212b45c3867706de22c21bec0a5017a000c5da831516c60df45c3808500162ee433b916b07de22ec6e7868d0ada2ef21bec00b17720df45db86771162373c8e684190ab22ef407484990a4a09548f2437d80162ee4458841909322b4218ac31506fa2ee41a9cee106a50dbe852922686a70d4c842836e86fb48d45dd431597760c54933866b16c62e1c8428bb706f7158c6e74315977648d45dc40bd903a02940018ed101790b5e5778bd2817b0b5c0058bcb017a2d9c2568b8b16ce19dc45884191ade428c25a8bc8817b0b5c0058bcb0cee02f45c58dcf057215b45e48f97179d02f616b800b179619dc4588dcf083215640b7823d017a3f7a16bc2d710122f2a16bd235179902960528315103a000c16b800b095a0dec84e8ca91a7a108475c437b84e23af401c8e79001612d488990a50bba411476588b11a6e075c3b88573226a36c45f386be862b029416b8003103a3b8400580391cf2108c49a8aa3062a11cc1b8c01f093a36c404b840901621b842d443159f1e002c84e8ed1197631f431c8d5c85af029418a800b05ad0c5605280031da2002c18a8c2b073222c218ad0710842002c5a48b4712f902f622c8c4b15461a341f1858513ea3ea471f8e5906961f243b380d91ec50296001881d014a02f418a8e79146a10847708cab213a350c0bd8eb91a7d0dbe22d8039237e481c85f91d703ea48140c0435388b646fc8618d911b3905ee222845b09da1bdc71c81d7225610fc7a1817b076e1de218aca351a710bf63a1868f071102f60528003017a28d469c8c1b19561b0c0a3814f1c7234fa0ebc57313dd02f600180a5017a28d493381d6817b305482c8d38814b029400180bc85cf11348b640bd9da202f2110c423062902f605e8f8f1dc2088486f825b9ac6026c18742218886116c01c91bf1dc20d4c1b78380817b3e3c86f82e6814b02f4001881d04420294577830b1855029600180bd15de088422b881d20b2358c5a6824524462784052422184422bbc12d422195de008c2278a3500c6051c17e8cbd15ee476463f8faf1acd02f6001881d044219dc05e425b985a0e6448e40f5892a208c2118d790b0211f407a41b98dea06e2110c0bd1da208843358d628443108c221865f1e4e09142ff85a5044218c4539824d1e66214c00a801103ea1c442028721082908863358c2c82133c2447b8745070503d62d285a7092a110c3f28737193103c62c18743021102f60b389dc80af110402b409b878a357202bc4a31c69000e02b800301e22e5c04d800b173e19dc4c38b571739026e04d8b71024a002c5cf8b5f017a19dc40e8370817b3bbc5ce409b8136118407a409b80162e7c04d8221170619dc2b4811123aa02f2110c00b1b86026e5cf8501173a097404d40f18006015c5d08b9701e2096c5cf89270ab6088212dc00300ae096a110cf8f173903c65d0881d16be03c45cf866504420dc6689816f170508865cf86650a022e7404dc55b013503c65af8ba104422e741b88b8301e22dc40a48d130a0618ec81b40f1888603c21b8c221173a0bf640e816e84430bf45d0405780ae000c110835f8016427466f422180ae000c0dfca3519c106a609880e90ade232c0e081bf087216141af91db016a003425e85de80af000c02b81a9044109ee03d864b0dfe284a0d4c03922fa1274211800b08b600e407481a91e16266c05a823d23c906a6074849d084635bc25c88291f1e002c73c881d04f61934018838d0ace1a044b780bd0e4e06a219fc4231ade023416442219f1e0884280808d10120cfa134c24704d10cfe8a082b78d2600c43c08186844308847c7860b0d2619dc01887810ace1c8c0d482b7003e108c24e88291b6e102215bc45b0072266c11e41a98a0223743ab8a410352250a110c221056e28d467e42b79f1e0ada19bc4430bfa3a5c8f942b788b6140421188291ade279425992230bb613fc7f18719032909a63298db70c65088622d80391e56497c11082f480af000c02b800b10fe4274601425d8cbe19ec0184057810e202402b41f98cbe28340184057a2821a4c15b402780fe058403840038006009c12e80571f1e015c13884ad001609a4183800b03f109a60898b8f171a112c781425d8006009c12e8057067e3b8419b8f8f00ae14041348bd321a22f5a19bcf8f067e3b8428082690226249c19b433f9f1e0cfa1a9c45b06f646fa19fcee1067e2ebc404837c867f202491a833796fa2f449108b8e84bb000c013805704ba48b402b425d866e48ec5d7837d0c16097219bd23b246a097622d8265237e0dec0fcc37117a1015e40e81f900ae202419b8085067e097433b8b6b171e113c64f891316f9097612e8353060e2d721a9c44f04ce465412181d1212a1a340c8846e867f20245b68bd711022e4219bc81d03f2015c40483370cee1a0419f8bd8866f20740fc805710120cdc4c3838a866f) (ReplayFast.packedGroup 6 0x11341c640c1818210b405d800300e619fc0fe40c19da201cc134830b0ab2045c089818f01822d9c5e4860b047a202c5d4805116f1030618581170226063c03980bb0006156433f855b0846182c00f823d01e603020c7c28704d205bc26a8a59031e008482a41138ab20a1c22c8423189609a407f819102261dac26a84b507221cf40068a4f0b6e10d491441178ab20a1c22c842318962a8c05d800300e609a4140860b00723e3c6b78829126a044c7ef84b909661e04018828d0c9a192c4ac80751d7a06ac70e86ff04f61f0427086db022d0a1e134838505ae113414342d7870a02ec001807304720b5c19f834907322a0c6bc4349884609a405d8003069205ba19fc2d708460e1419f80730176000c1c08d790b2a2f721c0c0bb000601cc134867f022605ec5ae89f316cd0b5e19f82690176000c14080730c1629ec16b8b9102de0e0216bc33f0176000c03982690cfe27cc2b182d717990e161ca844d07090e6605d800300e60cfc13482810c163f7c3c0837c872b108c41485b11f1e116c01c839500e60e142f6833f0ab202ec001823904d219fc140860b23220e342ca824d1af237ec30d86411fbe1c743ae86930f850e561c280bb00060a040468ef1049a0e3605d800300e63ed420c883510510e1613480bb00060cfc14080730c163e3c1c0c38117a50cfe134833f061611342258f8f17a50e0e001901100e50cfe05d800300e609a433f833e870315841be434982f6296218dc24d0b624572134d09d00e508de24a844108be13b468e8fdd0e3a17ac30d41ef8502461a07ac44d191101ce0f780bb01ea01cc7688bb883df03d40398bcb046e2dac22780bb000629e45dc81d903de2f5c3428bab13e60c6c1a48b8e83df03d403980bb000608dc5b58bb91b262ad401084d5063503d60ec8073046e09a40f7908500160e045e983830016428c07a8b9087030764039823704d202ec0018673070202ec8298002870307bc005908502ce2da4237856301ea2d720f7d085001602ec0018bbb176e07bc9338b8684d30764039823704d2002c05d800305020e0c1c0800b070602ec00183850ab62f4c8118b68870b002c0b3830b870611ba134c00b061609a21c0cb670d722ec45e6433f8176000c2378ab5050f113c5b642698176000c5b19053177508de03982690176000c5dc8281050e2f2c22082b317a207dc22590a308de2e3c2b08bd9046e00c2159c0bb00060a043f78ff8850f02ec001807304d22ee47c7828717a109a640480bb0006002c5dd8673089a11b420c88291ade09a45da908507462edc8518399170d09a605d80030ce611344f98987170e191c5db4237846e1a4a10dc45b0435032e2ad8569194d01ce05d8003050201cc043838d04d1030e140838480e709a403980bb00060a0422d82b304f23fe406180cb0176000c140833e819710840fb846d0896032c6ae42b380e602ec001838105ce0aca1c0cf8f04d301cc05d80030502264c2108c19070209e47fc8d3d04d240ea1c0c0730176000c1c08d4280e701cc05d8993000501ce4048072871b02ec76c8002870702ec342800280e701cc05d800b12aa0acc001436388324362039c00b0176000c842845706c60e0c60d8d3900721b5c1ca8073084208246558c6d028e04ac38a43838176000c1c0c44d05650d8e05d80030d0a0a040438ff905730934464428783ee261a134c281013e34f42b0804a84470eec50240bb817642341c040bb870202ec34d82810a82399c5b5421d8ad2158c61441f78502197c343804a82f7087437541138572044c5e440bb80161a6c83e838104460e0414081f700161a6c83e80bb14fa182c0ec826902f610645b68a0b24d902ee005869b20fa07dc5c88381050202345e6812b0ad20e0c92c81a1033e2f6c1df80bb17a6428c1b18287206e2db205dc533096a15e445780bb100612ba1c1c381050207dc005869b20fa02340a38db3076509a61c680fa8323436c0c891d283ef002c34d907d07020ecc1c0800b20fa1a6c0fb90ab0447088c5e941f780161a6c83e838105022f340fb8269010e2db409e80e91fe6471c5ed42698836002c83e869b179a0e0c0fb8269070107de005907d0d360e040fb83b3a11a2db20fbc41b0702002c34d907d179a2ebc140812f0c1607647ed831f07fe2f4c2ca90c108fe3fe40b684b50af603a40fb8bda8747091c8768c3f1e090e662c08525093203a41a7901684d30a040b6857b04d10e560ba8db286370c6c5e5438d888a2d2c2fd845703ae341c37b86f11b450e2e09181c8870f3d441988efb1b090e0e7ed8bd287031c3c001437d8d2600c21b7c4b51e7902f6276844503ae38e49018499017902ce059832520550d7e005869700890d4e226844b19f109a622f800b1ff23b3c892843504d107de7678e1b0aa2136c27b83550afa05b48ab845f007212d47fc8ecf0aa2105c21a876f03ee18ac06c8e5f09b50c560a381a884431a3c3a192250afe18c487185cd0a4e162c91941bf80160d4a0d7c44505f902f67008d1c814b12d42ab4003837e029405e8b9700062e6c22081af014a02f40df8b9700062e6c40e8315173e088407a8890862b029405e9235174106fe0df80bd014a002c5cf8b97000635d45cd41bf814a02f45d080a5017a2d7c5cb8003173620740df8b9d246a2e7c3358dcf0ac603d45c141bf814a))))) (q (q (q (ReplayFast.packedGroup 6 0x1407b809f00061a1414080291952428c4eb409f81ee0014001803f1f423e0469e81171952027c69b87bd08b233546a1409f81ee0014001809f03b205cc07f8d4502f6240419e866b1a8505ee00280f7000600fc7d08f811a7a01447b58c6a82e7001407b81171952000c01f8fa11f020dec69e411781ee00140018edd19bd03fe0028e2081ef03dc20d8da901ef045c00180f701fe00b433f8281000a116c7c08427082610440b9817b1546428c2ce86ed060e17646ed80ed1a6a35041088313231105ee0028d3f0ac60aba0b9c00301ee045c7c082810c6e1a4c025856d124d045e07b800500060a04014842701fe00b422d84130b6208e433f86a10c3e1cb410183e906020a4a07bc00500063e0407b8d110cee00a466e90a3191503de0018f81000a03dc5fd8c17017606645f54105800a000c6458d1117d503de02f80f701ff0a040b4800281ef399c00180f70052113c0028c8b23b201540018029000a322c33b9235060e428c6708cdb06de337207bce67047e01cc40e80f7000600cc21381b9089e47640028677246a16746e7861f2146156438e8d411a7e3a7c551868d09720f7c4fa40f7889e3c0c0018073047e00141f7881d084e156407b8ca70d42473433b92350c3e32b4655871d0d1a27d44e482a3117503de0018081020a19dc2ce8f25110d02ee76e8002813702046434005800603dc016842501763a2c0058073097224d42308e2703722a8c04d850102e6001401480ff1f1603b424e82110626405c16e83710b0e06043c08ebd0c9a012a04dc0bb001601cc0b981f70006001408b80291d82357404d896082e7000c0028073022e02ec0058cf71d8233c44c38073000a02ec005865f0d0200c208bc003006602ec00580f700e6045c0028029003a09fc39681cb049a006413b9236822f02ec005800500e609740018ec102e6045c0018029130e32420b9c003005233bc8518c8e82d300a4633416786d6445207bc0bb000600140148294800b02ec005800501ee24040018d1102d200cc2128e8b153a05ca07bc0030176002c0b48d11000a05ec5f98033084a3a2c25481670ad204ac54e83e5003a3e0407b8c31089613948f490d31f72261c29f8c3908fe1c7432f875d079e097c3df417387ca007407a80f682d3000c21280bb08b200cc74584a902f6113c0b3800502d23bcc4f9865f000600cc21281b901763a2c00283e50016007434084591c7e3e0407b876d1ad505a622c8003089e14040058f8119820f14272846f0a7e197c0b94167800a000c68880bb0016059c0bd80050176002c00184251d82181c65d8005000602ec0058033084a06e47458459089e0f9400e85d91aca03dc346876d1e25059e7608c2a800b02ec0029195002a03d400183e5003a109474581b901ed00160b3867702d2000c688823f02f600145f4872b047e3b0a0bdcf15000505a60b386770006344476081fd1e2a10b45f7846f1f0208720b3c00301763b0411f842507ca3c540b340f7897203da0b3c677000600cc0dc8e8b154616746e785591f0212e430f81e907be1c7434689f481ef3b9432c40f584860c844c740bb80063b040bd80f702d203d403980bb1ac632ec34981a481ef202407b816901ea01cc05d8cc105ce07e41e2846e81ef20240b480f500e602ec17381f913e503d6001816901fe03d407b80031a2201cc0b381690176096a07bc073000605a405d80ff01ee064407a8cc68323000c68880f5084a30dc6b490d308fe3afc0c7c4331de503de001816901fe063c07ac42508863b8c2d385a501ee459c01981b90d8a0074122821f01ea1afc8d984c30e820a5c154829b0e220e220c7c18f00063444039816702d202ec66083c5061d063e03980031a22059c485417b9c26000a0b4c00302b700cc39880288177056c03992351abe32f405d8c2d0ac605a2089c607022608920adc0bb00e648f40ad8bf51986156c0b4c6771b9d056e11f86770009045e11f8004822710940e989e508662ae207ac1f504c23c12002c56908de10ac2168004817702ec30580031a2201cc0fc8353000634442cb846e8177182c140867f00e602ec04482b681831e0401840bb80e60a0430580030066116c34980310176113422590df198608e419c40bb80e6182c1408693006217a480840739f02000a002c003003a04ac1e34003817609a4060800305020014039808701ea321c5c340f581ea001406082690176063c2b68bbd06de158c5db407381ea001405d8269018201cc00182810c16044c1598bb7022e15845de80311a4e00e422c8a6714d235bc414864d00ea3af40b581ab054e1bfc8c441138176000c0f780f5817603041348113176e2eec03980030502182c07a837c822702ec00180c104d22eec0898b6300e619fc0bd84191fa5044e05d80c104d2044c5dd4005817609a40608a6714d2000c14080730c162ed40c785590ab615a42b38bb7170e2ef422b84b5000a2eec3b58fab0bba056c527816901b2256417986ff09b61f042d782cb04260c5a002c0bb04d203040c88b63089e000c5da818f0ad22e1c2ad8bb71b862dd4273800500e5064605d80c104d22ed40c7855b176e12d422b8569170e01cc001867f007245348af841706362eea0c7c0c1017609a403980030cfe045c6e78b62822f0acc05d80c104d22edc22583828227000c1408ff9049a) (ReplayFast.packedGroup 6 0x5dc16683eb103a0dc42cc8ac0859b44d404b8edb05e636c4166450d89921434287ceb10331143602f84c9061211642858ef31d620ce2285ceb103550c267ad813909e61c1c41082bd093211646258aa30eb60a9c6d881d702f20c247a244c98a161324283c00b061513262858f8b15123e0422c805f099219740bf860b0112167414f83ef0a0d13262138f811ed61324183450b8a16109c7c0845900160ecc1dd8ef322060dec7b582208a172a2402f80890c16109c7c58a891f020a04106829f103a188c1f7859b0a160cac4c7450b80be05fc1318507847e2532281c12923f112b6748842f095912de7bc80dd172909ae25b826a89ff04ac7f444fd833206ac2cc81a489f744d409b81b11db513d673a83be89e30efc265c59b099505f681c8d7f02f913767cb8756805f03b409b81b1005d135e7c58e051511134e38e87230b9e0bf21efc147150d09ae3b5868d08ba196c32b826b07be1bfc88d429984ce3ea414c44d18dfe1382266c3b90e560d62265c3ef08e6084c43a447995461a342bf83df13d227d2131c26308f113261738ef30601131e32f867d00611316392872b06a5130e1a986750e4a3b0a260c02906710bc612082f0897b04f47f744af841240b2256c7230cea185a04ec72b013a274a1d4c21f22060aba176cfed087d00be04b81371fe2208419282ed1b721ab40e98e5b075200ba0e4c6bb039228c45bd44a7823a07e2205c4370c061804775840a854727141518a18894b16740514475a166014a178cc9f00a507ce2ff8247064a47dc0f98d0e805f00bc50842ed812e04dc1928821128e0bc417685c084c7052423a40df81be09ba05fc243064a27e409b843d104208a40088243012e27e48e08329026e0c9421e84fb04c617046dc822905e202fa251c2432011128691a830a8937051c18c814080d326a403440c380520c6a025c65f1bfa012a05bc03f0185011e05b8046847b202411e404b8502012a03ec53300f9065e35a819684c30744130449789f638b21d8c12d076102ce85980b289270fb484b44918886493a162c2c51f65122e22f84dc8913049473d44859dea12120ddc75f03751216553805488fb169c253893283cb06440f283be80d301a48a181008737051c15e839a88f30e6c19e4477877e1a4418d4475829e086a1c7c2ef0b7a40a2001c003071d11ce001924888df000c864434380060d0a236c0030bad11ae00190e888cf000c81a446580062aba227c003155511360018a6a8897000c536444980062cba212c0031aad10860018a70883b000c558441b80062cc220ac0031641014e00180528823000c592440d80062c9a203c0031645100e0018cb487d7000c59c43e580062cca1edc00316550f660018abe87ab000c56143d180062cda1e6c00316750f2e0018b3c8793000c59443c780062b121e2c00315210efe0018bc28777000c6a843b7800635621d9c00319650e660018ce8872b000c66c438d800633aa1c4c00319c90e160018ae08707000c56e438180062b8a1bdc0031a950dc60018b1e86a7000c6a743498006352219fc0031aa90cf60018cb08673000c5e0431b80062eca189c00316050c3e0018b068617000c6974307800634aa180c0031a590bf60018d3285cf000c65142dd8006304a16bc00316090ade0018b088567000c69842af8006354a14ac00317890a1e0018d4c84f7000c6ad42778006339a137c003191909a60018cb684bb000c657425b80063192112c00317c508860018c74843f000c63b421d80062ab210dc00318e507e60018c7083ef000c63c41ef80062dda0ecc00318a506ae0018bbe834b000c5e3419980062e220c8c003173106360018a6e82f7000c612417380062fb208bc003184104160018c1e81ef000c54640bb80062d9204fc003184500ae0018c26804b000c5fe4005800600a464640038e1e000c0128d11005200ac04f800b000a33846558685013e002c002800321463e0469f402580560014012809f00161c3c60d402ba0fa03dc00180bb1a2200a404f800b1f02109c22d89e5020a00ac002826f1949041600184271052027c222845b001636741d1872d09e61c6c126821b032903de83e800301763444014866b000a322c7c090a319b902ee00180bb050200a40bd40bba0fa03dc335844d004a001460a8bfb017627cc08240f7a0fa0094002800317f63e0460b80f7020a48847b58be081ef027c00189ab1f3d01ce11489f1003100ae33580050006254c8518f811a6900960b98685013e01cc07b802b032200940058b8119f103de015819102e6027c00580050d0a3382015c02501ee338c01280f7013e002c0c881730cbe00140018f811a7e091401540f78322009404f800b01ee01cc08b8b811abd045e07b844f004a05cc03981910a3a197c04f800b0ab2119c0c68d6c81ef06440b9865f013e002c0028d39088a045c02280f6832319ac0b9c173004a062402f817b98ce000a0b9d05b00060094227800513e605cc7c0837b1a6905ce04f8445089e0bf423780050006158c2b68f811a81045e842809e804b1c3c01240ff93ca3f5478040cb888a0882012c0250196027c00580050cd632aa065d05b000a009404f800b1956408c64580ff194a000c7c080cb1b9d03fe04f8005089e111417e9085195a227465340f785fa351a012c003000a3b74012409f8e1e)) (q (ReplayFast.packedGroup 6 0x46403080cd09aa12d4006801502f9018607d81c9010600ec0d4819300c1046607d80a3010600ec0ec8aef07120484057900100a903ee0e480a300be0224005808302320ecc13780fb03310466051805f0112002c041803b02320e640bb84d5096a0dec009910f02560edc03d856b07821a0c42a88b3114206847058147185d046604180a3007604640bf80cd096a443a066c5010392028c02f8089019a13f20bfc12b0846135425a800d221e01547bb8ac9095904660e480830076098c08c8239096a2bbc8878209203a0d4a0bbc17f01050466051808302fe0e2207dc4b5221e033633c807b016d028e06680fb05aa020c051825d024a002c1d9805f023205dc042800b07663e5c1218269131e1c8c11f8aa506da222a08cc0cd01f60b5401d808301460974273812500160ecc1e38f9704d21c8c11f85110ab204640a29115069e057208cc2670c0a10a414086a901ea465412186cf039600540e88e771ede16546c6874081f7033401d808300be484412e800b076603ec0cc808509aa12d400a910f04d21c8c33a8c9f1d6e1d5c45f8205054221ea07dc0cd0076020c14086a92422097400583b3078e007421480fb086e04641348723193e014c09782410cea0162066c03b0106002c14086a900be063c066846d04d614040a28f81010a05dc20d82210d76108c26a8e0f054e005481c41778a020514236808500a6002c395817684d700ec7c081a900c305241318ea100c210ac12681010632393426a426395de06aa066c083019a00ea0d4caef03f1064e08d811d03f211046cb418f8076020c00584f9031e327c029819309aa12d40098015221e0edc83a83b08327020c64f8053031e04ac28082410352020c0c986f5221e0f2a0c9c18f0076020c64f805304821cac0e482810d52007c0c981190bd6463c2054193832606920e4cf81010506a68fc849b07cd063e041800b193e014c0bf837b048212d488784c282ff484401d417789ba2162066c0cd09a9058e1219174823309ac88740fb885200743f5840518163332051c08308ba42a401d40838076020c05182d501f6049412e8ec11c12058c0cc40fb8146098c041833d01f60b5422981f081f7028c131805f02fe020c19e803b04ba3b0404280fa8147020c19e803b012e05dc0cc80a3023611ec0648f5708322a1c16186128147020c02f803b00160ecc1e38ac1003e127425b825d02ee066419e809708a63a840a38ac71a02093413480a300a61cac1208459015e108c5518435086e016408c865f0632196c1ad876d058e36c405840a39b8210d405740838076127400f800b00be020c1dd80a3010a0ce40c7817f04c6086c35d8ea1085a108c4118409069205144e181210b2a08fc42e861d0fbe0ddc1b9872910be0bdc430418f8106028c19c805f0076007c24e84b70692025c00583bb015e10d40c98053026e370423d8707210d028e041800b077600ec24e8ec11c320d242ca817704c6086c7c581fb014505de24e8e1901da007c04b909b0162375c7c54083801600ec02f814f010602140bb817f035203ec08d8fc3039103ee2298845031e03ea0d4c14f08a63f0c0f881ee831f050c029817988a6014475081ee82ef127400f805f096e05dc0958fc3035505de04b814f08a603ec7e184e50abe0efc7978053026e11ec064819e81f73a840d5408380763b0407d80830256129a041c03b1d82020c77781f881f700ec24e8e19085203b400f8097213602c46eb8ddb00423dc2061c00b0766327c192826f06ea3892041c03b003a10a4869847f031e101201dc03b0106030c7c08dc301f6002c189830f0a0e096c18d8023060e05dc1ca8239208608246d682930082093c02384a482ef020c7c080fb063600ec6e1825b01860c1c27381250a0e03a4269851308fe39ac0b1c4190d6d030e074852509320dbc0eb8e391bd205e2041c0fb0076017c0058301010600fc0118ed504b6030c0438176818703ec180803b0016020c283845305ae0c3c18980e90312030c18384e50352058c14c86230832010a14cc13107ba0f7c0e141a9860e15642c28f2f01ca014a061c03b026203a422c85250b0212648d58ba710ce38ac80f82988107020c061417787be06a207dce75001600ec0418029182213c2041cedd08ed00ee02f84c9007603ec25a85dd0612020c18d800b056e0b5c1738507072a410c0bb84af0472082474e8447083214241e086eb00a60bf40068015059a05f60be8faa8613017c264803b01f60c6c25a85dd00160adc16b82e70a0e02140bb8447060e064c02982cd04b60524090806105fa093434691ad23950b3627c921509f60c8c6d84177801612d42ee84990ae60dbc0eb8e390ee21dd46d884db1bd226747a2805307420d2c6f6834c81f700ec0bb80fa8327008c120809d085a10bc7508f2f03260814020417785ce3f0c18040fb89920c6c01dc4c9001613d40bb803b0992017c042800b08b2312c07d8447059a0e442db8c0b099644d41408da90a16207435f849f06120cb41a081210a1d0d0675881ee86131bec1a042cd81f600ec264805f02fe0214131886308b2142c2878ef3083e0ce207dc4c900be00ec07d817f010a098c431849910ca0fe4434800b07dd00ee01d8177883236a201dc00b00be0c24223845918962a8c28684f9096a2d2c1c886eb221e1944006803b0aae) (q (ReplayFast.packedGroup 6 0x3a42bd9135093a007c309815509c210242a986d3069e3a9c1558e8c807748d4019c033007601640178e75052900ce02c849d003e00bc02884d5096a115c211803d081e3c14204402f8066016405f805f1f023e2c544809b010200ec20185a1075200bc024823b00a5026e6fc8433093a0d1470c403380b202fc2138f8b15120a7c14b80df1f1602fc54482a90102083414f809b01da006c019805f01960c1c12e92350b42440c1bd81f9012e00bc05140cb9f1602fc54482a90102083414f809b01da006c02f81c923de0b9c16a92350b42025c01783b301472c5c051409b8196026a06fcee90225032e76e80be813703b402c80bf00be109c7c08f8b09ae2a2414f8297246a0eec40480ff1e6500ce7b580df017e3e2c7c08a89053e017c04d84d7084e00cc0dc923501960eec8818220819702fc04d8f6b1d820a0440e8127008a032c23681f71dde0cfa06fc0bf00be026c26b8f811d8248d41d981af008a09a2051c401016101260fd80490146077205fc05f02d102ce08e812b04b63dac1834061891a0182033d1230165014605f806700a2092406f80e51cea096a072cfc305aa107410e8023101208846c9811902aa076206fc051137602fa06ece75060d02fe12480bf246a0eea05fc0670436017c124845500a23a8406e880908cd019e028824908aa019c0298137064a3cc46dc406780ce02fc1a480510492115475081471ce23bd412682770792104406f80e5026604ec1dd41339e6611f40e9815281cb39d418040df8022007c79983010776168c10a40bf80a2092422a8f310579019e0288067017e0e6c54340bf849218dc02f8581026a13cc04b8499174e0af42928c8723561c1c8a78e6110ce06b4715808706d2004414e8f0c80cf019c05f880b060e037673a8050817f019c0288fc304b9019e028824908aa18dc02f84e51f86019c0298ea1028e2b1c77a91e9049a02fc06e808504d2039441680df057e0eca072c3f105ce202409d83b281bf11544168431036e0ecc31f868f118103760288fc323d203741e883cd10160cb425d40dd80be01447e1824908aa3a840a38ef523d202fc09884551d42051c0a740bf810e09bc02a80e90369019e0288fc30492115403380df0492014402f80870c6e04cc0748ff303e612140dd406780a2092431b805f01ba051c05f80670ebe15740af81331a1e03920afc0850b0e0ca43bb88b8817f017c05f8133029f03a458640dd950e0142033cfc304d20f2c0af40518672092402f80510332053c029806703ce07240d281ab0afe126415e8b95027214ac62280dd016a1cfc168414f867201440cc805f04a6064405f910303dd019e028819900a60ce40a7817880a3094c0c8844b08420ce4033831b101607bc0aa805100a5055624e80e90756090c09e81b1002e026404a80b51ce6335c165822280cf094c0c8844b08420ce41fb84770bfe091403380b323f607bc8f781aa80cf0ce4029806703de0e2c777406780a6094c0c883f708ee0ce40aa805f0262019c7cf81aa80cf0fc412981910672092422a8637025e2fe403391e9049a18ec31f81a505361a3c784894482ab03a4210814702aa07bc098815f057a15bc58680530356138c0ea81a484a7094c02f8281010e0ce41248c87035647bc7c4831503dd094e0cc824914060ce2127c6e30e9a12640a1886701d214943fe87ad1c050926127824900b239d4159424f84920164011824f1daa0aba127c21f0046202c1578f710805092602c82948447098417941c988aa072210ac5ed0482362a0fac243084e279429e843b0972089c1908ee483db00ec77a8394839b008422a81ab09aa0ce40e4c55f09ca053c0f690791f4506ee02c869500620e641dd82571bfa06ea0a9c44302a60d1c35f41b39cea0c2a01dc03b0565054e35186b3065e054a0d4c4b309de46c208ac325022a3a3a0adc15b02b1064e04b8265048a430c90391bf187e191408380111f31063e68883bf246a0a520bfd22d00a5043e22d90c3021e46fa0becd1103de13fc86182fb237d05de0a381b2818b39e422d90c3240e46fc1d2818105c203140fa8a7682b709241eb807f1a22481c61f82ad002e004418884bd0429056603f82452186481c038801502c20e1a090d1730012458206bc47304262342066c679084902e61858af10565028e0e58a10813b19c41114083848e01ca02dc28b0c760a4a02cc0590076002c02d8b2d02de020c005805b0442016401d83bb02b626ec1df405b80b200ec66880a3010601640c4803b019a014c001824100b6048420684070672086c1a480230b3a081404e804103c612940ee842d0172035c17c81cd072e39c2090c03b00b20334029808300a20466229805b00a609040c48465089e07bc0118e7102f205642ce82050082078c0ee80d705f207341cb405b81d2127400f8029010210a402d8e191062375c05840cd8076033402c40fb8486263a066c49d0846007c20480e9015e116409e83ab0362004c4988d7c81473b4401d408380b2202c01d40618966125a02cc0a3010600ec00581c901f601841d983d507b209bc16a81990462008c21184d515de003412e8679041204946d68e9d00b203cc020824f04a60bfc39180b90b55018607d80a30016020c01d806104420e640a4811d096a2bbc1bd80af24b210d48e583b680c303ec02f80830076) (ReplayFast.packedGroup 6 0x4a423a82248157008c0828023047e029416e8f8d08fe168c0558117015a08942798d23123605ea056c06915f2023c003801b14fd02ae01180ab1f9a05ea055c02309da17b430e86190e3a198c29385750055029601180a51d820412052c023012608fc034812b0146014c395890f022e48d40bd8f9700561454748847f085e463c4a840a3804601a4095859d246a12b40bd802b0137008c64f80fb1f2e08942378319218a045a049c02308323c5c21482dc80d3008c76e81728077008c00583c501ee03b4544801b1f1600ec106829705520a7c799801703ea1684051405180a20a1a033cd110a02062404a40339a2214040c4809500d20a04026806700663e3c0ff83bb09522bea019cd110a02062404a80690502013440e80331f1e0eea033c147237d00ce2af8fb921a61b240198425121e014c916821f22e6431c0a580930342121c400831c8067434c23f8fb90abe139400f803300a61cac8f483b70d1a20543ae876700ce05dc2a184a903fd019e10586051d6e263c74c8261002e4864753403384160994916824301f63a6418c8147218e00cc110404d856e0b9c185839504ca019c2239235056643cc2718e9105fa3e5c0268300812b01a4005880905ae0b9c04a8395240e00540e881d31eea03141808abb03250256034880900960804140800b056619b4856889080d339d40254067825e05fc27f4061a46a0aba026c90f0066014c0a3817080671814140881d0abe243c68a819f00a611fc064824323fe03ec07a826100220aac1b380328097008c0d5844b0176012c18d804d0a820efc22384771b52066420c818f0256181487984e31d2206947cb868d06721be4487862300a646fc170922d03010166009800d01550136025831b005e0ce401180bb1eb6401a017c02300960c6c21080bb089606ac02690c3048a09940ad817d00c2064c197849f005d0136005829508a213943058421031a1134225819100b2014c123806703de02540cc855f0dce441c585804d0d9217d42f980691eb102561f8819100160a541188e070046002c14a85f30bea0164029813d03121084225824700ce491405d8c3f0bfe3ef46d8818d089a231c06887cf010201a624084830f9901661f8819100160a540c6844d046a47a40d284e91c0e17cc02c818901d216140408481090601a43e687cf01a2035a040c5a107f901a60c4800b052a17cc0c6844d0902120c28287cd0f9e0344074800b052a01a4109847311aa1894467406981d2064410984730cda234a02cc3f1025e064411a8e070be613a40c6844d0332157c86983b907a61204241805b034605343e8404b80b206ac01180bb00960ce4034849d003e139401c845b084602bc77091bf1012104c2048199028e0efc0c785890abe3cbc0cf8d7d00a6032416782ab2329012e025808100d2008c0c8800b077e08e405d821308e6167413f896311da072c125836b1e71020601180690322012c00583bf098e0ce427280bb0b2a454c029827f000e072c79c8319064a040c0f740698256491440581988097064424e801f052a108c4048409077e012c2ca85ed21fd017e2bc816d01d2401202cc0231f1e02ea028c0510712008c0d58d110209014602885ed0cce07f2028c1ab06f619b4028824707da10546de824d1e76214c0e58327019e3df418340518cda0a04014805303160972024c1470201010e0118104807702240148086806702b405a8095234100be73983610d7d008e01d80330c6e00bc0288023008602f40d54043804600bc028803b006618dc05e880901b9008e0198455005e014402f8023009207bc02c80530086021c0c8825703e2051c0a481990af603a40e383af039d010e0178023009207bc2739245007600cc22a824500d2012402c8023005e07bc0218ea700a2051c0a4819900c715ec8a24043807617fc1228261006618dc0178051008608a202cc03b005e008c123804903de139c922803308aa01640cc814900d1016601d802f0046091c02481ef09ce4914019845500a2017c2bd80e9027a01a40a381c103860f5c0434049804600bc0288dc30332140401984550092051c0318021039a1bac7ad831a809300bc02884f9006618dc7e48faf074e115c052402380661154738824d004600ec31b802f00a217fc12282611e66010e00a81d31ee9008e02c8023007600cc22a8383070a01240ec80630292010c20c8ee91cea07b2024c02f00b2008c019845500a213e404b8dc304de018c0a38dc100a6360c1d88faf00a900ee024803b005e01440408aef06150206596809a809300bc028803b0a0202041318049005e020440e803b00a20c6c04dcf17083200f2040c033010200bc028803b0bda12842b9849909da11046bc8dc51a3a16540a1871d2472014a040c02f00a200ec2b98080807b15cc24c87e509da12d43758ecf03ae136401e83ad1b6102061f88023006617b422a802f00a2115c25a8c94809300cc22a82571ce20a0402440599dea00ca01dc033005e017c01d8059010218dc04386930cda02da040c03b006648d41cc4059807600cc024c02f03c900ee024803b06f501260248033246a00bc1df4049806611540178051007601241d98ea1028e0524110809709f23704029823b07623ebc1db40498836112459683db00661154017805103123a840a380431ce2106412681b31b86)))) (q (q (ReplayFast.packedGroup 6 0x234006850706160acc05180a5048e014c1dc8092814b0a0477f40a3800a082418d400d800a0c6c0c48281011a027c051800d04020294126828f10a20b4a052cef1013d028e14080050636182c0518469013e0624046820122120a3a051c09f031200140468351056e0b5c230885104f201dc0098015006a20ac81c82f301de310c125402380460f1204fc02305b9020e011822480e7008c0bd4065804605ca028c023022d00f601180f68057008c05d40258046027a00ec023005500660118024800b007400780050016225c688802905ce02cc00e800f000a002c44b9119028e0064029802d06320c9400d825a805b003c688800b112e0e5418583751e71006e12c80fd060e023c7b44019801e001488c814704f2007400588971a220e54185823900520b9c19983b907a639040ce855906320324266835906ae0c1c38e82c70a56041c12d801b0162023c07e400580ca0014007802d00e634440148019028a28440e5801d007a3df4173403d801e00b403980651a2200a400c8145030a014c0028235012e006c07680b1058e00fc028811b07720d5c1ae8705010600f4157408386320ee411a814501f2046c2af83d30346051c0a8814d21ce0aec21c87f100f21f4c12680d506060a2a00cc06500a601cc08d8005003a003c68880291f020064173840304620cf41f8813908a20b5486584eb040636242d0800703c6040c19a805a803301cc00c80830272087a00cc00500ca3e040298019045e020c1579173000e3622049c66d0525020e032809300090066007802d00ca01cc00d8053000a0ee400e8f8102360c0411a8af9023e023c06480a5003101960398143000a0074041823100ca096c00d80ed0146029610180988147003c688802905ce00b400c808f1f0245cc1804065800a01cc08d801d01060acc01f805109420c94118800f1a2200a417385ff048e066c114830103963ee438e80650b2a3a4a032c24723ee0934032862c8107003c44b808301da01cc002802d1eb6376c0fd82470bfe08c404c8f3b045209341b6828f0cbe18b204cc1cb1ef60aaa041c595063e1064007802d1bb640544144073803a003c016801b01b623647b38017013201cc15b80a301da02d41678e730105028e00e8073000a014c0078d1100520b9c048c03d0565020e16580a480e7003c03980ed016a00fc02888971ece005c77b802d0036236406d809101460b2c05584e7001e225c016801b0bfe020a055c41d0bfe029674d8364814700fc039805100a60014007809101da02d406d8ef71ece005c04780a30772225c11a82c706ae0c640ca824d180e0b6414540a381da003c44b802d0036344401483c705aa3b3418c819504ea09cc0524073801e225c7b3808f002e3bdc016801b11b2036c6888029215601cc1e3833d05aa028c275846d02060c640ca827504e63a6c07580b5014b193c81840a38bfe091c88b82c480e7003c44b8d111dee3d9c04790ab003a01cc8b9889306be07da039c005001e225c00d8ef71ece42ac2ff8017003a0abc10d80730a5e1d3c3a18ebb0c4a011419f4073823a003c2ff802d1b3a138c0398247012700f40294005801e344400280931f0209dc0518d8301da003c016801b0032072c688801d072a16840f040a3811e025c8b981d881273e040078d11003a0e5444b838109260764002827722e6003c688801d072a225c1238c3f01da006c04780b105964192048c00f1a2200a427f846b220a014a034c3b30abe0eea00ec0931d82007405280a31c3210a42ca840512ae10cc21a85e10156003c688869300520df43c0806903d2161c8d780908157003c0168d11015644a412680ad1b7a19b406640ab8156087c91a82208157003c6888029015a02ac11884031bb20eca055c00f1a2202b4101800f1a2202b4118901d015502b61cc9235071902ae00783c3005a08c405b80ab028e15e403c892d1d361bfc0ae40a38852003c88c814704f2002c052801d1a2200a405180050766080c252867905aa03cc06180528147002c00e84090bc216540079119028e00b405282791a2204ac05f85330abe067c06487f5014607ec40a80ad0cbe0e6437683b4817f003c0168d11017e135413b40bf801e00b488c8279003a08c410181dd03c6072c16380191c4a20ac0868167066102de1189003000e3a4a056c00f025644640a3819f019209e411883d303ba078c02981cb058e3894415836b016902ae13d8d81076d0296760800f1a2200a401f825d07120144005837b046219e42ce81fd07d2080c103861f0be2078c80e839c8147007421489571d82028c12f84e08147003c68880290b0e1ecc060409385de0b840078d11005a038c10887f480d312ac005803b8d0619d41cc400f8046003c012802902e600ec04f867900d2062c0294069804600ec04f800f004a19e40148173040636d40fe827f049a10bc2f58007039608ac18c8325044a0474081403d8cda062a01dc0231c2600ea007c023001e027c7098023001e027c01dc03b05b9003e03480ed0046029416e8da9012608fc01e811b001e3e3201ec02300360294305844705ba168c11f8f8d08fe3de411280ad022e008c04980f7007901a601180a505ba36a42d18093047e01a40c480ab0a023e34076800f01460514029890f042a045c7a7817a801f006c00740ab804601a408280ab023a) (ReplayFast.packedGroup 6 0x16946db838f0b7a085c75e82e90922060202dc621074e034a017c457005e116c028855f00c900be22d802f08ae009411f805b013e1a447c685a300321414263861e80b710cc0574029809200a2017c45b08ae10cc01740599cea027a017c02f015e027a017c051001e140473a802e809b13040248338805b00b40cc40499a22003a023c00f005500d601a8189008e0024010c0210009011e01a8037893a001201ac035077e00ac0c48047001236a40248339005a014c0258037216607ba024c419200d00de01a8037005600b4029818f023a058c8634047805600d4016805300960efc11f8495028635e400f890d04aa16540f781a5023a19d411b833902963d7457a4037832200d41df8037034a19f40c4808d00561504004804b005a014c0a1890d03de01ec08e8854806f00b40298255009500d60258445005a014c3a780371a2e07bc0c480350322023408e82470462050c4244037805a014c02590ed08fe012c24a859503120ff40044035809606fc015402d831200b424c8005089600ac01a8037001648ac22d8f35018900de01a802d09320014015818f077e062401b80419da2002201bc005005611840948421089636a420c90071ade24d48df81a9067212e40a384791d56069201ac02d0932001411d8191077200d41f483be806b1264002819100160a542398092805b012c0c48005093a0024010c47f0101006e0058eb10049002600080090502126401a4009801209341ca82310042283c05683948013027c01c801b087a17ac21d82e700120084159809f00ea02344fc825b02423e04180401b80120084159802d0036089c12384a080370b9c0048037013e0c64192825b218e0c0422f807500f202340a3801a805b00e404f4021872a002400082e7013e09e4302802d063608040468851002a00844158f3906ca01041b580c900b100b60168037823a04ac12d90b3060d00b604f9119028e1264016830706320c9412c825a801300340048035860e027c1ca82e700ce0132006c49900010026029822f000211fc173809f025212641838d150602002412d92170632133418581850129002617383070252000423f84e70a261cac2838090800300241ca8001001a0b9a000c009072a00dc15980470ce200d40008301181a014c8ce825b009208e4052830a809300241ca8035008e00dc1598671051e00240518394808f0124023805280930bf404f800100be0c02023c009072a08d401b82b3006a0014783831a806f00d4000830100120e54002831b013e00dc17e876b102a141c11c8ffe806f00241ca80050636141c11c80350cfa36b201ac0010602027c0028009049a3fe2009c60b098d0006004839500020c2c29984c704720c3c189809f0026096c2758035001a0b9c01b8307088e340417e8585008e012415984510bda402c6c0853b08621224363871f02ae0fd41f985228093001487986a70b3a084c23981a712fe14144c14047872a027c19980b904f243cc9208e40806f00241ca800d05ce0c2c01b80530b020e541858239013e04fc0748d95016a1c74163900b06b63914159403780120e5400682e70b0245bc38e859d034d00d612d82b705ae027c08d811d024a048c173830700a61604292824f06f20b2c68d85290a423872009c009072a0004299830b098e001418d8013006a0b9c095812908ea0c1a01ac09f02c2011c02982b90229004e004839500020c2c04f800d05ce058401a805d026a1604009852b1d2a1c7480582b2806b027c1858533056e0b5c18384471a020bf41be80278b0a05843028e951bce2a0401a80370656042c8a4400180120e54002831b000208240134047813e04bc40b8306804f00241ca802705ce027c12d8aeb00a608d40b0800b008e3af2000c02705ce002c15984510bfe00241ca8005063613ac0528053046a000418c8201008e08ac0748098808f0acc126866d051d00060048395014a014c11a802705ce01c4002831b0092002c18382b3061e0c4c24481011d9a001c000820900b6010402382510b6607aa052c009004e0b9c03880050636012418385ff072a0adc16b809f048e30fc7de80d90166029418c82010155029610080a48167002c056c66d056502ae7668007027a02d4163823103b502968568852813b0d7c17e4049804e0b9c00582b300120e54002831b013e19b4104845b00720124004802705ce0e5404f8053046a027410c828e813b00241ca8053004e0b9c00582b3000a0c6c44c809d05f901c60928123060e014c024d05100f6313a013c009001a0e52004c09f014a002417392350616019c0df83068013009c12d80a5013e01fc024830b0bda01c40298241024602ac04f9161001220bc0bb8af480e30294024830b013e01fc013825b05ae0f5c158830100e23754183407188a217b404f812522b614ea024c09f00fe009c12d82d7015a0ac418080b309d60c1c09290c300e20c6402440b38b022982056c159013d009e052809f246a0c2c056802705cd02b605292350616027c22d90c300ce42fc8df8d911b3a0c1a055d1a5060102961598507000a0c6c05280ab015902c63028ad2815b16741028fa681570324055404d813e013418340ab8566181428380050636029404f82710b3a08140f18099058e08ac75b8e69237e02d415281070e2d029611f8506801b08c40c480050502)) (q (ReplayFast.packedGroup 6 0x6c2048935086e0e7c1d28fe11eaa0a1437082a500e1001e012801122e6001c11f8015801e34446d2802c8023003c00a80110012344401682711da20d2475e8147040a1292012c00f005e34440168425004a003c017842508b600e47c7842300c245cc047801f20cd00be00c8637246a0074019802f044100ce0078423105200640ff82c909663e3c22d80230502207422183371c4601746bc82ed0c560a94853402f801e047491a8637007a00cc017403d9da2007200bc01901890046008800e802b003c688802d002a39d40044015801e005c2b9845f09da24ac00a8281103a2a84324854d0962007c0334017801e344401680171d623e3c00440178096003a00ac60500ae003c13880230502207413e80490916117c36687711d920fec01e800b002e00542c88d7709aa12d480380470a8e002420c84471b52065c1db86bf0dfa2f9c027830d00a1015e007827108be1b3400c80b08093003c2dd8ec8808f003c22f843f0a921b3201ecedf001d006e007803909aa108c31182e11d5d006600780190036058400ec0590011006e8df800e8033202c768800f021e003c00e80190ab207a40ba90bc8033003c01e8053003a006c91a801906a609ec797827109ca33b419f4019803a00f400c801b0eae00f4029801d00ae0ef4262846b0482140c0d08319028e05042c382a28037003c01e805308d6011c1d94019807a00743ab805308d6006c00c83b3076e0dec02483bd0e4e138c42c88a5174611c418280c9012e007c7ca401b801e00742ac81e908be006a00cc00f003a016c00c858680b7007401e8053098a422202bc26904ba19d4088405189be0a2402887a10f32287a028c28914421e9c5284049825e3acc0de83b6805f00bc1bd401d801e00742bf804900fe058409a80e6809300742bf805900ae0022008cd1100210076007801d009201440044059801e0146688804d9cea00b2024c00f00fe05841f1858502620712012ceb100110076007801d009200e40078d11005a0bc4102859d03ba072c17a401d801e009400e80490097002c1bd83b3025600ca00ec00f0502207403f816107c616144dc9199038e007406c4049a0da003a023c03306f5010e7c7800e804b003c7c78025007b48b400740258d1e1a3432f8053101600f4012837a807b0184017893f121e100a017d235050d009600784250776114403481ff20f648c2011ce79001d00760078d1104da0f3c15a401b82ea01dc138805a803305d422f839280233ac4016400f801e006c04f400f801e3b44021400f809a0074007804b005e0044032812b008e026c00c82010c0a00f4011804900160094109867904fe21b46d681cb06d6235a01ec01100ca04ac017804d003a003c025800b004a08e404d80188047011c00880650256003c024802f009a0074025809b0032080441e401180220064023800f0096002c01282390056004c026801d1b5a09341048087005e1814109827f0b3a21b40e58bad045603241b58ff2802300bc007804b007a008c00d809f0c0a099c121919501ea098425180170022074c0c1402f801e012c029805900c6046c00580250e56013400e802f00a2019202cc00f0096002c01280190cf2006c04f805900a5018e029806300ca04b4007804b00160094395804d003a01cc028cfb91f2e0142039c05300c60194096800f0096002c012872b009a007400c808b0772216442787b907c1018e007804b001600940298047005600bc00c80131d62027c02cc01f00b100be007804b009a0074346802b00a2139400580250e5600f40118f2f025e1a442ac802f013e3d9423f8fa91c7e1db421185bb0bf2036426840598032011c007804b00160094758809f084603ca026c05901060134032802b00a21574007804b0016009439190e480b30134032801b1016027a00dc047001e006c025404d809a15ac007804b00160094391812b0b32144400c84e7193e020a026c053025a15ac007804b0016009439185110482452c2718083012e0ec2025c04b246a01ca025c025005a39d4404809e805b012c026802d008e1504768831a809b011c1328059008e01fc778402d806a0664016805323f6012a016c04d063600b4025805f86c63c5a026c02d009603c4026804b008e06fc03d404d805a00ac026806300fa017a031c02d01e2012a02cc035033100ae031803d02de018c01480590055018e0318075229a05b401c84630ef213dc148406382da018a03ac08100f208b403a82db05ca3d3440e8281041e0a342be914d07ca112c1008085165a199c4c08985165a2074140824b201626b42828370810b112c1f2884b1e0d020623f8079045a01d416d82e51e9a2074140820f02ca112c100808121560fb442583710006014c1a1828b12d6144a040c075103a0a042a08f8f05ad01e603a881d00f20b8c1198b2c80f301d47a6914d05b60b9440e8281041e0a3417183e508962cb4100866712c901d625a816d0afa453422f8e1b0a9e15448d3843509ee1dbc03a80391d7a3e3c20b8db700f2000426d8541193a0d543154079a34e45340b6857d1d7a00e422f84171fc616e47a682130dd601d48ab84cf018e3a6c4ac831701522d6a03ac16d0afa15443b7845f22ae0382038c2c106fe014a033c45f09da125483b848f0db2417a024c0890092021202fc1a5006a00a4134405d9cf2) (q (ReplayFast.packedGroup 5 0x16c000804300110016001805b0002002401b800300020014025805700d21e0401c806c800f197c01d8030800300a4016802b000a000c02d80230016111c013804700260b5c00087810b0a001c11c8017002a127c2468531001a01b40188e9d1cda192c00783af05da1f02005c0e90046007c24e91210022108c00584088023127400f80e9002e0054211805d081236dc782804f00a20b7c05a823d1f35002e02e8589002a005c01c806100a200741538d1f1fc1000e0018809001239d40018809001200840164003901200a4001804d0001000e014802b00160044001804900de01141968f168023029c050801503be003600a8017097d000e23f800d002200141188023091a127c01a8f430b0a00a401680e904120064014803300050066014802d0412070c1d7828b049a0162001c019003600940d6802f007a014c001828311d2238c3138625087e23cc6c8833b11cd00f62c2802b048e1d1400581090a621f0201ac029005a002c1f2884b0c2a3c1a008c00d0b0a03a40e08ff3000a00bc001802900210036014802d008e107c1ff4005800a3b44023805b001a00f4015813f00e2011c02d8049008a0152006c0051da2011c73a8034800b00140c48035007e012c00b800d0082002c05e80331e6a002c00a80170312019c032841700d6014c03183b910dd0106002818900b60102006c005041200d2002c4991da20014016800d00b6002c118805f0096100c787805680bf3b44006805f00b5009e013830080e3126444c402780b6004c000830705fa11fc620401380b60c2a003c0070025003e013800e80df001c04e403b800e00ea036c00706f901ae1d1800e80d3001c0c340678592003a018c0070061019656c800e80c7001c17540619d2a003a02ac00700a90176414800e80b7003c003854080b33af400740579de2003a028c99b001d013e785800e8097001c0464049800e01ea023c007072900f6003826e807309e40074033800e084a017c161001d0096035800e803b05ac007401b80da003a00cc06f001d005e22d800e802b00e40074011800e084c607802c800f003c770800f000e004400e833c8023001c140881d00220ecc299800f0016005a008c00f0a66001c00c8d11005a3ac400481ff097209948df8011030217ac11f82050b3a0e948c581dc8023003c00c91bf030248d40fe83ad2266100a003c00f000e0064017821f00160884688823f04e20a0440e8341002a00240e58ebd2072006a003c00f005e001c0058011055e00767c7801c8023003c003811d21860c648634007801e001c01282711a2200b4140881d003227b475e8e750616127400f8423015e) (ReplayFast.packedGroup 0 0x300b6000400480050086001a002c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33999 : (runProg 6 (evenMask 217) (s33999,get4 s33999 0) p33999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h52 h74 h82 h85 h99 h104 h108 h116 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u147 := (R Z3498 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s33999 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1001 18),Z5692,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1752,Z7113,Z1752,Z1752⟩,(R u101 Z2738 101)⟩,⟨⟨Z396,(R Z4801 u8 8),Z396,Z396⟩,⟨Z1201,Z6110,Z1201,Z1201⟩,⟨Z2122,Z7389,Z2122,Z2122⟩,(R u52 Z2876 52)⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5099,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1401 27),Z6530,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z7687,Z2329,Z2329⟩,(R Z3100 u116 116)⟩,⟨⟨Z773,Z5386,Z773,Z773⟩,⟨Z1549,Z6778,Z1549,Z1549⟩,(R u108 Z2474 108),Z3264⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u85 Z1079 85),Z5748,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u52 Z1837 52),(R Z7147 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2784⟩,⟨⟨(R u74 Z492 74),(R Z4855 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1240,Z6166,Z1240,Z1240⟩,⟨Z2160,Z7443,Z2160,Z2160⟩,(R u121 Z2930 121)⟩,⟨⟨Z675,Z5142,Z675,Z675⟩,⟨(R u85 Z1475 85),(R Z6608 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2372,Z7725,Z2372,Z2372⟩,Z3168⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z5440,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u91 Z1586 91),Z6827,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 (R u18 Z2557 18) 52),Z3280⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4539,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u6 Z1115 6),Z5848,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1936 101),Z7297,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2827 u183 183)⟩,⟨⟨(R u91 Z550 91),(R Z4900 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6318 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),Z7480,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z2946⟩,⟨⟨Z713,Z5187,Z713,Z713⟩,⟨Z1507,Z6654,Z1507,Z1507⟩,⟨(R Z2404 u175 175),Z7762,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3197⟩,⟨⟨Z825,Z5490,Z825,Z825⟩,⟨Z1626,(R Z6858 u104 104),Z1626,Z1626⟩,(R u52 Z2649 52),Z3313⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z4773 u8 8),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u85 Z1175 85),Z5970,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),Z7347,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u52 Z2860 52)⟩,⟨⟨(R u108 Z598 108),Z5072,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1381 91),(R Z6463 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),Z7650,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z752,Z5320,Z752,Z752⟩,⟨Z1528,Z6737,Z1528,Z1528⟩,⟨Z2443,Z7836,Z2443,Z2443⟩,Z3220⟩,⟨⟨(R (R u18 (R Z908 u2 2) 18) u146 146),Z5605,(R (R u18 (R Z908 u2 2) 18) u146 146),(R (R u18 (R Z908 u2 2) 18) u146 146)⟩,⟨Z1651,Z7058,Z1651,Z1651⟩,(R u52 Z2665 52),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z1008 52),Z5716,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1762 u97 97),Z7118,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4809 u8 8),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1219,Z6132,Z1219,Z1219⟩,⟨(R u108 Z2144 108),Z7423,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2887⟩,⟨⟨Z648,Z5111,Z648,Z648⟩,⟨(R u91 Z1424 91),(R Z6540 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z7694,Z2345,Z2345⟩,(R u57 Z3123 57)⟩,⟨⟨Z777,Z5402,Z777,Z777⟩,⟨Z1553,(R Z6785 u104 104),Z1553,Z1553⟩,(R u121 Z2516 121),Z3268⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5752,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1859 108),Z7158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2797⟩,⟨⟨(R u74 Z504 74),(R Z4861 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1246,Z6254,Z1246,Z1246⟩,⟨Z2170,Z7450,Z2170,Z2170⟩,(R u121 Z2934 121)⟩,⟨⟨(R u6 Z685 6),Z5147,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1483,(R Z6612 u104 104),Z1483,Z1483⟩,⟨Z2377,Z7732,Z2377,Z2377⟩,Z3175⟩,⟨⟨Z807,Z5447,Z807,Z807⟩,⟨(R u91 Z1596 91),Z6833,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2589 u82 82) u116 116),Z3284⟩⟩,⟨⟨⟨Z173,(R Z4753 u8 8),Z173,Z173⟩,⟨Z1136,Z5853,Z1136,Z1136⟩,⟨Z1958,Z7304,Z1958,Z1958⟩,Z2834⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R Z1330 u10 10),Z6332,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2258 108),Z7487,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z726,Z5191,Z726,Z726⟩,⟨Z1511,Z6663,Z1511,Z1511⟩,⟨Z2424,(R Z7803 u104 104),Z2424,Z2424⟩,Z3201⟩,⟨⟨Z829,Z5495,Z829,Z829⟩,⟨Z1635,Z6869,Z1635,Z1635⟩,(R u52 Z2653 52),Z3337⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),(R Z4778 u8 8),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨Z1180,Z5992,Z1180,Z1180⟩,⟨(R (R Z2032 u38 38) u168 168),Z7357,(R (R Z2032 u38 38) u168 168),(R (R Z2032 u38 38) u168 168)⟩,(R u52 Z2864 52)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z5077,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1387 91),Z6476,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R Z7664 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z757,Z5337,Z757,Z757⟩,⟨Z1533,Z6743,Z1533,Z1533⟩,⟨Z2450,Z7846,Z2450,Z2450⟩,Z3240⟩,⟨⟨(R u27 Z947 27),Z5635,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1655,Z7071,Z1655,Z1655⟩,(R (R u52 Z2672 52) u180 180),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5731,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z7127,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2758⟩,⟨⟨(R u1 Z417 1),(R Z4827 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1225 u8 8) u152 152),(R Z6140 u104 104),(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R u74 Z2150 74),Z7429,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R Z665 u69 69),Z5123,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z6551,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z7707 u104 104),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,(R u121 Z3138 121)⟩,⟨⟨Z783,Z5408,Z783,Z783⟩,⟨(R u27 Z1560 27),Z6791,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2529 121),Z3272⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4007 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 (R u6 Z1107 6) 18),Z5776,(R u18 (R u6 Z1107 6) 18),(R u18 (R u6 Z1107 6) 18)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z7164,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,Z2803⟩,⟨⟨(R u74 Z509 74),(R Z4883 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1250,(R Z6264 u104 104),Z1250,Z1250⟩,⟨(R u108 Z2197 108),(R Z7463 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z698 74),Z5169,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1496,(R Z6620 u104 104),Z1496,Z1496⟩,⟨Z2381,(R Z7746 u104 104),Z2381,Z2381⟩,Z3186⟩,⟨⟨Z814,Z5457,Z814,Z814⟩,⟨Z1610,Z6838,Z1610,Z1610⟩,Z2594,Z3297⟩⟩,⟨⟨⟨Z186,(R Z4759 u8 8),Z186,Z186⟩,⟨Z1155,Z5869,Z1155,Z1155⟩,⟨(R u37 Z1972 37),Z7333,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2843⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4945,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R Z1355 u82 82),Z6342,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2265 108),Z7638,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z734,Z5236,Z734,Z734⟩,⟨Z1515,Z6678,Z1515,Z1515⟩,⟨Z2431,(R Z7809 u104 104),Z2431,Z2431⟩,Z3205⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5508,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1642,Z6875,Z1642,Z1642⟩,(R u52 Z2657 52),Z3433⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4789 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1184,(R Z6000 u104 104),Z1184,Z1184⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),(R Z7371 u104 104),(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,Z2868⟩,⟨⟨Z608,Z5085,Z608,Z608⟩,⟨(R u91 Z1392 91),Z6490,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z7675,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z761,Z5366,Z761,Z761⟩,⟨Z1539,Z6767,Z1539,Z1539⟩,(R Z2461 u44 44),Z3251⟩,⟨⟨(R u91 Z971 91),Z5656,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7077,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2708 37),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3841,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5736,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1818,Z7134,Z1818,Z1818⟩,(R (R Z2776 u38 38) u182 182)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4842 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1234,Z6152,Z1234,Z1234⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7436 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R Z670 u69 69),Z5135,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1447,Z6562,Z1447,Z1447⟩,⟨Z2361,Z7718,Z2361,Z2361⟩,(R u121 Z3150 121)⟩,⟨⟨Z793,Z5427,Z793,Z793⟩,⟨(R u27 Z1571 27),(R Z6821 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2552 52),Z3276⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4239,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u6 Z1111 6),Z5784,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1895 101),Z7171,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2808⟩,⟨⟨(R u27 Z520 27),(R Z4888 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6302,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7474,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z704 74),Z5175,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1503,(R Z6626 u104 104),Z1503,Z1503⟩,⟨Z2392,Z7757,Z2392,Z2392⟩,Z3193⟩,⟨⟨Z820,Z5467,Z820,Z820⟩,⟨Z1620,Z6845,Z1620,Z1620⟩,(R u99 Z2636 99),Z3305⟩⟩,⟨⟨⟨Z191,(R Z4766 u8 8),Z191,Z191⟩,⟨Z1168,Z5958,Z1168,Z1168⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7340,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2855⟩,⟨⟨(R u74 Z592 74),Z5017,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1377 27),Z6452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),(R Z7644 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z742,Z5273,Z742,Z742⟩,⟨(R Z1524 u158 158),Z6702,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2435,(R Z7816 u104 104),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R u18 Z901 18),Z5595,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1647,Z6882,Z1647,Z1647⟩,(R u52 Z2661 52),Z3536⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4796 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z6020,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2100 121),(R Z7376 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u52 Z2872 52)⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R u27 Z1397 27),(R Z6503 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z7680,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3075 u44 44)⟩,⟨⟨Z768,Z5377,Z768,Z768⟩,⟨Z1544,Z6773,Z1544,Z1544⟩,(R u108 Z2467 108),Z3259⟩,⟨⟨(R u91 Z982 91),Z5660,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z7107,Z1726,Z1726⟩,(R u101 Z2729 101),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z5704,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R Z1759 u97 97),Z7115,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z400 u70 70),(R Z4803 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1206,Z6122,Z1206,Z1206⟩,⟨Z2134,Z7390,Z2134,Z2134⟩,(R u52 Z2877 52)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5101,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1402 27),(R Z6537 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2332,(R Z7689 u104 104),Z2332,Z2332⟩,(R u57 Z3106 57)⟩,⟨⟨Z774,Z5397,Z774,Z774⟩,⟨Z1550,Z6781,Z1550,Z1550⟩,Z2477,Z3265⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5749,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z7149 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2792⟩,⟨⟨(R u74 Z496 74),(R Z4856 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1241,Z6234,Z1241,Z1241⟩,⟨(R u74 Z2161 74),(R Z7445 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u6 Z679 6),Z5143,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1476,(R Z6609 u104 104),Z1476,Z1476⟩,⟨Z2373,Z7726,Z2373,Z2373⟩,Z3172⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5441,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u91 Z1590 91),Z6828,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u18 Z2560 18),Z3281⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z4659,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1123 85),Z5849,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1937 101),(R Z7299 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2829 u183 183)⟩,⟨⟨(R u91 Z555 91),(R Z4901 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6319 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),Z7481,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z716 74),Z5188,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1508,Z6655,Z1508,Z1508⟩,⟨(R Z2405 u175 175),Z7766,(R Z2405 u175 175),(R Z2405 u175 175)⟩,Z3198⟩,⟨⟨Z826,Z5491,Z826,Z826⟩,⟨Z1628,(R Z6860 u104 104),Z1628,Z1628⟩,(R u52 Z2650 52),Z3314⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4774 u8 8),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u85 Z1176 85),Z5982,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2016,Z7350,Z2016,Z2016⟩,Z2861⟩,⟨⟨(R u108 Z600 108),Z5073,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1383 91),(R Z6464 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z7651,Z2276,Z2276⟩,(R u121 Z2982 121)⟩,⟨⟨Z753,Z5321,Z753,Z753⟩,⟨Z1529,Z6738,Z1529,Z1529⟩,⟨Z2444,Z7840,Z2444,Z2444⟩,Z3233⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u146 146),Z5606,(R (R u18 (R Z909 u2 2) 18) u146 146),(R (R u18 (R Z909 u2 2) 18) u146 146)⟩,⟨Z1652,(R Z7060 u104 104),Z1652,Z1652⟩,(R u52 Z2666 52),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1021,Z5718,Z1021,Z1021⟩,⟨(R Z1763 u97 97),(R Z7120 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2753⟩,⟨⟨(R Z404 u104 104),(R Z4811 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z6137 u104 104),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u108 Z2145 108),Z7424,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2889⟩,⟨⟨Z654,Z5115,Z654,Z654⟩,⟨(R u91 Z1425 91),Z6546,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z7695,Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨Z778,Z5403,Z778,Z778⟩,⟨(R u27 Z1554 27),Z6787,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2519 121),Z3269⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5770,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z7160,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2800⟩,⟨⟨(R u74 Z506 74),(R Z4864 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1247,(R Z6261 u104 104),Z1247,Z1247⟩,⟨(R Z2193 u44 44),Z7451,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u6 Z686 6),Z5153,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u85 Z1487 85),(R Z6617 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2378,(R Z7742 u104 104),Z2378,Z2378⟩,Z3178⟩,⟨⟨Z808,Z5451,Z808,Z808⟩,⟨(R u91 Z1597 91),Z6834,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2590 u82 82) u116 116),Z3291⟩⟩,⟨⟨⟨Z179,(R Z4755 u8 8),Z179,Z179⟩,⟨(R (R Z1147 u70 70) u82 82),Z5854,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u37 Z1960 37),Z7305,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2837⟩,⟨⟨Z570,Z4914,Z570,Z570⟩,⟨(R u74 Z1345 74),Z6337,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2260 108),Z7633,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z728,Z5192,Z728,Z728⟩,⟨Z1512,Z6666,Z1512,Z1512⟩,⟨Z2427,(R Z7805 u104 104),Z2427,Z2427⟩,Z3202⟩,⟨⟨Z830,Z5496,Z830,Z830⟩,⟨Z1636,Z6871,Z1636,Z1636⟩,(R u52 Z2654 52),Z3339⟩⟩,⟨⟨⟨Z331,(R Z4780 u8 8),Z331,Z331⟩,⟨Z1181,(R Z5997 u104 104),Z1181,Z1181⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z7359,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,(R u52 Z2865 52)⟩,⟨⟨(R u74 Z605 74),Z5081,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1388 91),Z6482,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z7665 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z758,Z5340,Z758,Z758⟩,⟨Z1534,Z6745,Z1534,Z1534⟩,⟨Z2451,Z7847,Z2451,Z2451⟩,Z3245⟩,⟨⟨(R Z959 u147 147),Z5637,(R Z959 u147 147),(R Z959 u147 147)⟩,⟨Z1656,Z7072,Z1656,Z1656⟩,Z2700,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5732,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z7129 u104 104),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2764⟩,⟨⟨(R u1 Z424 1),(R Z4831 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1227 u8 8) u152 152),Z6146,(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨(R u74 Z2152 74),Z7431,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R Z666 u69 69),Z5124,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z6552,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2354 u38 38) u174 174),(R Z7709 u104 104),(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,(R u121 Z3142 121)⟩,⟨⟨Z784,Z5409,Z784,Z784⟩,⟨(R u27 Z1564 27),Z6792,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2537 u97 97),Z3273⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4035 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u18 Z1108 18),Z5779,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1889 101),Z7165,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2804⟩,⟨⟨(R u74 Z510 74),(R Z4885 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1251,Z6282,Z1251,Z1251⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7465 u104 104),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z700,Z5171,Z700,Z700⟩,⟨Z1500,(R Z6622 u104 104),Z1500,Z1500⟩,⟨Z2382,(R Z7747 u104 104),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z817,Z5460,Z817,Z817⟩,⟨Z1614,(R Z6840 u104 104),Z1614,Z1614⟩,(R u52 Z2601 52),Z3298⟩⟩,⟨⟨⟨Z188,(R Z4761 u8 8),Z188,Z188⟩,⟨Z1156,Z5870,Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R Z7335 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2845⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4948,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1363 27),Z6449,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2266 108),Z7640,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z737,Z5261,Z737,Z737⟩,⟨Z1517,Z6679,Z1517,Z1517⟩,⟨Z2432,(R Z7810 u104 104),Z2432,Z2432⟩,Z3206⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5547,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,Z6876,Z1644,Z1644⟩,(R u52 Z2658 52),Z3434⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4792 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1186 85),Z6006,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),(R Z7372 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2869⟩,⟨⟨(R u108 Z609 108),Z5086,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),Z6494,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z7676,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z764,Z5369,Z764,Z764⟩,⟨Z1540,Z6768,Z1540,Z1540⟩,(R u108 Z2462 108),Z3252⟩,⟨⟨(R u91 Z973 91),Z5657,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7079,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2712 37),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3858,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1070 85),Z5737,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u52 Z1830 52),Z7135,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z2777 u38 38) u182 182)⟩,⟨⟨(R u65 Z443 65),(R Z4845 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1235,Z6158,Z1235,Z1235⟩,⟨(R u108 Z2157 108),Z7438,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2915 57)⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨(R Z1468 u21 21),Z6566,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2365,Z7720,Z2365,Z2365⟩,Z3155⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,⟨(R u91 Z1580 91),Z6823,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2553 52),Z3277⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4271,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u18 (R u6 Z1112 6) 18),Z5785,(R u18 (R u6 Z1112 6) 18),(R u18 (R u6 Z1112 6) 18)⟩,⟨(R u101 Z1896 101),Z7172,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2810⟩,⟨⟨(R u27 Z522 27),(R Z4890 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6310,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u99 Z2207 99),Z7476,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2943 121)⟩,⟨⟨Z707,Z5177,Z707,Z707⟩,⟨Z1504,(R Z6627 u104 104),Z1504,Z1504⟩,⟨Z2398,Z7758,Z2398,Z2398⟩,Z3194⟩,⟨⟨Z821,Z5469,Z821,Z821⟩,⟨Z1621,Z6846,Z1621,Z1621⟩,(R u99 Z2639 99),Z3309⟩⟩,⟨⟨⟨Z192,(R Z4768 u8 8),Z192,Z192⟩,⟨(R Z1170 u21 21),Z5960,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7341,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,Z2856⟩,⟨⟨(R u74 Z593 74),Z5043,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1378 91),Z6454,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z7646,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z744,Z5294,Z744,Z744⟩,⟨(R Z1525 u158 158),Z6732,(R Z1525 u158 158),(R Z1525 u158 158)⟩,⟨Z2437,(R Z7817 u104 104),Z2437,Z2437⟩,Z3210⟩,⟨⟨(R (R u18 (R Z904 u2 2) 18) u146 146),Z5596,(R (R u18 (R Z904 u2 2) 18) u146 146),(R (R u18 (R Z904 u2 2) 18) u146 146)⟩,⟨Z1648,Z6883,Z1648,Z1648⟩,(R u52 Z2662 52),Z3538⟩⟩,⟨⟨⟨Z384,(R Z4797 u8 8),Z384,Z384⟩,⟨Z1193,Z6022,Z1193,Z1193⟩,⟨(R u121 Z2102 121),Z7383,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2873⟩,⟨⟨Z621,Z5095,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z6504 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z7681,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3090 108)⟩,⟨⟨Z770,Z5378,Z770,Z770⟩,⟨Z1546,Z6774,Z1546,Z1546⟩,(R u108 Z2468 108),Z3260⟩,⟨⟨Z989,Z5661,Z989,Z989⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z7108,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,(R u101 Z2732 101),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z5710,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R Z1760 u97 97),Z7116,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4806 u8 8),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1208,Z6124,Z1208,Z1208⟩,⟨(R (R Z2140 u10 10) u44 44),Z7391,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u52 Z2878 52)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5104,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u91 Z1421 91),(R Z6538 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z7691,Z2341,Z2341⟩,(R u57 Z3112 57)⟩,⟨⟨Z775,Z5399,Z775,Z775⟩,⟨Z1551,Z6782,Z1551,Z1551⟩,(R u108 Z2480 108),Z3266⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5750,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u99 Z1848 99),(R Z7150 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2794⟩,⟨⟨(R u74 Z497 74),(R Z4857 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1243,Z6236,Z1243,Z1243⟩,⟨(R u74 Z2162 74),Z7447,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u6 Z680 6),Z5144,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u85 Z1481 85),(R Z6610 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2375,Z7730,Z2375,Z2375⟩,Z3173⟩,⟨⟨Z805,Z5442,Z805,Z805⟩,⟨(R u91 Z1591 91),Z6829,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2573,Z3282⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R Z4751 u8 8),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1125 85),Z5850,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1939 101),Z7301,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2830 u183 183)⟩,⟨⟨(R u91 Z557 91),(R Z4902 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6320 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),Z7482,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z721 u70 70),Z5189,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1509,Z6656,Z1509,Z1509⟩,⟨(R Z2406 u175 175),Z7767,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3199⟩,⟨⟨Z827,Z5492,Z827,Z827⟩,⟨Z1629,(R Z6861 u104 104),Z1629,Z1629⟩,(R u52 Z2651 52),Z3315⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4775 u8 8),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u85 Z1177 85),Z5984,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2019,(R Z7354 u104 104),Z2019,Z2019⟩,Z2862⟩,⟨⟨(R u74 Z602 74),Z5074,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1384 91),Z6470,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R Z7661 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2998⟩,⟨⟨Z754,Z5323,Z754,Z754⟩,⟨Z1531,(R Z6740 u104 104),Z1531,Z1531⟩,⟨Z2445,Z7841,Z2445,Z2445⟩,Z3234⟩,⟨⟨(R u27 Z941 27),Z5607,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z7063,Z1653,Z1653⟩,(R u52 Z2667 52),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5724,Z1032,Z1032⟩,⟨(R u99 Z1799 99),Z7123,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2754⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4822 u8 8),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R Z1223 u152 152),(R Z6138 u104 104),(R Z1223 u152 152),(R Z1223 u152 152)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7426 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z2894⟩,⟨⟨Z656,Z5116,Z656,Z656⟩,⟨(R u91 Z1426 91),Z6549,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2350 u38 38) u174 174),Z7696,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,(R u121 Z3136 121)⟩,⟨⟨Z780,Z5404,Z780,Z780⟩,⟨(R u27 Z1558 27),Z6788,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2523 121),Z3270⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5774,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z7161,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2801⟩,⟨⟨(R u74 Z507 74),(R Z4872 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1248,(R Z6262 u104 104),Z1248,Z1248⟩,⟨(R (R Z2194 u35 35) u44 44),Z7452,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z687,Z5161,Z687,Z687⟩,⟨(R u85 Z1488 85),(R Z6618 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2379,(R Z7743 u104 104),Z2379,Z2379⟩,Z3180⟩,⟨⟨Z811,Z5452,Z811,Z811⟩,⟨(R u91 Z1598 91),Z6836,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2591 u82 82) u116 116),Z3294⟩⟩,⟨⟨⟨Z184,(R Z4756 u8 8),Z184,Z184⟩,⟨Z1148,Z5857,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z7306,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2839⟩,⟨⟨Z582,Z4917,Z582,Z582⟩,⟨(R u74 Z1349 74),Z6338,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2261 108),(R Z7635 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z731,Z5216,Z731,Z731⟩,⟨Z1513,Z6668,Z1513,Z1513⟩,⟨Z2429,(R Z7806 u104 104),Z2429,Z2429⟩,Z3203⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z5504,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1640,Z6872,Z1640,Z1640⟩,(R u52 Z2655 52),Z3341⟩⟩,⟨⟨⟨Z334,(R Z4784 u8 8),Z334,Z334⟩,⟨Z1182,(R Z5998 u104 104),Z1182,Z1182⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),Z7360,(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,(R u52 Z2866 52)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5082,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1389 91),Z6484,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z7666 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z759,Z5350,Z759,Z759⟩,⟨Z1536,Z6746,Z1536,Z1536⟩,⟨Z2455,Z7848,Z2455,Z2455⟩,Z3246⟩,⟨⟨(R u91 Z964 91),Z5647,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R Z7074 u104 104),Z1657,Z1657⟩,(R u37 Z2703 37),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5734,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7131,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2768⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4836 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1230,Z6148,Z1230,Z1230⟩,⟨(R u108 Z2154 108),Z7433,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R Z2909 u104 104)⟩,⟨⟨(R Z668 u69 69),Z5127,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1430 91),Z6558,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2355 u38 38) u174 174),(R Z7710 u104 104),(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,(R u121 Z3143 121)⟩,⟨⟨Z787,Z5412,Z787,Z787⟩,⟨(R u27 Z1566 27),Z6818,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2541,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1109 6),Z5780,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1891 101),Z7166,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2805⟩,⟨⟨(R u74 Z511 74),(R Z4886 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1252,Z6286,Z1252,Z1252⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7466 u104 104),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z701,Z5172,Z701,Z701⟩,⟨Z1501,(R Z6624 u104 104),Z1501,Z1501⟩,⟨Z2388,Z7754,Z2388,Z2388⟩,Z3188⟩,⟨⟨Z818,Z5462,Z818,Z818⟩,⟨Z1615,Z6842,Z1615,Z1615⟩,(R Z2620 u35 35),Z3301⟩⟩,⟨⟨⟨Z189,(R Z4764 u8 8),Z189,Z189⟩,⟨Z1157,Z5871,Z1157,Z1157⟩,⟨(R u37 Z1974 37),Z7337,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2850⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4950,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),Z6450,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2267 108),Z7641,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z739,Z5265,Z739,Z739⟩,⟨Z1518,Z6680,Z1518,Z1518⟩,⟨Z2433,(R Z7811 u104 104),Z2433,Z2433⟩,Z3207⟩,⟨⟨(R u18 Z894 18),Z5587,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1645,Z6877,Z1645,Z1645⟩,(R u52 Z2659 52),Z3437⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4793 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1188 85),Z6010,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),(R Z7374 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u52 Z2870 52)⟩,⟨⟨(R u108 Z610 108),Z5089,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,(R Z6501 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z7677,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z765,Z5375,Z765,Z765⟩,⟨Z1542,Z6769,Z1542,Z1542⟩,Z2464,Z3257⟩,⟨⟨(R u91 Z977 91),Z5658,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7080,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2714 37),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1073 85),Z5742,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1831,Z7136,Z1831,Z1831⟩,(R (R Z2778 u38 38) u182 182)⟩,⟨⟨(R u65 Z450 65),(R Z4847 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1237,Z6160,Z1237,Z1237⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7439,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z673 6),Z5139,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R Z1469 u21 21),Z6568,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2369,Z7722,Z2369,Z2369⟩,Z3158⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z5432,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u91 Z1584 91),Z6824,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 (R u18 Z2554 18) 52),Z3278⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4327,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u18 Z1113 18),Z5839,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1901 101),Z7295,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2815⟩,⟨⟨(R u27 Z531 27),(R Z4898 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6312,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2250 108),Z7477,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z709 74),Z5179,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1505,(R Z6628 u104 104),Z1505,Z1505⟩,⟨Z2401,Z7760,Z2401,Z2401⟩,Z3195⟩,⟨⟨Z823,Z5470,Z823,Z823⟩,⟨Z1622,Z6847,Z1622,Z1622⟩,(R Z2642 u116 116),Z3311⟩⟩,⟨⟨⟨Z193,(R Z4769 u8 8),Z193,Z193⟩,⟨Z1173,Z5966,Z1173,Z1173⟩,⟨(R u101 Z1998 101),Z7342,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2858⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5065,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1379 91),(R Z6461 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),Z7647,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z749,Z5297,Z749,Z749⟩,⟨(R Z1526 u158 158),Z6733,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2438,Z7834,Z2438,Z2438⟩,Z3211⟩,⟨⟨(R (R u18 (R Z906 u2 2) 18) u146 146),Z5601,(R (R u18 (R Z906 u2 2) 18) u146 146),(R (R u18 (R Z906 u2 2) 18) u146 146)⟩,⟨Z1649,Z7053,Z1649,Z1649⟩,(R u52 Z2663 52),Z3539⟩⟩,⟨⟨⟨Z385,(R Z4798 u8 8),Z385,Z385⟩,⟨Z1194,Z6024,Z1194,Z1194⟩,⟨(R Z2112 u97 97),Z7385,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2874⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z5096,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u27 Z1399 27),Z6514,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z7685,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z771,Z5379,Z771,Z771⟩,⟨Z1547,Z6776,Z1547,Z1547⟩,Z2471,Z3262⟩,⟨⟨(R u52 Z999 52),Z5662,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z7110 u104 104),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,(R u101 Z2734 101),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z1007 52),Z5713,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1761 u97 97),Z7117,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4807 u8 8),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1210,Z6130,Z1210,Z1210⟩,⟨(R (R Z2141 u10 10) u44 44),Z7396,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z2879⟩,⟨⟨Z647,Z5108,Z647,Z647⟩,⟨(R u91 Z1422 91),(R Z6539 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,Z7692,Z2342,Z2342⟩,(R u57 Z3118 57)⟩,⟨⟨Z776,Z5400,Z776,Z776⟩,⟨Z1552,Z6783,Z1552,Z1552⟩,(R Z2485 u104 104),Z3267⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5751,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z7151 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,Z2795⟩,⟨⟨(R u74 Z503 74),(R Z4858 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1244,Z6246,Z1244,Z1244⟩,⟨(R u74 Z2163 74),Z7448,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2933 121)⟩,⟨⟨Z681,Z5145,Z681,Z681⟩,⟨(R u85 Z1482 85),(R Z6611 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2376,Z7731,Z2376,Z2376⟩,Z3174⟩,⟨⟨Z806,Z5443,Z806,Z806⟩,⟨(R u91 Z1592 91),(R Z6831 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2584,Z3283⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z4752 u8 8),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1130 85),Z5851,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7302,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R Z2831 u183 183)⟩,⟨⟨Z560,Z4906,Z560,Z560⟩,⟨Z1307,Z6330,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z7486,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z724,Z5190,Z724,Z724⟩,⟨Z1510,Z6661,Z1510,Z1510⟩,⟨Z2418,Z7768,Z2418,Z2418⟩,Z3200⟩,⟨⟨Z828,Z5493,Z828,Z828⟩,⟨Z1630,(R Z6862 u104 104),Z1630,Z1630⟩,(R u52 Z2652 52),Z3316⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4777 u8 8),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u85 Z1178 85),Z5990,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2028,Z7356,Z2028,Z2028⟩,Z2863⟩,⟨⟨(R u74 Z603 74),Z5076,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1385 91),Z6474,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R Z7662 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z755,Z5330,Z755,Z755⟩,⟨Z1532,Z6742,Z1532,Z1532⟩,⟨Z2449,Z7842,Z2449,Z2449⟩,Z3239⟩,⟨⟨(R u27 Z945 27),Z5634,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,Z7067,Z1654,Z1654⟩,(R (R u52 Z2669 52) u180 180),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),Z5725,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z7125,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2755⟩,⟨⟨Z406,(R Z4826 u8 8),Z406,Z406⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z6139 u104 104),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨Z2148,Z7428,Z2148,Z2148⟩,Z2900⟩,⟨⟨Z660,Z5120,Z660,Z660⟩,⟨(R u91 Z1427 91),Z6550,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2351 u38 38) u174 174),(R Z7706 u104 104),(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,(R u121 Z3137 121)⟩,⟨⟨Z781,Z5405,Z781,Z781⟩,⟨(R u27 Z1559 27),Z6790,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2525 121),Z3271⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3991 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1106 18),Z5775,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1885 37),Z7162,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2802⟩,⟨⟨(R u74 Z508 74),(R Z4876 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1249,(R Z6263 u104 104),Z1249,Z1249⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z7462 u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z691 6),Z5165,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u85 Z1493 85),(R Z6619 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2380,(R Z7745 u104 104),Z2380,Z2380⟩,Z3181⟩,⟨⟨Z812,Z5453,Z812,Z812⟩,⟨Z1606,Z6837,Z1606,Z1606⟩,(R (R Z2593 u82 82) u116 116),Z3295⟩⟩,⟨⟨⟨Z185,(R Z4757 u8 8),Z185,Z185⟩,⟨Z1154,Z5863,Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z7332,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2841⟩,⟨⟨(R Z586 u10 10),Z4937,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u74 Z1352 74),Z6339,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2263 108),Z7637,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z733,Z5221,Z733,Z733⟩,⟨Z1514,Z6677,Z1514,Z1514⟩,⟨Z2430,(R Z7807 u104 104),Z2430,Z2430⟩,Z3204⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z5505,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1641,Z6873,Z1641,Z1641⟩,(R u52 Z2656 52),Z3432⟩⟩,⟨⟨⟨Z335,(R Z4788 u8 8),Z335,Z335⟩,⟨Z1183,(R Z5999 u104 104),Z1183,Z1183⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z7361,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,Z2867⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5084,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1390 91),Z6486,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z7673,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z760,Z5361,Z760,Z760⟩,⟨Z1538,Z6764,Z1538,Z1538⟩,⟨(R Z2460 u44 44),Z7852,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3247⟩,⟨⟨(R u91 Z967 91),Z5649,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z7076,Z1658,Z1658⟩,(R u37 Z2706 37),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u116 116),Z5735,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7132,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R (R Z2774 u38 38) u182 182)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4838 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1233,Z6150,Z1233,Z1233⟩,⟨(R u108 Z2155 108),Z7434,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z669 u69 69),Z5134,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1446,Z6560,Z1446,Z1446⟩,⟨Z2359,(R Z7711 u104 104),Z2359,Z2359⟩,(R u121 Z3144 121)⟩,⟨⟨Z789,Z5413,Z789,Z789⟩,⟨(R u27 Z1570 27),Z6819,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 (R u18 Z2545 18) 52),Z3275⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,Z5783,Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z7170,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2806⟩,⟨⟨(R u27 Z518 27),(R Z4887 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,Z6288,Z1253,Z1253⟩,⟨(R u108 Z2203 108),(R Z7467 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z703 74),Z5174,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1502,(R Z6625 u104 104),Z1502,Z1502⟩,⟨Z2389,Z7756,Z2389,Z2389⟩,Z3192⟩,⟨⟨Z819,Z5463,Z819,Z819⟩,⟨Z1619,Z6843,Z1619,Z1619⟩,(R u99 Z2632 99),Z3303⟩⟩,⟨⟨⟨Z190,(R Z4765 u8 8),Z190,Z190⟩,⟨Z1158,Z5872,Z1158,Z1158⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7338,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z2853⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5005,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1372 27),Z6451,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2270 108),Z7642,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z740,Z5267,Z740,Z740⟩,⟨(R Z1521 u158 158),Z6682,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2434,(R Z7815 u104 104),Z2434,Z2434⟩,Z3208⟩,⟨⟨(R u18 Z898 18),Z5591,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1646,Z6881,Z1646,Z1646⟩,(R u52 Z2660 52),Z3463⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4795 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1189 85),Z6018,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2096 121),(R Z7375 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u52 Z2871 52)⟩,⟨⟨(R u108 Z611 108),Z5090,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),(R Z6502 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z7679,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3052⟩,⟨⟨Z766,Z5376,Z766,Z766⟩,⟨Z1543,(R Z6771 u104 104),Z1543,Z1543⟩,Z2465,Z3258⟩,⟨⟨(R u91 Z980 91),Z5659,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z7081,Z1712,Z1712⟩,(R Z2722 u21 21),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3861,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1077 85),Z5747,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u52 Z1834 52),(R Z7146 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z2779 u38 38) u182 182)⟩,⟨⟨(R u74 Z486 74),(R Z4852 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1239,Z6162,Z1239,Z1239⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7441,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z674,Z5141,Z674,Z674⟩,⟨(R Z1473 u21 21),(R Z6606 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2371,Z7724,Z2371,Z2371⟩,Z3166⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z5436,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1585 91),Z6826,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 (R u18 Z2556 18) 52),Z3279⟩⟩,⟨⟨⟨Z141,Z4355,Z141,Z141⟩,⟨(R u18 (R u6 Z1114 6) 18),Z5847,(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7296,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2821⟩,⟨⟨(R u91 Z544 91),(R Z4899 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6317 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2251 108),Z7478,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z710 74),Z5180,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1506,Z6653,Z1506,Z1506⟩,⟨(R Z2403 u175 175),Z7761,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3196⟩,⟨⟨Z824,Z5488,Z824,Z824⟩,⟨Z1623,(R Z6857 u104 104),Z1623,Z1623⟩,(R u52 Z2648 52),Z3312⟩⟩,⟨⟨⟨Z300,(R Z4771 u8 8),Z300,Z300⟩,⟨(R Z1174 u21 21),Z5968,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1999 101),(R Z7345 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2859⟩,⟨⟨Z596,Z5066,Z596,Z596⟩,⟨(R u91 Z1380 91),(R Z6462 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),Z7649,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z751,Z5309,Z751,Z751⟩,⟨Z1527,Z6736,Z1527,Z1527⟩,⟨Z2439,Z7835,Z2439,Z2439⟩,Z3219⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u146 146),Z5604,(R (R u18 (R Z907 u2 2) 18) u146 146),(R (R u18 (R Z907 u2 2) 18) u146 146)⟩,⟨Z1650,Z7057,Z1650,Z1650⟩,(R u52 Z2664 52),Z3543⟩⟩,⟨⟨⟨Z387,(R Z4800 u8 8),Z387,Z387⟩,⟨Z1199,Z6026,Z1199,Z1199⟩,⟨Z2117,Z7386,Z2117,Z2117⟩,Z2875⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5098,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1400 27),Z6516,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z7686,Z2325,Z2325⟩,(R u108 Z3097 108)⟩,⟨⟨Z772,Z5384,Z772,Z772⟩,⟨Z1548,Z6777,Z1548,Z1548⟩,(R u108 Z2473 108),Z3263⟩,⟨⟨(R u18 Z1000 18),Z5689,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z7112,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,(R u101 (R u85 Z2736 85) 101),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33999 ok33999)
