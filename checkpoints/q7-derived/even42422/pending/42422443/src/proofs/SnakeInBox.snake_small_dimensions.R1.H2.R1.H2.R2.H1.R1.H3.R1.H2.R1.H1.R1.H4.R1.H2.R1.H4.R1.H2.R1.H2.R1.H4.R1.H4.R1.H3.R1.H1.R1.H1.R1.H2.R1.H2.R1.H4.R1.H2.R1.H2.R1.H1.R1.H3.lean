import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s42436 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 8117450201319434911804) (lf 155655)) (node (lf 8117414157133615939724) (lf 1026927929504596020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825541145) (lf 98415686901772) (lf 3825541145) (lf 3825541145)) (node (lf 8255152219) (lf 6936606350433440595976) (lf 8255152219) (lf 8255152219))) (node (node (lf 1155085) (lf 3178801) (lf 1155085) (lf 1155085)) (node (lf 10773132750418941878306) (lf 864785696119324716) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139100905971885) (lf 1112485874379390988) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 6493920523659648335884) (lf 15369789637) (lf 15369789637))) (node (node (lf 46731190542357) (lf 3178845) (lf 46731190542357) (lf 46731190542357)) (node (lf 1342130966965354530) (lf 864774699392434200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 178127595151426) (lf 936847139119169562) (lf 178127595151426) (lf 178127595151426)) (node (lf 110620845065368920025317422) (lf 8117288049742616723476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416393353) (lf 107215269789760) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912544912) (lf 86868935573534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027423944) (lf 1112497971423395888) (lf 14027423944) (lf 14027423944)) (node (lf 206716307161204) (lf 7231862355198526914592) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 873787397950718084) (lf 3358995) (lf 8781641079862801956934) (lf 873787397950718084)) (node (lf 12819095707) (lf 126457260564582) (lf 12819095707) (lf 12819095707)) (node (lf 67624059232283) (lf 666607519627640840) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057755) (lf 5903651732698609958920) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 10671497351) (lf 3391803) (lf 10671497351) (lf 10671497351)) (node (lf 8412526037914533249156) (lf 954865385248292922) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 990868891822161932) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012121219110) (lf 6493974566855176880140) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 117110136348821) (lf 3539301) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915728511117) (lf 9297915703657241051164) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035937878814244998) (lf 882803943993278496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958563) (lf 7305757411287486660628) (lf 958563) (lf 958563))) (node (node (lf 981871590655615122) (lf 109964250251288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 64325524299813) (lf 954855486422417448) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 891816085010481203) (lf 1744981) (lf 1744981)) (node (lf 17114816699) (lf 7305793446681575456800) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764917767) (lf 3195163) (lf 4764917767) (lf 4764917767)) (node (lf 88521357631633) (lf 702645114417414168) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311931) (lf 1112496869227397128) (lf 68723839311931) (lf 68723839311931)) (node (lf 995415378645057692) (lf 8781370829800298774536) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 11879587985) (lf 3260741) (lf 11879587985) (lf 11879587985)) (node (lf 1384489) (lf 116557897007188) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 846775146168942612) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15436677288) (lf 7305703363693911605260) (lf 15436677288) (lf 15436677288))) (node (node (lf 14429659287) (lf 3539315) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221927) (lf 810733701276532764) (lf 131403519221927) (lf 131403519221927)) (node (lf 647235) (lf 1112519960582537248) (lf 647235) (lf 647235)) (node (lf 2023603) (lf 7231844337501482516506) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 107212853477404) (lf 33537319477269) (lf 33537319477269)) (node (lf 466995) (lf 864785692898099244) (lf 466995) (lf 466995)) (node (lf 117112149942421) (lf 990899676335603763) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549821) (lf 7231970443788607258660) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1188972293469052934) (lf 3260709) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 303139) (lf 85771571626012) (lf 303139) (lf 303139)) (node (lf 95509714816837451367415836) (lf 806225706555179020) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 193520556703776) (lf 7674692286165279014920) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318121808009) (lf 6346436649659320827928) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559201) (lf 806232304564568090) (lf 12953559201) (lf 12953559201)) (node (lf 16980418765) (lf 8117504218126684389388) (lf 16980418765) (lf 16980418765))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11216124826914795126824) (lf 963856090218020892) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712333) (lf 990890335318802468) (lf 1712333) (lf 1712333)) (node (lf 7852433461) (lf 7231970438291049119770) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186381) (lf 107213658980392) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466535) (lf 864790090944610356) (lf 1466535) (lf 1466535)) (node (lf 14430134423) (lf 990906273405468723) (lf 14430134423) (lf 14430134423)) (node (lf 17114816751) (lf 7305757426680649449520) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 548899) (lf 3178761) (lf 8781541995173441486908) (lf 548899)) (node (lf 34636831121435) (lf 878307492936286266) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416622761) (lf 135801497608240) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388745191374874) (lf 8117197971152999383048) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 147337511141389) (lf 3375413) (lf 147337511141389) (lf 147337511141389)) (node (lf 99517413499043) (lf 94567664582700) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 1112492471449255948) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 10182981046451145187346) (lf 3342685) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094042157) (lf 83570400690200) (lf 4094042157) (lf 4094042157)) (node (lf 8412634141899923931268) (lf 1071941381091909658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773485231) (lf 7231862348601457147924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 32437539397651) (lf 13087408224) (lf 32437539397651) (lf 32437539397651)) (node (lf 434227) (lf 7084324435803647606824) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 1112503468981616688) (lf 1728595) (lf 1728595)) (node (lf 8389615723) (lf 8781388857392947822624) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 13221568645) (lf 13221568645)) (node (lf 1564831) (lf 139651400097918) (lf 1564831) (lf 1564831)) (node (lf 94905178124558541550665754) (lf 720650710592782344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 7231817306008113594376) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 95668115996806) (lf 3277117) (lf 95668115996806) (lf 95668115996806)) (node (lf 3154452519) (lf 102264245977146) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 1071933685114978316) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 7674566187574735667212) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230218758660702340) (lf 3506535) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12684992677) (lf 7084324429206577840156) (lf 12684992677) (lf 12684992677)) (node (lf 13490512069) (lf 891800695136108576) (lf 13490512069) (lf 13490512069)) (node (lf 1007699) (lf 7674728321559367811092) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 107212585173016) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 7084333445201925619756) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045637) (lf 936852088599216188) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 7674737335355692335136) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 11208302727) (lf 11208302727)) (node (lf 88521223381137) (lf 954846693550620696) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064438813) (lf 936847137911209992) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616360984732) (lf 7305649318299359805448) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 97316510998665) (lf 3211591) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339370061861) (lf 138548129792120) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806208974138999439392) (lf 891811142442729492) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 8255299691) (lf 7231970430594467725324) (lf 8255299691) (lf 8255299691))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 7084387479601361141788) (lf 16040452263) (lf 16040452263)) (node (lf 876611) (lf 846766893926080548) (lf 876611) (lf 876611)) (node (lf 1728691) (lf 8781370839695903424538) (lf 1728691) (lf 1728691))) (node (node (lf 51131384602653) (lf 1135014318951071772) (lf 51131384602653) (lf 51131384602653)) (node (lf 417831) (lf 94566053838892) (lf 417831) (lf 417831)) (node (lf 16443416773) (lf 1112519962998456388) (lf 16443416773) (lf 16443416773)) (node (lf 16980549853) (lf 8781496945983028166692) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 84122371432581) (lf 3457321) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532131) (lf 86871083253790) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 1112473779751305228) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 7674728314962298044424) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 11342749833) (lf 900814493674995736) (lf 11342749833) (lf 11342749833)) (node (lf 12953460897) (lf 806234503587856410) (lf 12953460897) (lf 12953460897)) (node (lf 138554170441900) (lf 6493947549655459119124) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 97318524526761) (lf 1134992876326813724) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758931085) (lf 1071946879254511652) (lf 13758931085) (lf 13758931085)) (node (lf 16980549813) (lf 7305793443383040573466) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638229) (lf 954870334929666092) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023615) (lf 98964100350004) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 1071971067906097203) (lf 14430150857) (lf 14430150857)) (node (lf 17047716032) (lf 7305793455477668479024) (lf 17047716032) (lf 17047716032))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 7674737355146901635140) (lf 1335429)) (node (lf 105014166282395) (lf 1035935129162006586) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 108863664611398) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 6051198663690790535176) (lf 14832853147) (lf 14832853147))) (node (node (lf 112710479126669) (lf 3506485) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692598437) (lf 95667176210478) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 891811141905858572) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547813) (lf 6051225687487578062860) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009357) (lf 6346436651858344083484) (lf 4094009357) (lf 4094009357)) (node (lf 12027736550504854511682) (lf 806234503990509600) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017663150) (lf 8781388850795878055956) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10404368998033204142098) (lf 13087408248) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482931) (lf 6862999535715749363752) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 1112510066051481648) (lf 6107619411) (lf 6107619411)) (node (lf 8255266875) (lf 7674638256163890004000) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074183301) (lf 3326229) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293663) (lf 1135023667417153620) (lf 53330676293663) (lf 53330676293663)) (node (lf 1126004373065261234) (lf 806234502379896840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839366271999406669852) (lf 8781343808202534502408) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 11678236806) (lf 3408193) (lf 11678236806) (lf 11678236806)) (node (lf 11745435815) (lf 1026926277821235264) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 1112477078823108628) (lf 12819325087) (lf 12819325087)) (node (lf 15504023753) (lf 6936714439023520940044) (lf 15504023753) (lf 15504023753))) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (node (lf 1433647) (lf 774704905868115996) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 936836691409895456) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 8117459186528457113620) (lf 679987) (lf 679987))) (node (node (lf 51129505521691) (lf 878294296783290396) (lf 51129505521691) (lf 51129505521691)) (node (lf 103915996881045) (lf 900818893063749676) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 990895284127760444) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675216444) (lf 8781587015776552484896) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1630343) (lf 3490079) (lf 1630343) (lf 1630343)) (node (lf 7084274890716363292816) (lf 774704907478728732) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 990890333439754248) (lf 35738221977629) (lf 35738221977629)) (node (lf 17047437526) (lf 6936768480020026228744) (lf 17047437526) (lf 17047437526))) (node (node (lf 114910844690577) (lf 3342663) (lf 114910844690577) (lf 114910844690577)) (node (lf 10920724719606218145828) (lf 702645111196188696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691323553) (lf 1112503467102568468) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958123) (lf 8781496932788888633356) (lf 1958123) (lf 1958123))) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688749) (lf 837755300651417628) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794253) (lf 891802890870874148) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 8117306067439661121562) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569869) (lf 878296496611885096) (lf 51131384569869) (lf 51131384569869)) (node (lf 974871) (lf 864786793483468846) (lf 974871) (lf 974871)) (node (lf 121510330671253) (lf 1112503470458011718) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529086) (lf 8781532974780047196196) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 110511187435657) (lf 3195179) (lf 110511187435657) (lf 110511187435657)) (node (lf 29139809902627) (lf 864783497096069160) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021037) (lf 1112477078286237708) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 8117459179931387346952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 12416524425) (lf 783709904489005080) (lf 12416524425) (lf 12416524425)) (node (lf 581699) (lf 846761396367941658) (lf 581699) (lf 581699)) (node (lf 138553767592108) (lf 7674539170375017906196) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 101715631349909) (lf 85771571191836) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524493969) (lf 900814494077648926) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465223) (lf 1112492473865175088) (lf 5436465223) (lf 5436465223)) (node (lf 1135041811574325428) (lf 7674737332057157451802) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 121508719763613) (lf 1035935128356700206) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515577) (lf 954865383637680186) (lf 1515577) (lf 1515577)) (node (lf 14363033800) (lf 1071977664975962163) (lf 14363033800) (lf 14363033800)) (node (lf 2064576) (lf 7674737344151785357360) (lf 2064576) (lf 2064576))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 8781587035567761784900) (lf 1597575)) (node (lf 12819112095) (lf 1135014321366990912) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 806221308240166920) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569883) (lf 7305577260705321746440) (lf 14698569883) (lf 14698569883))) (node (node (lf 918820095555379332) (lf 3424567) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125906229436549) (lf 954862086713409588) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 936825696293617676) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 7305604284502109274124) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 1112485875721568288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 7674638249566820237332) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 87421711769747) (lf 878294296514854936) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 810740299420041256) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 882808885621522483) (lf 14698586323) (lf 14698586323)) (node (lf 16980599003) (lf 7305757417884556427296) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 3473689) (lf 1105927) (lf 1105927)) (node (lf 10625612834976808796184) (lf 1135033563021803622) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1548349) (lf 846751500763291656) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 7231844327605877866504) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 11745419399) (lf 13422952544) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 792714901700608020) (lf 17114325151) (lf 17114325151)) (node (lf 15436906696) (lf 8117306059743079727116) (lf 15436906696) (lf 15436906696))) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 7449468967) (lf 783712105122873372) (lf 7449468967) (lf 7449468967)) (node (lf 13490495625) (lf 1112510064977739808) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 8781641052375011262484) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 878304192388087836) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 891820490371940420) (lf 14295916741) (lf 14295916741)) (node (lf 16980598973) (lf 7305703376888051138596) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 22541666164743) (lf 3326241) (lf 22541666164743) (lf 22541666164743)) (node (lf 864779649745617040) (lf 864776900026302492) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 68723570810925) (lf 1071955126732570632) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652608213150) (lf 8117360100739585015816) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (node (lf 97318121824393) (lf 711652310450946072) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 1071955127537877012) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846282987) (lf 8781532961585907662860) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188937) (lf 3375485) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695672361) (lf 9298023790048298139676) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925339) (lf 936847139790258212) (lf 1925339) (lf 1925339)) (node (lf 8389566549) (lf 7305703371390492999706) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682651) (lf 109964250382376) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515687) (lf 95665565466670) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 1112510067527876678) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 8117504231320823922724) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078370853) (lf 92368641327144) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 1112479277309526028) (lf 139101174472885) (lf 139101174472885)) (node (lf 1603345245797105732) (lf 8781641045777941495816) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 29139004465171) (lf 3473751) (lf 29139004465171) (lf 29139004465171)) (node (lf 7181131811) (lf 9297969744653746339864) (lf 7181131811) (lf 7181131811)) (node (lf 1859779) (lf 1112496870435356698) (lf 1859779) (lf 1859779)) (node (lf 69826572574823) (lf 6936696429023057936404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416393365) (lf 107213927612460) (lf 12416393365) (lf 12416393365)) (node (lf 106114751766673) (lf 810734802398773278) (lf 106114751766673) (lf 106114751766673)) (node (lf 184724396580942) (lf 1112496871911751728) (lf 184724396580942) (lf 184724396580942)) (node (lf 974935) (lf 8781587012478017601562) (lf 974935) (lf 974935))) (node (node (lf 121508719730829) (lf 878307492533633076) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639541) (lf 1135012667535917120) (lf 8120639541) (lf 8120639541)) (node (lf 14362935448) (lf 5682227753418909384712) (lf 14362935448) (lf 14362935448)) (node (lf 3260675) (lf 8781587024572645507120) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 8781532987974186729532) (lf 286727)) (node (lf 8117414155484147122316) (lf 1035935128759353396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8120639529) (lf 135800021213210) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 7231754255613330292744) (lf 6241869851) (lf 6241869851))) (node (node (lf 17985404941) (lf 3211569) (lf 17985404941) (lf 17985404941)) (node (lf 10773348923201055662114) (lf 109962706681900) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139100905971869) (lf 846753699786547212) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 6936642381429482881036) (lf 15369789605) (lf 15369789605))) (node (node (lf 46732801155093) (lf 3195229) (lf 46732801155093) (lf 46732801155093)) (node (lf 1342130966965370914) (lf 8486457120597125791768) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 125908377182341) (lf 1112503467505221658) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332567638062) (lf 8781370836397368541204) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6789122479188201341064) (lf 13423370384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912512144) (lf 86869472444446) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912656949392) (lf 936845484885434416) (lf 114912656949392) (lf 114912656949392)) (node (lf 1693419988264583224) (lf 7305649331493499338784) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 9463472261) (lf 3391763) (lf 8781641085360360095824) (lf 9463472261)) (node (lf 1302683) (lf 13423370352) (lf 1302683) (lf 1302683)) (node (lf 4228341787) (lf 1112470480947937288) (lf 4228341787) (lf 4228341787)) (node (lf 53332555816989) (lf 6051225685288554807304) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 11745239175) (lf 3522875) (lf 11745239175) (lf 11745239175)) (node (lf 8412526040113556504708) (lf 102264245846074) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 1112510063635562508) (lf 8523341871) (lf 8523341871)) (node (lf 16040911075) (lf 6936696424625011425292) (lf 16040911075) (lf 16040911075))) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685025453) (lf 6420241642551826022428) (lf 12685025453) (lf 12685025453)) (node (lf 8486466154191170060422) (lf 1112496870838009888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958547) (lf 7674692292762348781588) (lf 958547) (lf 958547))) (node (node (lf 981886983952629915) (lf 954870333587488792) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337380) (lf 9298113868637915480104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 891816092325429308) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 7674728328156437577760) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3244315) (lf 4765048839) (lf 4765048839)) (node (lf 106113677910173) (lf 774702708455473176) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 891811141637423112) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 6493992579054663139336) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 14027071633) (lf 3293509) (lf 14027071633) (lf 14027071633)) (node (lf 26940786663461) (lf 1135023663994601556) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779568160) (lf 846758101792555028) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15302459560) (lf 7674638245168773726220) (lf 15302459560) (lf 15302459560))) (node (node (lf 14429642899) (lf 3309941) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 8412526031313100505116) (lf 12819243183) (lf 12819243183)) (node (lf 745551) (lf 792723697793630244) (lf 745551) (lf 745551)) (node (lf 2056403) (lf 7305631313796454940698) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521685) (lf 1026927927893983260) (lf 51129505521685) (lf 51129505521685)) (node (lf 516153) (lf 9298023798844391161900) (lf 516153) (lf 516153)) (node (lf 14832804037) (lf 990899682174271556) (lf 14832804037) (lf 14832804037)) (node (lf 2072797) (lf 7305757420083579682852) (lf 2072797) (lf 2072797)))) (node (node (node (lf 145138219417609) (lf 3309861) (lf 145138219417609) (lf 145138219417609)) (node (lf 6644080675) (lf 1134992877669023772) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899516968988) (lf 666609718650896396) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 8117414143935113560072) (lf 6913040483) (lf 6913040483))) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (node (lf 11879653541) (lf 6641584554839210524696) (lf 11879653541) (lf 11879653541)) (node (lf 106115288670369) (lf 720660610760835098) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980418733) (lf 8781587004781436207116) (lf 16980418733) (lf 16980418733))) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11216124835161333678124) (lf 1026906485001322524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432077) (lf 1112510065246175268) (lf 14027432077) (lf 14027432077)) (node (lf 112434676557187076642734132) (lf 7305757414586021543962) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121506572230797) (lf 878300894926897196) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466519) (lf 9298023803242437673012) (lf 1466519) (lf 1466519)) (node (lf 1761479) (lf 990906279244038224) (lf 1761479) (lf 1761479)) (node (lf 17114718399) (lf 7674692308155511570480) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1161964990027153414) (lf 3211529) (lf 8117504244514963456060) (lf 1161964990027153414)) (node (lf 1288047087694594070) (lf 109964250529850) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 12416622745) (lf 98418102820912) (lf 12416622745) (lf 12416622745)) (node (lf 1810651) (lf 8781280757807751200776) (lf 1810651) (lf 1810651))) (node (node (lf 86321394720901) (lf 3391797) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692565667) (lf 94567664648236) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 882803942651101196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876165) (lf 8117234002149041668108) (lf 1876165) (lf 1876165))) (node (node (lf 10182981059645553156114) (lf 3318163) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288702989) (lf 83570937561112) (lf 3288702989) (lf 3288702989)) (node (lf 8412670170696942895236) (lf 1071955127940530202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 7305649324896429572116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673615379) (lf 125357412974692) (lf 32437673615379) (lf 32437673615379)) (node (lf 483379) (lf 900814494748737576) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 990888681219186736) (lf 5839167571) (lf 5839167571)) (node (lf 8389615675) (lf 6936768493214165762080) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 116561319559252) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 806232303356608520) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057693) (lf 7305604282303086018568) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10604380294) (lf 3309885) (lf 10604380294) (lf 10604380294)) (node (lf 6912548903) (lf 102264246042682) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 693635709898276884) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 8117288045344570212364) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611185293) (lf 900814493943431196) (lf 11611185293) (lf 11611185293)) (node (lf 14027399367) (lf 1112497970349654048) (lf 14027399367) (lf 14027399367)) (node (lf 1007667) (lf 8117450179329202356244) (lf 1007667) (lf 1007667))) (node (node (lf 18143888236565) (lf 107212585238552) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447573) (lf 783720900679024684) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 936852084572684348) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727731888189) (lf 8117459193125526880288) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 13355786375) (lf 13355786375)) (node (lf 106113677893785) (lf 83572548173848) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 936823497270362120) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114554583) (lf 7674584199774221926408) (lf 17114554583) (lf 17114554583))) (node (node (lf 97317584773261) (lf 3227975) (lf 97317584773261) (lf 97317584773261)) (node (lf 26940786647049) (lf 6198808653873847435288) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 936830091722645524) (lf 106115691421873) (lf 106115691421873)) (node (lf 909419) (lf 7305757406889440149516) (lf 909419) (lf 909419))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 837755299040804892) (lf 16040583343) (lf 16040583343)) (node (lf 876635) (lf 846775147242684452) (lf 876635) (lf 876635)) (node (lf 9224480056518695862450) (lf 6493992588950267789338) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537050976269) (lf 109964250300446) (lf 33537050976269) (lf 33537050976269)) (node (lf 417815) (lf 7084360467899201519662) (lf 417815) (lf 417815)) (node (lf 14295802005) (lf 936857579513495603) (lf 14295802005) (lf 14295802005)) (node (lf 16980549821) (lf 7305793448880598712356) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 92918464454789) (lf 3506473) (lf 92918464454789) (lf 92918464454789)) (node (lf 15235063971) (lf 774711504548495400) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665309) (lf 720652909616037900) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 8117450172732132589576) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (node (lf 101716705222793) (lf 7822194189957278826520) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 792718200235491354) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128658162942124) (lf 6936669407425293664276) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10805780631) (lf 3473791) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783085) (lf 1144000075715772444) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810637) (lf 846773490995847216) (lf 1810637) (lf 1810637)) (node (lf 16443547861) (lf 7674728324857902694426) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682645) (lf 1026927928967725100) (lf 121506840682645) (lf 121506840682645)) (node (lf 1368215) (lf 1135006070466150452) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 1071971072536854608) (lf 14430150809) (lf 14430150809)) (node (lf 17047716032) (lf 7674728336952530599984) (lf 17047716032) (lf 17047716032))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 8117459212916736180292) (lf 1597573)) (node (lf 10805829787) (lf 1135014320964337722) (lf 10805829787) (lf 10805829787)) (node (lf 864792845361676440) (lf 114361222750288) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259))) (node (node (lf 112711552868493) (lf 3522869) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229469349) (lf 837768496401563700) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 1112497969007476748) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 6493947545257412608012) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538393350181) (lf 6420223628153316507676) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027664488512300269574) (lf 1112479278651703328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139654017630382) (lf 6936768486617095995412) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10404369013426501156891) (lf 138551552508028) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1532083) (lf 7084360464600666636328) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 1071953475719815216) (lf 5839151123) (lf 5839151123)) (node (lf 8255135803) (lf 8117360113933724549152) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 53328528777241) (lf 138551552344160) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 738665113665699848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 6051252706886319079432) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 9731940489) (lf 3440961) (lf 9731940489) (lf 9731940489)) (node (lf 15503532199) (lf 105562780860480) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 738671706172063764) (lf 17114325179) (lf 17114325179)) (node (lf 15504023721) (lf 7231862344203410636812) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838675991) (lf 3457393) (lf 5838675991) (lf 5838675991)) (node (lf 3288719399) (lf 6641611578635998052380) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 1112503467907874848) (lf 14027399365) (lf 14027399365)) (node (lf 111830139851395718072385586) (lf 8781541973183208931348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702859460773) (lf 7822230229749414133804) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 1112510066856788028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436585662906428) (lf 8781641058972081029152) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 13355901063) (lf 13355901063)) (node (lf 725166411895472272) (lf 783712106733486108) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723839311925) (lf 990866692798906376) (lf 68723839311925) (lf 68723839311925)) (node (lf 14631485598) (lf 7231916385199915925512) (lf 14631485598) (lf 14631485598))) (node (node (lf 7674638256168252833928) (lf 3162443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10920724719606218145800) (lf 6198817661073102192664) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575601) (lf 990873288056397844) (lf 12953575601) (lf 12953575601)) (node (lf 1925347) (lf 7305793435686459179020) (lf 1925347) (lf 1925347))) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 9371783744745506291740) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925325) (lf 891811143516471332) (lf 1925325) (lf 1925325)) (node (lf 8121131093) (lf 8781388854094412939290) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397525) (lf 878297596123529256) (lf 88521223397525) (lf 88521223397525)) (node (lf 93696104730989123072213014) (lf 864786794020339758) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206549) (lf 990900775847247923) (lf 134705007206549) (lf 134705007206549)) (node (lf 1720444884832141374) (lf 7674737337554715590692) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 110512261177481) (lf 3244331) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528088969251) (lf 109962438246440) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 738667308125552652) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 3359063) (lf 15944596496403) (lf 15944596496403)) (node (lf 6789194545579406164104) (lf 783709905562746904) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 846775146571595802) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 8117261028144852451348) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 107212853870620) (lf 10805780629) (lf 10805780629)) (node (lf 106114751783057) (lf 774706003769131038) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449747535) (lf 882802288551682096) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 8117459189826991996954) (lf 991351) (lf 991351))) (node (node (lf 103914386137229) (lf 107214061568046) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543157) (lf 102262635233338) (lf 4362543157) (lf 4362543157)) (node (lf 117661972889752) (lf 1071977669606621276) (lf 117661972889752) (lf 117661972889752)) (node (lf 3162371) (lf 8117459201921619902512) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 8781641078763290329156) (lf 1335443)) (node (lf 1319071) (lf 116561655914580) (lf 1319071) (lf 1319071)) (node (lf 67624193466427) (lf 1112466082901360648) (lf 67624193466427) (lf 67624193466427)) (node (lf 16846119067) (lf 7674512142180183867400) (lf 16846119067) (lf 16846119067))) (node (node (lf 918828891648401540) (lf 3473719) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6641602578041397330052) (lf 98965710962740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 1112503466565697548) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3424613) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915728511141) (lf 7822176177757792567324) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007083520135) (lf 846764694902824992) (lf 127007083520135) (lf 127007083520135)) (node (lf 1657386792661942320) (lf 8117360107336654782484) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102815008792731) (lf 878296495538143256) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 7084387486198430908456) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 882808893070671932) (lf 14295916691) (lf 14295916691)) (node (lf 16980598971) (lf 7674692299359418548256) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 1543577607) (lf 1543577607)) (node (lf 10625756950164884652056) (lf 1144040762276560998) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 846775145363636232) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510330736797) (lf 7305631303900850290696) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 10805715081) (lf 3178821) (lf 10805715081) (lf 10805715081)) (node (lf 15503581351) (lf 13422952560) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 806241100255068180) (lf 1581121) (lf 1581121)) (node (lf 15436906664) (lf 8781388846397831544844) (lf 15436906664) (lf 15436906664))) (node (node (lf 10268893331) (lf 3424627) (lf 10268893331) (lf 10268893331)) (node (lf 7449600047) (lf 6862999529118679597084) (lf 7449600047) (lf 7449600047)) (node (lf 1712329) (lf 1071944679626792992) (lf 1712329) (lf 1712329)) (node (lf 2007219) (lf 6051252716781923729434) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 878307490923020316) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002857885867424759956) (lf 7084387488397454164012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 1112497972765573188) (lf 14295916693) (lf 14295916693)) (node (lf 16980599005) (lf 7674638258362913259556) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1188972293469052934) (lf 3178789) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 864779649611399312) (lf 109961632940060) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 68723570810909) (lf 1071931486091722760) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 8781442887394336833544) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (node (lf 11879653543) (lf 8412426949922274918424) (lf 11879653543) (lf 11879653543)) (node (lf 12953559225) (lf 1071938083161489428) (lf 12953559225) (lf 12953559225)) (node (lf 16980467941) (lf 7674737324360576057356) (lf 16980467941) (lf 16980467941))) (node (node (lf 10330320810210796666888) (lf 3391869) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62126769446957) (lf 8412670146501176623132) (lf 62126769446957) (lf 62126769446957)) (node (lf 128657491853506) (lf 936838890433151012) (lf 128657491853506) (lf 128657491853506)) (node (lf 8389566517) (lf 7674638252865355120666) (lf 8389566517) (lf 8389566517))) (node (node (lf 86322065875085) (lf 954870334661230632) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515671) (lf 1135002771931398190) (lf 1515671) (lf 1515671)) (node (lf 1540295949585891350) (lf 1071965574978715718) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2089199) (lf 8781587017975575740452) (lf 2089199) (lf 2089199)))) (node (node (node (lf 7379454317793297612932) (lf 3408175) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528357437477) (lf 1134999474738790440) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557073053) (lf 792710503654096908) (lf 106115557073053) (lf 106115557073053)) (node (lf 1603345245797105700) (lf 5682263784414951669772) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (node (lf 1342104577880981538) (lf 837753100017549336) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 891797393312735258) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 7231844334202947633172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349897) (lf 107214061830190) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751733905) (lf 837756400163045406) (lf 106114751733905) (lf 106114751733905)) (node (lf 184725470322766) (lf 891809487940640816) (lf 184725470322766) (lf 184725470322766)) (node (lf 2089207) (lf 8781641055673546145818) (lf 2089207) (lf 2089207))) (node (node (lf 6936696433977169445004) (lf 109964250480692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362543145) (lf 1144019866924875840) (lf 4362543145) (lf 4362543145)) (node (lf 14228717720) (lf 5903588682303826657288) (lf 14228717720) (lf 14228717720)) (node (lf 3293443) (lf 8781641067768174051376) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 7674737350748855124028) (lf 286739)) (node (lf 8117414157133615890572) (lf 107214464221236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8120639513) (lf 135800423866400) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 7305541231908302716936) (lf 6107586587) (lf 6107586587))) (node (node (lf 17985536013) (lf 3244337) (lf 17985536013) (lf 17985536013)) (node (lf 10773348927599370608674) (lf 954857688666898476) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 139100905906333) (lf 846775145632071692) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789637) (lf 7231790286609372577804) (lf 15369789637) (lf 15369789637))) (node (node (lf 46732801187861) (lf 3244381) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 954846691403137048) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 990876586591281178) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 110621361578709332299202606) (lf 6493992585651732906004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269787) (lf 116561319952468) (lf 1269787) (lf 1269787)) (node (lf 864788446778294416) (lf 6420241649148895789096) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027423888) (lf 936847140595564592) (lf 14027423888) (lf 14027423888)) (node (lf 206716307161144) (lf 7674584212968361459744) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 10000343173) (lf 3490067) (lf 10000343173) (lf 10000343173)) (node (lf 12819095707) (lf 13423370360) (lf 12819095707) (lf 12819095707)) (node (lf 67624193450011) (lf 693629112828510216) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398294557) (lf 6493947543058389352456) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 11745353873) (lf 3178813) (lf 11745353873) (lf 11745353873)) (node (lf 8412526040113757855876) (lf 1026922979286351930) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 1071933684510515212) (lf 8523341855) (lf 8523341855)) (node (lf 15504007367) (lf 7231844329804901122060) (lf 15504007367) (lf 15504007367))) (node (node (lf 7822122132367603810436) (lf 3408231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686285) (lf 6641602571436743295004) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575395639430) (lf 891800691847618592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958515) (lf 8117414150532183326740) (lf 958515) (lf 958515))) (node (node (lf 981886983818403986) (lf 107212585041944) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337364) (lf 92367030583336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 1112497972228702268) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846119099) (lf 8117450185926272122912) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9666409167489918369799) (lf 3277083) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 106113677910169) (lf 837753103238774808) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 1112497968739041288) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 6936714436824497684488) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 14027202705) (lf 3342661) (lf 14027202705) (lf 14027202705)) (node (lf 22542605918217) (lf 9664659552) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779502624) (lf 882803943187972116) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1925227) (lf 8117360102938608271372) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 131404458762415) (lf 810733702350274588) (lf 131404458762415) (lf 131404458762415)) (node (lf 876623) (lf 806241101328810020) (lf 876623) (lf 876623)) (node (lf 1859795) (lf 7674566195271317061658) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 1035935127148740636) (lf 33537319477261) (lf 33537319477261)) (node (lf 466967) (lf 109962706419756) (lf 466967) (lf 466967)) (node (lf 16443482325) (lf 1112510067393658948) (lf 16443482325) (lf 16443482325)) (node (lf 2072765) (lf 7674692301558441803812) (lf 2072765) (lf 2072765)))) (node (node (node (lf 84122371432583) (lf 3375401) (lf 84122371432583) (lf 84122371432583)) (node (lf 319523) (lf 1144000076923781148) (lf 319523) (lf 319523)) (node (lf 106115557187765) (lf 1112470481216372748) (lf 106115557187765) (lf 106115557187765)) (node (lf 7181475939) (lf 8781496930589865377800) (lf 7181475939) (lf 7181475939))) (node (node (lf 10403094675) (lf 3293521) (lf 10403094675) (lf 10403094675)) (node (lf 101716168319113) (lf 756688306724732952) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526449) (lf 1112477079225761818) (lf 12953526449) (lf 12953526449)) (node (lf 16980222125) (lf 8781641047976964751372) (lf 16980222125) (lf 16980222125))) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333678120) (lf 1035913684256079900) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832738501) (lf 1071946878650048548) (lf 14832738501) (lf 14832738501)) (node (lf 16980549861) (lf 7674692296060883664922) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 878307491996762156) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564839) (lf 1135017069340753972) (lf 1564839) (lf 1564839)) (node (lf 1761431) (lf 990906275217506384) (lf 1761431) (lf 1761431)) (node (lf 17114833089) (lf 8117414165925346115632) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 8781587031169715273788) (lf 1106053)) (node (lf 1288063580436160534) (lf 954870335869190202) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 12953526441) (lf 135802302988339) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 5682263782215928414216) (lf 14832853203) (lf 14832853203))) (node (node (lf 95117487743109) (lf 3424565) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229436579) (lf 1135001673762045996) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 1112496869495832588) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876133) (lf 8781316788803793485836) (lf 1876133) (lf 1876133))) (node (node (lf 10182981059645553180693) (lf 3375457) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4094009381) (lf 83570937692184) (lf 4094009381) (lf 4094009381)) (node (lf 8412670172895966150788) (lf 1112519960179884058) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654017663206) (lf 7674584206371291693076) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 50031738707987) (lf 126456924602470) (lf 50031738707987) (lf 50031738707987)) (node (lf 417827) (lf 774711501327269928) (lf 417827) (lf 417827)) (node (lf 6107603027) (lf 990890336124108848) (lf 6107603027) (lf 6107603027)) (node (lf 8523833435) (lf 7231916398394055458848) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749209) (lf 116561319690324) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001394393243) (lf 1112477078017802248) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 7674539163777948139528) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11678122118) (lf 3350935) (lf 11678122118) (lf 11678122118)) (node (lf 6912598055) (lf 1135009370343440442) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 720657307662549012) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 8781370831999322030092) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957885309060) (lf 3309935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992653) (lf 7822194192156302082076) (lf 12684992653) (lf 12684992653)) (node (lf 1646791) (lf 936836688792412192) (lf 1646791) (lf 1646791)) (node (lf 811091) (lf 8781532965983954173972) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 1135014318682636312) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 6862999537914772619308) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1112503469786923068) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065756252) (lf 8781541979780278698016) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1237127) (lf 3408159) (lf 1237127) (lf 1237127)) (node (lf 106113677893777) (lf 1134990678645768216) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570860061) (lf 1112503466297262088) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114554527) (lf 8117306057544056471560) (lf 17114554527) (lf 17114554527))) (node (node (lf 114910844559501) (lf 3260743) (lf 114910844559501) (lf 114910844559501)) (node (lf 31338833158153) (lf 6346382606463792283672) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421857) (lf 936847138716516372) (lf 106115691421857) (lf 106115691421857)) (node (lf 876643) (lf 7674692288364302270476) (lf 876643) (lf 876643))) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 1071961176731410598) (lf 8412553052910864777244) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1486246157188972610) (lf 882803944261713956) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2007157) (lf 7231862351899992031258) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 107212987826206) (lf 51129237020685) (lf 51129237020685)) (node (lf 516135) (lf 810743597954924590) (lf 516135) (lf 516135)) (node (lf 16443416725) (lf 936857586157355078) (lf 16443416725) (lf 16443416725)) (node (lf 16980353213) (lf 7674728330355460833316) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 110510650499205) (lf 3522857) (lf 110510650499205) (lf 110510650499205)) (node (lf 1017911383462019235) (lf 810740301567524904) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021045) (lf 806232303625043980) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789603) (lf 8781532959386884407304) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 12416589993) (lf 774702705234247704) (lf 12416589993) (lf 12416589993)) (node (lf 1597507) (lf 806241100657721370) (lf 1597507) (lf 1597507)) (node (lf 138554170245292) (lf 7231817312605183361044) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 10268893321) (lf 3506559) (lf 10268893321) (lf 10268893321)) (node (lf 97318524526737) (lf 6346436652957855711262) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832738445) (lf 846775148047990832) (lf 14832738445) (lf 14832738445)) (node (lf 16443547829) (lf 8117450182627737239578) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638221) (lf 107213927350316) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023575) (lf 864793389479493690) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 1071971068510322768) (lf 14430052505) (lf 14430052505)) (node (lf 17047716032) (lf 8117450194722365145136) (lf 17047716032) (lf 17047716032))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8781541999571487998020) (lf 1204359)) (node (lf 10805829783) (lf 109964250579008) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 135804450734131) (lf 1531963) (lf 1531963)) (node (lf 2056411) (lf 6936642379230459625480) (lf 2056411) (lf 2056411))) (node (node (lf 112711552966797) (lf 3359031) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499013) (lf 864790094165835828) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592315) (lf 936825693676134412) (lf 4362592315) (lf 4362592315)) (node (lf 16443547845) (lf 6936669403027247153164) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 3539297) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941055082509) (lf 6641584557038233780252) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736546106338197510) (lf 792721498770374688) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 7231916391796985692180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404369013426366930962) (lf 139651064135806) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466531) (lf 900818892795314216) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 1071955129416925232) (lf 6107586579) (lf 6107586579)) (node (lf 17114833147) (lf 8781442900588476366880) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293661) (lf 126456924340326) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126003273486450842) (lf 1112479277041090568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492372788973043740) (lf 6493974564656153624584) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 10805715085) (lf 3506497) (lf 10805715085) (lf 10805715085)) (node (lf 11745419427) (lf 105562780926016) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 806234503185203220) (lf 12819226783) (lf 12819226783)) (node (lf 15503794345) (lf 7305649320498383061004) (lf 15503794345) (lf 15503794345))) (node (node (lf 2080563219) (lf 3482023) (lf 2080563219) (lf 2080563219)) (node (lf 4228259887) (lf 7084333436405832597532) (lf 4228259887) (lf 4228259887)) (node (lf 1646789) (lf 990879885126164512) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 8117504222524730900500) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 878297595318222876) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702322458773) (lf 810742497369554988) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 1071960072789655603) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072827) (lf 6936768495413189017636) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3244321) (lf 13356032135) (lf 13356032135)) (node (lf 864779649745649816) (lf 810733704497758236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221912093) (lf 1112510063367127048) (lf 35738221912093) (lf 35738221912093)) (node (lf 17047437470) (lf 7305703361494888349704) (lf 17047437470) (lf 17047437470))) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575585) (lf 990890334245060628) (lf 12953575585) (lf 12953575585)) (node (lf 2056427) (lf 7674728317161321299980) (lf 2056427) (lf 2056427))) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695688745) (lf 864776896805077020) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794243) (lf 1112497970618089508) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 6936768489915630878746) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223397517) (lf 878300894658461736) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515699) (lf 954858786031042606) (lf 1515699) (lf 1515699)) (node (lf 134704470204565) (lf 990900781685899334) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640382) (lf 8117459195324550135844) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 6198790635083801870468) (lf 3260715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528357404707) (lf 954855489643642920) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138605) (lf 806234502648332300) (lf 106115557138605) (lf 106115557138605)) (node (lf 55531981545509) (lf 8117504215927661133832) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959808045) (lf 783709906099617816) (lf 3959808045) (lf 3959808045)) (node (lf 1630403) (lf 1112492472388780058) (lf 1630403) (lf 1630403)) (node (lf 62129856929895) (lf 6051252713483388846100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 101715094446217) (lf 107212988088350) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 774706005379743774) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731143) (lf 882803945067020336) (lf 7449731143) (lf 7449731143)) (node (lf 1040503) (lf 8781541976481743814682) (lf 1040503) (lf 1040503))) (node (node (lf 121506572181645) (lf 1144021519413788718) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639465) (lf 1135009369001033786) (lf 3825639465) (lf 3825639465)) (node (lf 14363033752) (lf 1112519964609069148) (lf 14363033752) (lf 14363033752)) (node (lf 3195139) (lf 8781541988576371720240) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 8117504250012521594950) (lf 1597587)) (node (lf 12819112095) (lf 13423370336) (lf 12819112095) (lf 12819112095)) (node (lf 4094124059) (lf 666607515064238088) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 8117233999950018412552) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453732493) (lf 3522871) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412526040113757855906) (lf 98965711093812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 990868890009886732) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365639) (lf 8117261023746805940236) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318390243469) (lf 756690505747988508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575462789314) (lf 846775146974248992) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 202317723467824) (lf 8781442893991406600212) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 120407194837147) (lf 878300893584719896) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638464533) (lf 7822257249148155150376) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 882808889044140092) (lf 14430134419) (lf 14430134419)) (node (lf 17114816747) (lf 8117414157129253093408) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 10625756967207516225564) (lf 13087211632) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026797) (lf 1112492471180820488) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 7674566185375712411656) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 11879456905) (lf 3195205) (lf 11879456905) (lf 11879456905)) (node (lf 15503515783) (lf 13422952568) (lf 15503515783) (lf 15503515783)) (node (lf 35738356260913) (lf 1112485874916261908) (lf 35738356260913) (lf 35738356260913)) (node (lf 126459139653800) (lf 6936768482219049484300) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10671562903) (lf 3473779) (lf 10671562903) (lf 10671562903)) (node (lf 11142328850567662002214) (lf 900818891990007836) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027399305) (lf 1071955128343183392) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 6493974574551758274586) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569883) (lf 109964250284060) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002839869819446395028) (lf 837764095133827116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330785989) (lf 936856486645727300) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598973) (lf 8117360116132747804708) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 145137145552902) (lf 3195173) (lf 145137145552902) (lf 145137145552902)) (node (lf 1335331) (lf 954848892573876252) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 1112519958971924488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556802128) (lf 7231970428395444469768) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 11342766217) (lf 711652312061558808) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 1112519959777230868) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772459181) (lf 8117459182130410602508) (lf 15772459181) (lf 15772459181))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446953) (lf 954848890963263516) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 1112503468176310308) (lf 14027432133) (lf 14027432133)) (node (lf 7852564565) (lf 8117360110635189665818) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386186389) (lf 963877533915988008) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023609) (lf 7084387492795500675124) (lf 2023609) (lf 2023609)) (node (lf 1761491) (lf 1071965570952183878) (lf 1761491) (lf 1761491)) (node (lf 17114718399) (lf 8781641061171104284708) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 7379454317793767399558) (lf 3440943) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528894308389) (lf 810742500590780460) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 806241099718197260) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345245796859940) (lf 5903624713299868942348) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 46732801122323) (lf 3539287) (lf 46732801122323) (lf 46732801122323)) (node (lf 1342130966160048162) (lf 9297996766251510611992) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1459221260487139394) (lf 891811142845382682) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826572574767) (lf 7305631310497920057364) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805780617) (lf 107214464483380) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544936) (lf 864777997927317534) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271053890756686) (lf 891811144321777712) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023655) (lf 6493992592248802672672) (lf 2023655) (lf 2023655))) (node (node (lf 8117288054694580748428) (lf 954870335466537012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543129) (lf 13422755936) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7305793462074738245692) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548883) (lf 3424519) (lf 8117459208518689669180) (lf 548883)) (node (lf 1302559) (lf 107214464286772) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 135800692301860) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 7674476113383164837896) (lf 8255135771) (lf 8255135771))) (node (node (lf 147337511141389) (lf 3309873) (lf 147337511141389) (lf 147337511141389)) (node (lf 99517145063587) (lf 94567664451628) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 846753703746043916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789605) (lf 7305577262904345001996) (lf 15369789605) (lf 15369789605))) (node (node (lf 10182836931263069331474) (lf 3277149) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703013) (lf 9371900836136794882072) (lf 3288703013) (lf 3288703013)) (node (lf 7822338331541218279556) (lf 990890334647713818) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773485287) (lf 6936714443421567451156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 32437673631771) (lf 117660831580246) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 6862963506918730334248) (lf 1466419) (lf 1466419)) (node (lf 14027391120) (lf 936845487502917680) (lf 14027391120) (lf 14027391120)) (node (lf 8523849851) (lf 8117306070738196004896) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 11074084997) (lf 11074084997)) (node (lf 1302679) (lf 138551888470140) (lf 1302679) (lf 1302679)) (node (lf 8254873627) (lf 806229004821676040) (lf 8254873627) (lf 8254873627)) (node (lf 68725987057749) (lf 6936669400828223897608) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11745353863) (lf 3195197) (lf 11745353863) (lf 11745353863)) (node (lf 2751782947) (lf 1035930178541109306) (lf 2751782947) (lf 2751782947)) (node (lf 12953575611) (lf 1071955127001006092) (lf 12953575611) (lf 12953575611)) (node (lf 15504007335) (lf 7305631306099873546252) (lf 15504007335) (lf 15504007335))) (node (node (lf 7822230220957885309074) (lf 3424615) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915460010125) (lf 6862963500321660567580) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 891811143248035872) (lf 13490512069) (lf 13490512069)) (node (lf 1007715) (lf 7305793440084505690132) (lf 1007715) (lf 1007715))) (node (node (lf 981886983952621714) (lf 1026927927625547800) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93091568007182266614972436) (lf 1134999473396383784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 46734814781461) (lf 936852081955274803) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034554964132026) (lf 8781532972581023940640) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122439) (lf 3293467) (lf 1122439) (lf 1122439)) (node (lf 106113677910161) (lf 109961364504600) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860085) (lf 936823494652878856) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 7231862342004387381256) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 88520417976457) (lf 3162439) (lf 88520417976457) (lf 88520417976457)) (node (lf 26940786663433) (lf 138548129792096) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238511067168) (lf 1112496870032703508) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449960547) (lf 8781442889593360089100) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 16040468655) (lf 810733702887145500) (lf 16040468655) (lf 16040468655)) (node (lf 745539) (lf 792723702357032996) (lf 745539) (lf 745539)) (node (lf 1859763) (lf 8117288053041151606810) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521677) (lf 107212853674012) (lf 51129505521677) (lf 51129505521677)) (node (lf 516147) (lf 1026915279752134700) (lf 516147) (lf 516147)) (node (lf 14832803989) (lf 1071964475467087940) (lf 14832803989) (lf 14832803989)) (node (lf 16980353213) (lf 8117414159328276348964) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 110510650499207) (lf 3408169) (lf 110510650499207) (lf 110510650499207)) (node (lf 811043) (lf 756691608480841758) (lf 811043) (lf 811043)) (node (lf 106115557187757) (lf 806229005090111500) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778806307) (lf 7305793433487435923464) (lf 6778806307) (lf 6778806307))) (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (node (lf 12416524453) (lf 6641602569237720039448) (lf 12416524453) (lf 12416524453)) (node (lf 12953526433) (lf 738675004706947098) (lf 12953526433) (lf 12953526433)) (node (lf 138554170441932) (lf 5903651739295679725588) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333661736) (lf 85769960947740) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679557) (lf 1071955128611618852) (lf 1679557) (lf 1679557)) (node (lf 16980549845) (lf 8117414153830718210074) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223348365) (lf 109964250415148) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564823) (lf 954862083492184116) (lf 1564823) (lf 1564823)) (node (lf 14430134423) (lf 1112510068198965328) (lf 14430134423) (lf 14430134423)) (node (lf 2081020) (lf 8781496952580097933360) (lf 2081020) (lf 2081020))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 8781641074365243818044) (lf 1204357)) (node (lf 10805829787) (lf 107214866743354) (lf 10805829787) (lf 10805829787)) (node (lf 12953526425) (lf 107764152983620) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 5903624711100845686792) (lf 16846135515) (lf 16846135515))) (node (node (lf 95118293082253) (lf 3473717) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413531813) (lf 864786795630952494) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 891789696731340812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443547845) (lf 5903651734897633214476) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020201997) (lf 711654511084814364) (lf 3020201997) (lf 3020201997)) (node (lf 1630279) (lf 738678303241830432) (lf 1630279) (lf 1630279)) (node (lf 131407344877742) (lf 8117306064141126238228) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10404224882845128286226) (lf 13087408240) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417811) (lf 783718701655769128) (lf 417811) (lf 417811)) (node (lf 5704933395) (lf 990888683031461936) (lf 5704933395) (lf 5704933395)) (node (lf 8523833403) (lf 7305703374689027883040) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221601413) (lf 3293461) (lf 13221601413) (lf 13221601413)) (node (lf 53328528793625) (lf 116561319755860) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221082) (lf 738665109102297096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492374438441861204) (lf 8117261021547782684680) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 11678236816) (lf 3375425) (lf 11678236816) (lf 11678236816)) (node (lf 11342766243) (lf 105562780729408) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 806232304161914900) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 6493992581253686394892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1677910035) (lf 3375473) (lf 1677910035) (lf 1677910035)) (node (lf 846773498580074636) (lf 774704904257503260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512009) (lf 936847139521822752) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 7674737328758622568468) (lf 811059) (lf 811059))) (node (node (lf 33537319477275) (lf 878288799225069596) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 990895278289027123) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1711436586065756220) (lf 8117504229121800667168) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1368199) (lf 3440927) (lf 1368199) (lf 1368199)) (node (lf 106113677861009) (lf 756690508969213980) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 990866690986631176) (lf 35738221977645) (lf 35738221977645)) (node (lf 17114521759) (lf 8781388844198808289288) (lf 17114521759) (lf 17114521759))) (node (node (lf 97317584773257) (lf 3293511) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339370061833) (lf 6641530511643681980440) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575613) (lf 936830094340128788) (lf 12953575613) (lf 12953575613)) (node (lf 1007723) (lf 8117414146134136815628) (lf 1007723) (lf 1007723))) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 837755300114546716) (lf 1450033) (lf 1450033)) (node (lf 1679555) (lf 1112496871106445348) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 7674584209669826576410) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569877) (lf 774711499381112872) (lf 51131384569877) (lf 51131384569877)) (node (lf 516119) (lf 837765195719196718) (lf 516119) (lf 516119)) (node (lf 134705007206597) (lf 936857582130823238) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 8117450188125295378468) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001391241) (lf 3162411) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351717) (lf 837761899331797032) (lf 1351717) (lf 1351717)) (node (lf 103916399599773) (lf 720652914179440652) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653513) (lf 9297933715856727310360) (lf 11879653513) (lf 11879653513)) (node (lf 565315) (lf 1112485875318915098) (lf 565315) (lf 565315)) (node (lf 1135035764260307116) (lf 7305604288900155785236) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 88520954912905) (lf 107212585435160) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 7822176178857304195102) (lf 106114751783081) (lf 106114751783081)) (node (lf 1679501) (lf 846773494955343920) (lf 1679501) (lf 1679501)) (node (lf 16443416757) (lf 8781532969282489057306) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506840682637) (lf 109964250431534) (lf 121506840682637) (lf 121506840682637)) (node (lf 9076653869361316282518) (lf 9298023806540972556346) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295834777) (lf 1112519963803762768) (lf 14295834777) (lf 14295834777)) (node (lf 2080960) (lf 8781532981377116962864) (lf 2080960) (lf 2080960))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 8117504248913009967172) (lf 1335431)) (node (lf 10805829783) (lf 107215269396544) (lf 10805829783) (lf 10805829783)) (node (lf 4228358203) (lf 135805658841139) (lf 4228358203) (lf 4228358203)) (node (lf 1794203) (lf 7231790284410349322248) (lf 1794203) (lf 1794203))) (node (node (lf 774704907479523460) (lf 3408183) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229502117) (lf 109963243552820) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 936847138179645452) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 7231817308207136849932) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538393350157) (lf 6862945485923151052828) (lf 33538393350157) (lf 33538393350157)) (node (lf 12027736550504384708614) (lf 806241101060374560) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 202317723713616) (lf 7305703368091958116372) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10404369013426501148690) (lf 878287699444989976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466515) (lf 7822230227550390878248) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 1112519961656279088) (lf 14430150867) (lf 14430150867)) (node (lf 16980599019) (lf 7231970441589584003104) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293657) (lf 126456924405862) (lf 53330676293657) (lf 53330676293657)) (node (lf 1126004372998078618) (lf 806241099449761800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441811996) (lf 6936696422425988169736) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 11879456909) (lf 3522881) (lf 11879456909) (lf 11879456909)) (node (lf 15503515811) (lf 1135012668878323776) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 1112479277846396948) (lf 17114325167) (lf 17114325167)) (node (lf 15369576617) (lf 7674584201973245181964) (lf 15369576617) (lf 15369576617))) (node (node (lf 5838659603) (lf 3359091) (lf 5838659603) (lf 5838659603)) (node (lf 7449485359) (lf 783712104586002460) (lf 7449485359) (lf 7449485359)) (node (lf 13490495625) (lf 990890335050367008) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 8781587009179482718228) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069845) (lf 878300893853155356) (lf 51129237069845) (lf 51129237069845)) (node (lf 6936804533563976614036) (lf 810742498443296812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804051) (lf 1071960077420576828) (lf 14832804051) (lf 14832804051)) (node (lf 16980599005) (lf 7231916400593078714404) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 864779649745649808) (lf 837755302262030364) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 33538661785629) (lf 1071931485487259656) (lf 33538661785629) (lf 33538661785629)) (node (lf 17047404702) (lf 7674638242969750470664) (lf 17047404702) (lf 17047404702))) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (node (lf 11342766245) (lf 7084261376612771282968) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171377) (lf 1071938082557026324) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040943843) (lf 8117450174931155845132) (lf 16040943843) (lf 16040943843))) (node (node (lf 31337759285257) (lf 3219847) (lf 31337759285257) (lf 31337759285257)) (node (lf 62126769446959) (lf 864776897878818844) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925315) (lf 936838887815667748) (lf 1925315) (lf 1925315)) (node (lf 8389566565) (lf 7231916395095520575514) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638235) (lf 878304193193394216) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564857) (lf 95665028595758) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 990900777659367494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816751) (lf 8781541981979301953572) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528894275619) (lf 92368641196072) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138589) (lf 738667312688955404) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328208785445) (lf 8781587002582412951560) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (node (lf 7181017123) (lf 6862999526919656341528) (lf 7181017123) (lf 7181017123)) (node (lf 1728707) (lf 882803943590625306) (lf 1728707) (lf 1728707)) (node (lf 62129856929839) (lf 6493974571253223391252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268876937) (lf 107213659177000) (lf 10268876937) (lf 10268876937)) (node (lf 97318390276241) (lf 6862999530218191224862) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 882802291974373424) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 8117504225823265783834) (lf 974951) (lf 974951))) (node (node (lf 121508719730837) (lf 878304193998700596) (lf 121508719730837) (lf 121508719730837)) (node (lf 3825639449) (lf 105561170116672) (lf 3825639449) (lf 3825639449)) (node (lf 117661972889752) (lf 5460866824533992112136) (lf 117661972889752) (lf 117661972889752)) (node (lf 3227907) (lf 8117504237917893689392) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597603) (lf 3326221) (lf 8781587036667273412678) (lf 1597603)) (node (lf 10671579287) (lf 125357748936804) (lf 10671579287) (lf 10671579287)) (node (lf 8254890043) (lf 806225706286743560) (lf 8254890043) (lf 8254890043)) (node (lf 53332555817045) (lf 8781316786604770230280) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 918828892453707908) (lf 3359035) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412490009117514285188) (lf 864793392700719162) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 990890333708189708) (lf 8523341883) (lf 8523341883)) (node (lf 61029808136231) (lf 6051252709085342334988) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626117) (lf 3506533) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686309) (lf 756690507358601244) (lf 11879686309) (lf 11879686309)) (node (lf 963880284776317062) (lf 1112492472791433248) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1007733) (lf 7231970434992514236436) (lf 1007733) (lf 1007733))) (node (node (lf 837756402579759250) (lf 878304192119652376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 864783495485456424) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 1112496872717058108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816731) (lf 8781496943784004911136) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4764803079) (lf 3162395) (lf 4764803079) (lf 4764803079)) (node (lf 10625756967207516209176) (lf 139651063988336) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026781) (lf 882803942382665736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703500) (lf 8117288043145546956808) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 14026940553) (lf 3227973) (lf 14026940553) (lf 14026940553)) (node (lf 8486285992611741450374) (lf 138551888052348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 846758097833058324) (lf 35738221944865) (lf 35738221944865)) (node (lf 126459139653800) (lf 7231916387398939181068) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10268893319) (lf 3506547) (lf 10268893319) (lf 10268893319)) (node (lf 11879702695) (lf 7822230220953321111580) (lf 11879702695) (lf 11879702695)) (node (lf 1646729) (lf 1071944680231256096) (lf 1646729) (lf 1646729)) (node (lf 2023635) (lf 6936696432321592819738) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 954870333855924252) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 9297996777246626889772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785941) (lf 1112503470323793988) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072821) (lf 8781442902787499622436) (lf 2072821) (lf 2072821)))) (node (node (node (lf 145138219294726) (lf 3227941) (lf 145138219294726) (lf 145138219294726)) (node (lf 2617548835) (lf 85771571429404) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919622172) (lf 666609714087493644) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 193520556802080) (lf 7305757404690416893960) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (node (lf 101716705222821) (lf 9297870665461944008728) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559217) (lf 720660606197432346) (lf 12953559217) (lf 12953559217)) (node (lf 16980467885) (lf 8781541968785162420236) (lf 16980467885) (lf 16980467885))) (node (node (lf 10330428896601853558792) (lf 3441021) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11215908654132681343016) (lf 9371900838335818137628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832771277) (lf 990882084149420068) (lf 14832771277) (lf 14832771277)) (node (lf 7852564533) (lf 8781442897289941483546) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572230805) (lf 1026927928699289640) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564851) (lf 837768493180338228) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 1112519963132674118) (lf 14430134471) (lf 14430134471)) (node (lf 2089151) (lf 7231970450385677025328) (lf 2089151) (lf 2089151)))) (node (node (node (lf 7379454317793767399556) (lf 3457327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528894341157) (lf 837764098355052588) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 792710508217499660) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195))) (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (node (lf 1342130966965370924) (lf 864774697781821464) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 178126521409602) (lf 936833390257528858) (lf 178126521409602) (lf 178126521409602)) (node (lf 69826438291503) (lf 7674566191972782178324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416458905) (lf 107214867136570) (lf 12416458905) (lf 12416458905)) (node (lf 797232803100295312) (lf 954849990474891294) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 184725470445649) (lf 891809491229130800) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023639) (lf 6936714450018637217824) (lf 2023639) (lf 2023639))) (node (node (lf 8117414157133615939732) (lf 107214464090164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8120705081) (lf 8053981280) (lf 8120705081) (lf 8120705081)) (node (lf 6241869907) (lf 6493884492663606050824) (lf 6241869907) (lf 6241869907)) (node (lf 3326211) (lf 7674728343549600366652) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p42436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc01a850892570e4c81b4907920e24ac46051c98c1619028e3c1a1238b005405551c3841e450a8c9c53d0b0d21be8c9886ea383030c89685510b0946fe02391bd804a01d23eec7dd06961c428ddd19f030546e68dc81c5035e072474e51b9a37207440de8e8ea3733aac0dc8f4688670e4c21951b7897e0d8a872c60b21c9249e4a68926a36b12ec8b8493992721cca8d9c195000a0c028d8c41d1c5946be00b829e90a3244c42851ad8c2e44aa8aec1af22b946ae0d781c11de146a600c855aa34f240c47051a58b42191a8d1c7a9231520a64ab8828a34314ec2c3519d8aba46728cfc3e709d546762998580a337042c8ccc9451055465e06c8194a32b252c487483f907e464e4aa88baa323243c47bc94d11ed463e158834ca31b17a43294431872610c28c5c7db0fcd462602380b30159461e3058644a30b011c01180b300f1460e308864490b322b442c51818db21b5c3a5517f897e08f28bec40709d545ee27980290a6e14228bcc2a1075a0fba8bbc0d9020d45d60a58124a2e71f8c32a49bb8fb61c424d7c9af048e26ea8b8c7db0fdd45be3cd8430a2db156c8b5c4f90e95229e4ab88a6a2d3103c275516788be21bc4aa88a4a2cb449c12c516386620bf28b0c55f21a9457e2d08634915324ac454515d883a117a40fc8ad103d456e2e18640a2b3182c2b6915783ea439242bc92b10ad455643789551101240e4ab8902a2a710ec0ca513b816a44ec8a8c00d0155453e057914d8162011c069514b8c1644aa8a4c60b0ca9451e02380b3015545162798569005e1a4c284514381ca422a8a0c047017602aa89fc0e5227b185c0d0513b8ada02d40f78098a273154489bc77f0ef6194289ac1b321dd44ce19882fea263049423b8128a25f06b488880d921d121164958844a0eb171c0fb8642826b064c0ca813520ea0832896c21b22571f6c32a47c1805201ea3dcc7b90f821d2a894c2bb0699449e26a84e707dd44961cb83950041448e1658280a243443c058511f883a29fa443c90b110d447610d8652a237239c48485790a8618c288cc00f222f15bc04f511585e205d403d5113806615942e88506a22306fc041510f842a08641f7510d85564092885c65b0afd44262ac8652a20f039401051058722045c20583ba885f0e4c217510384c240f2880cea103763e4a87fc6730dcd237646e854ca1fb22f447050fb810a43e62bc90f7903e22b4473442f896210ba87ac0851032017c406c9451019431e2d0863e92c7431c4b144298716061c21450f3871610a2878c96512c543be06c8190a1db438404248bd92ae22f2875c5c30a0d43a60c890e7a07e2052871d0e3010543962e38640a1c713fc870c81f115a231245bc8b71172258286fc17700ed22364a6888ca1bb040c1d2489f92ca227a3c2c7730f09436e236908887731d94206839108f20a4c1dc50d98cfe1d2a859d0b30749435e24286eaa1ab14ec2c050d382fa01da85ac3890eaa42d2868c5e30ca5433e2db874aa16b1dcc1fc90b4a19b05cc091504b85a20f4c8258864a0eb0f4c83a884e9127073c74e48039006224a1d2c389074923ae4ae88eaa19742f40af483b872211e42038769077520063b9883b100225443c150c9861e3cea863c965128d42ee20187732175431685c82d290d324d443450c387261e8421b50c19166252e4a6894aa17f177432950bda14225421dfc391077d24de1c98936a1770b4c3c190b990d224d44a750b78722101c1dd50b58f060e8c859c88b129142c62e3812aa15f06dc74750ad9dd606ec79250ab900622da41bc94d106d24de253842e900b201449b8732a15320d4445c95d11152256402889507a5248e4b28922926724d449950a7838e3b9a852c7950e950ef63b683bca14706ec0d68f00a143200441d509f87261dec3d0874aa13b0e441dc43bd87220ef284dc17700f5426629f8078a12f248c4b28832a12b09ec16850939246259443248f392ca23ca848c17303d6096a847d08d02110afe13482bea11b2304416c92b1059422e30881a0876f0e441db4b9396322e4c2228b9aa1130e4c3cd8434a10f0e4c2175085805e0262841c1e7210300ac04c507f89ca134c1f7507d8bc6147a83dc32b0ade00b404d48bf928a22fa83cc56d005607d404c5033805e40ca83bc33d07a621f483ac94d1131148627a8520a0e700bc2b4809aa0e30c7404d487f8eea128c3ea833d12d624d443f506f862a02141b0906d902e255c441506b815602b403c8077028e12d481cc4112071419e833906992aa21ba833c4ef102a22ec27f85a1011206a432350659036418e495890690ef0adc15a870e8ffb1ff443b50618da2156a82fc4ef0a020a1482ec8c310c7242c431505b8c261d2a82cc7c90e9521c64ab8870a0af185c2ad503da07a021282ac2cb20a700fc02f50518d960cdc17e504f8bb61ccc47a904d92ba24e2463c955118d412e4b28894a0930b8403c504782a608ea822c86f12aa2052821c2e900f141062a282fca07f255441f503d850640ee40c885f928a217a1e7c3c5079e130a488c913122104562c585da821f043c08a8020a0731df415983eea06f12cc3d08432a06b1d7481550338ad21422818c4990462131a817c77b0e1640b615d86aea057198c33d4249811e0924102502985da0b6c1f7502787e610ec26050258cc61a823c0c7730f01) (q (ReplayFast.packedGroup 6 0x443c05580af009a0d0c1f7528f81820e141bf84d10486138c19f928d815601341f7528b8b961432944c7a90c694a1e01a85670d3249c629a850885c30c14170856f24e2008c063809aa4e349c47305285918220b40855271a4e23f1417081e71e4607547b280d903de402c182830704c23f8c06590731ffe16ac93e921120094a0e422854ca50319cc375527d89de00fc3ff88c509fd49c61709263816a41ea930d00d222b1b4437542e19d9a498488a9263004e02ec02382e102fa01d2930d2611d994456766911524c5047e0d48083103222fc406803f00be13fc34682c10b560a7414f811f1e45445618280c1222a25741a382430701445680680c11cc249f47ff83051b5236b43659281201644548028051128202b41218219042a0cfc1f782df070944562ba803f222a232428a869b24e1445627788bd113213fc30185ab22294a06060830503d649fe2b582e30d1a1bc41c2829d0f9242da93ececd24c20c1401a85670d3214346d48dad24f7496c93cc6d50da649de2dc85c90e9549d63018194a4e71aa4938c2e324df1a3435d526d918a49ae40f8082a4d3144c27f88c71175499e829827b0a01499634686eaa4c70c2c7f15261861e3f1292fc5a1021149764638808a4b7159c34586eaa497492c9285259805a0c7404b525785d201d2919d12b0fb648ca92ac59724a71f6c328525181b206dc0c8524fa2c602b2877c1a903aa079c7b290ef1e454806017856d240149363b585d6a49720fc90f524984c20bf2923c8bb0c062092922c7f31012017a921c04b004149062f1851ca47f13a48b8523d8ffe237291dd20d0a0148e612c814b021148de30191c71ec948d617e887911b942162b49084a4671564386496584d62592918c53f0bf548be47f8924a45b074c886522b866202c2914c6030325489e2e0874aa44b0734044522380661432910c1d31299487e2d584fca43b1a6c35c521b8d3614628ded03f0c0646f40c851c3a07e180c0ca91bd800e20928b7c603232d445679181d31ec9443607281a082df05bc8de50a38d5241ae3ed8712a04f0304812c347015905960b2817107dd259634186a30ce12576060895b868e02ba4abc60b0ca6176428948b7916e1ec24aac051016125360728124928b0ba403d47a18caa12ce3d084b30861250e296852085d71aa429042d985b20bac1f7494180a202aa49fc89d0b4e1cca49ec21b228124ee023906a80ff15c403f49398ae215ea49ac025222924763bb910c923706cc85147838eee4092350c7770d4113fe27784fe89fb13bc27e450189de14022edc7790bb504563bc81148ee71dcc3c147d38eea1f4a3eac7750fa91f463ba87d08a3313c428c451189e2144228bc4f10a2d1456278851487470e241d143a787120e9a289c4f10a25246624a90269227074c8e148b9872645ba451c8b9114521b645c886c90a722e4429483d917220f246ac94d11a9208e4a68822808b253402248ed929a246a456c94d11d91ffe45687fe90f322b443c4849915a2122418c8ad106122664ab88988feb255c3fa485d92ae2172304c9130c11201e489880691f7244c47d48f1922623c2485c935123923fe4ae89388ff325743fc48db92ba256a46cc95d123122864ae88a081c32594070484b92ca212a3b1c90b0ec522ae48588aa8fef25143fb48cb928a232a412c95510491fce4aa87f28ec7250c3b1473392821cca46bc93f0e65235649d873291a724f4399460991fe18222a6c8d90a99226e46b854c913323542a6489791b61532412c8d30a990f4e44d83d2904722641e94821912e0f4a070c82101c1201e41280e08ff3208c0704045900e0112005c7f900151fd63fa800a8fff1ffc00547fb8ff6002a3fbc7f700151fce3f9800aa433075404c85510341485e01485088a4b13d4292451d89ea147221bc393086d10d61c984348b3f13dc2cf450789e6141a077c39701dd0eee1c883baa05b1df481646af8efa1aba291c4f50a45147e27a851e8ce313e4338450589e61412286c4f30a19142e279850a8a1313cc284426d872a09b2889c4f3222540ce2799032a42b1684320521381824846028920f843602aa874c1b301b243a4044520d917a202a905c61122b547b630791ec8be714b42f185f2a2b715948ad482b928a20ac0845091818242440b984e304a6443c027833f01594826060820f2116095c00a80e909a2138c0549207867e0fba496c90b12594816340868f0e95480e2b2920189e6170c28651ff8c164472138c271020d47f6018829ea097017c02e84012095424e84982d0a3f7008c04c51f980ba204e456881280ff01fc2bd51f78bb247d60a585f280ff238440b808280fb01f4006807e8abf157c2c2504d87a61ccc8268896854b0b9c1f7429d854a004414e51f3809e0d2405651f1880e103c09151ef843e0fba8f6c60d0e9547ae0028194a3d314fc03b51e7840229428f2c2f107dd478e17f91e18ffa211a44ec3d3117222728efc41d154547760a585fa9083255c42051dba3b606f40e48f44a3b73ebc0d78f76a3b3006c09451d7881a13aa8eac94b0f0140e62fd86c320721ae2334c6c30d8219a435751d3804e0ba415250eb89e6159429c802921d5471e30b8223238d47468e78ea31d2a06c476751cfa39e06b40e38f66a39f3e740dd8f3ea39b202c40bc957102d472e27b855aa06f) (ReplayFast.packedGroup 6 0x20b440d45238d5a148a98bd19910854c4e18a8084a62304b4989811f1b5236b405d807d05e20b749885315a00a13d483e9004a1df159c87753138a7e04b292bc02724ad4c468878252a28302ec8f9910f22814c3e042930da1c21402985c6d526131b4c3a5530782460494982c76f21394bde376855b0f5217f431a52f58f861bb2975c7a90c5d42461878ecc825b3b34730812d21224ba680292b189ea4a56028907ca413207c46e5091a412402c8488fe325623ffc968929525d64032958cda91b5a159c34590370a1214147e280330b420c547919225039a206c8319279260217f49585209823e36a46d6856b241213d402885210a3e1a942ef92e923da1f242e28648a5d315ac2ad90598c8a1b5482c52dda3da1d2c36a855aa41342447f1811f1b5236b480284f1007e4bdc7ff92d11f8a1a34909900d0aea48242fe923786164ba404252138da21a3497a5091a42642448058dad1b524bb480684f10aea4b7491b8ffea5bb36b46d492ed201a15d427885670d1640dc96e8fc4a1230304908900509e200fc97b90911ffd4c0e3398500a60313cc2b3855aa5ff1b2c44c52fd8582017a81bc567206d4bee00d829ea06f1a6481b52f9a59e414a97bc56b0d16170c28252a78d1a0b8c36151fda3fa0eea096c52d254d049e096800f024d4bd64b291caa5bf0c5496f52f3902e4bc61858084a5df1eec3a552d38c321d2a953cecd1cc236a46d690050a6a3ffc953929525a64bb6060895d068e47cc10c8215221e40a42718382a52b00fc7e2868d25da3f8c1858085102a2064463880d117e414c02e929509fd249633182ab0d421d7449288d90cf5472e2b586e70f921eec8f691cb0e954bb60608347063e0b8c1bf52a7a00a13c48068575254e402c91b8fe325a24bae27892cd1e4605cc08f8da91b5a3f14346803125d6048c09283b50b4216ec87184ff037623147b28813103e083c0d09053010a186c16083050e9609ac14f52eb89e24b34791857501ca3d940dd860301064ba696c8814a46f047c91b88151176140427f86730b4216ac791817325ca3f1496e8551061e02240dd8f6525cf083c91652e5863e0b8c971c031053e006c09252a7a00a00fc27890911fc64a9c9688fc4a54f36b46d4811f25c2401480685750c1648262b586450c821f243dd85a10b6e13fc3a588bb0da609ac46392a70ce142466d68da9023e030484892091e463d9406c81b324fe3f14187821b0112094c40a881902961fcc40688bf00c209cc28052e18ad61a2433f91ed0c8a19043dd90cea5bf0b2c87a52dd823e03041879237102a48940448f2303763d9410780e5245a067c2ac80af0dce4b6e25788b8a46f047c060923725b31b2c41252c7a58e020a8fcd1f911a149fe18f927ea5af473404152d58da20c7c37552d39fc64b4618a9055259f473404252cd839a16ac87152cb917a2034964d26701094b1e40c880d00b9480e01a869924054b161039146a58713cc28485070ab61a1434a85990c2a1d2a960c5ab0211047e49e811ea53f13c427f929f0a01434e01480bb008e14e486952bf8f7e1d2a95ec56b25771f0c37352b984c202248229050a1df1a2c90b45a58b5613fa170c7f32559047e08f80b520f63f1473081e71e4607bc80581d51eca180c06c82e1035236a46d38dab1b5a098495c900500a225049498207066243bc4238843207e218c3fe890105f60bf421184270a921b2c36687f7201a00ec01e91f3204e443c7f183f105962084141828111b61d7c47f85a50f5e18d295cc11f016a41ec7e282611cc2079c79181ef201607547b280d9256e3ffc2d5927ca56f1a2c29a9032a56b032c959c32520e54ac694486e6823f4a9408f52afa0d24ab640a80888a5314a4284411f9cc23b3417081a9200a00fc08f8fff0112205440c88c7101a22fc27f85010ce6414c02e929585821aec0a585a10d36145c31cc5d90be9047e94a900d0c72047a955c0350d32143231cc6d109e6159c2ad85fd1d9a0b840d480891036418c91f832f006a1a6428685a10c721b9c944900aa5531c3c953c69b0a294a567309005007e13c408f8ecd05c206a46d38dab0d9615d49538fff0112207440a8819103e1ff4412880d117e13fc28092951fc6415494f5295903a1ff440a82e1063e03047e2826105fa1fcc94a8300a54f1b2c802811f1cc23b3417081a90ace4a9c7f1832f066e00d434c80890a1a207440c85a10ffa20348cc905305fa0b04002825d05420e64090810b1e454a9e0d482e11cc23b3480285750d9600fc278811f063e03047e282610112207440a87fd0fe6209418082fd252b06341988f65041e02ba949c0ad048202c208fce61252a3ffc949811f1fc5436634490d8823f3b3408f9005254b014495052a38f861fc2950c4f50a5a41f2890c7db0cad047e17081a90112206445f880d103a1ff440f84ef045636a46d38dab1b5a00fc82a84ff0a02414c02e8fc50ce60b0416382cf053a4a7c80686d10dd615ac80585ab023e3c8c12e801704d2074c1d687f71eca4484097833102ba0bec419842311294a7e3ae86cb0aea0cdc82888dd05fe099c2c68793253b19ec48588d2a427484c802529b80664a66345928aa52b4a547665297a08a0bf294ad2871f8a09842b382e103524a4c7f18089103a1ff4345905124c14a4e6d48dad2523030494782ed05b6))) (q (ReplayFast.packedGroup 6 0x41241308ecd20920a9c02380bd015a0c3c044904526cd47966d68da9054e42447ff9369005213cc2b392170a0e1a1493c935b24ed43a616e91e4830306040b683eea1233c8c766811f1f363d940fd80d926ee3ffc9bf900b0c0616ac848808921d2206440d919920c64e02848d09120914dfe6d48dad22db182c2b586410c8a17142db87bb8f764c2c8b65377a6ee0a9c6d48dad00524b0e2b3850724f24b0a903c0ab240e02b29b7c40b0775426e9868088a0930a9c7e28027008e4dbc7ff937726fe426c76682a71f8a009c023811f1f363c8c0df91111032466445f90492016081490f867305d201ec0a58223270a067c0d080b10c364de62578430a093047c7cd8ecd1e46444440c9199103a1ff40df82a71f8a41247f18027008e36a46d682e900f6052c909868d201a4e149bc938909f2155c8e55389854e011c010938784ba41429c2c01b01aa0a841cc8106a6ff3f149bb937ea70702c41a5900ca6ff4dbc7ff937f054e009c023909b85d2426a9bfcecd023e3e6c7b281ad0106206c83188192332205481f8f2301b24dfc80586030b5649449c0c631045e04229bfc11f03f6182c2b587c30c894df61a4834b07dd4dee2df930aa6f30c2c76653778a7e0a9a9bac0b126e7089c11483eea6e317642885207896a481a9b7d369206d4db62fe936b8446069a824c027008e02f482453698a6e0a9a9adc61b0ab54d3e0ef931581ca0692974c22125af156c0d292958f4610c2933c7c3123f182c31f45e78bce167a212c20701610f4e28385090d0249da153c42525d23b34153811f1f36398421292d707a63ffc0e38083103222fc280867309fe168c27792cd101a20544638da7007e414c933805d058209cc0c281510fe61af43fc869b11ea4d621e9c4f307a64a5480243d39d9a047c7cd81c701062064406803f20664d2479142a79d9a398408f8f9b25ae071c0418819117e203440a88c71b52369c6d58dad1f8a4d3c0c2935b1ffe13bc98a800d002e00e4028804d009e401482984ff0a024b3402e82c10b52168c3398f2302a20564150891f075a1fcc1f782a70cce124c33d890b07a54c5621293151f8a3b349ad8fff09de4b5c08f8f9b1cc24b347918031269e03940e38083103222fc280867309fe168c2d48185101a205446384251b4e00fc829805d0582054448f87f304ba008414f8983063e034a48fc8070ff2247c47a867b0cc64d629adc425206d0a361468020a69f4b5c21290371ffe4d6c028934ea6b7109481b8fff25ae187408f82011d9a3e6c0e389bd20fa4d3e9339004a5af398421292d725d14c9e16086c284e309c43f952d7807e402c08f8f9b1d9a4b5c7ff856b269e00fc27890e30106205440c88c7101a22fc829903300ba140416081510ce61d7435e869b269a145a96bcecd023e3e6c8898f23253f06fc96b9032884b4c9c2128e610a6a3ffc08f8f9b1d9a071c27790e30b4616a40418819117e1404966880d102a231c40f8da71b5600fc829805d02a2499c0c2929f0cea09cc3f988070ff224a446b88f50c024d6448e85750d9223729acc5db0a2d4a7e21285351ffe499c1118ecd1cc2109429a8fff09de047c7cd92cd1e463f140e380831032203401f805d0296499c07290e30b4200c409483ad20a60b0445f85010ce620743fe881f1b52369c6d58dad26b2005c026804f053e0fbc182831f1fc64a7c806834b229d4d667668e61084a14d47ff84ef023e3e6c9668f231f8a071c0418819101a143c0189053058222fc280867326b60c7c9ac829f016209ac1a393638d5e1aea933c11f1f36398476681c701062064406803f00ba05440a59053080222fc28084ef21c6168c2d485a1259a3c8c40a903f103a1ff430e8da71b563d94100860326c63f14968867524ce09cc1628fe30fe60354092800d26ce02c4103842703254d9e1988347201a4d9636582fca6c73d94301861d023e08047308ecd1f36071c0418819101a00fc02e814b117e140433984ef21c616849668f23102a40fc01892e5024a034c00a80d526c306449afc20701554d76026804f07dd4d6e06980aaa6b30cfc05851ef844247ba212c425264d23a607288e922194d5e0d2822111714d5630286070b624d4e47888d6a6a34c2c2ad4425a0163b3408f8f9b0ad610949a7c1a9035a06fc7b28f230c224cb6072910d0b8e23a60d2822126591096730803f09e23b3408f8f9b1b4e36ac29a8fff21c6020c40a8819207e231c40688bf2066414c02e8501080205443ae934f0cea0b1413987f30b1e16c4474880501c222543038209084a064a9a7c75d201636a46d68fc5242640342ba85130a2a23be2c586630b6219ec48588eea69b162c2ed85b111d623d29a5c4b30cb14d2601985670b96141a9a3c17902d20fba9a2c4f520c125360bb894ca687009484d534180aa0fba99fc0d902114cf6791933b81ca00942e3817702494ce690a84fea66f13e48e553358bba167a999c2e90d7d4cc62b587c90ba6191a997c6d120ad4cb645c8646a65712c445c532982a62902993c52d200945469868082a067054c02e412d8d1640ca08fc11f025a15bc05a821b22a20262992c023018e0262991c7fd0ff5109e2118427209944ee10d913aa6430984183828101ea1fda98fc56f065600b404f531d8ade032c988c325013904b6096817d26214c6e870921ea633) (q (ReplayFast.packedGroup 6 0x2034470851304c2099402e805f0af204cc825840108460b448b7886b1222197a905c7c30c8a156437351a7866202ba2e7c6d50da6173c2de874aa207180c41288dea0b3032c841500b8cb615e2802c81311cd3ffe3fc88209fc70c3c8814fc5807e4a7a7cdc8b9034d3d9613082829e47232c4714e61a34e18da6d6d0f7010936a630188989b4f15c42b98f99201248fc7f0465d84361952153c6170349047e153811f267a398208fc2a70ade4a9408f423b8da21c4208fd005007e0a9c11d81a9023e420405b8fe30056027c1828da71ffe13bc6d4865d1f8936a6153823b03524c7a08fc11f1f3608ec79181ab1eca482c0e1900b0c22014427a855b047606a46d48dad0a5a4162905cf23023e3e6c802803f1b4e3ffc819880b117a08ec0d58f650386402c30881a9267144fe111913ea1df1db48774da7854e00bc6d392991e45369e11d81a9023e3e6c0d581c31eca482c805423b854e08ec6d393ad1cc202cc9e4c56f21014f1e28088c3118a218c4098283278b000c02f53ada54a4eb47ff84ef1b4e0a9c11d802b200a00fc2b7931f0132027c7e280b7060a3f8c32ec2cb20aa098440588090fe6217445e80d505020e6432e812aa7874a0c0ca4425866210929e0c4310f46156a9dfc17723d14bfe3d486ee88671e6c21952618b9604a26d3cdad1b52369c11d82a7273a451c11380b321d205dc8df4da7a54a369a82ed05d05054036160837e9b4f4eb47ff8e61200a00fc153823b03ea402c27781db1eca180c0158da91b5a369c182808f064a0cac7f18fc520aa0984165880b0fea217445e8dab01aa0a0427f900d073216848f9812902f205a41f78229069602ba6d3c2a70ade08ec0fa900b09de076c7b286030056026c05b8fe31b4e3f1482a8261060e0b2c405885d1b560a0c80686732229369e153856f047607d480584ef03b63d94301868d1b4e202c9308dab8aea4bfa6d3c2a7047607d4805868d0ade00ac04d80b71fc600fc27781db1eca180c08f8f9b1b4e36ac02f805d058210041638151053e097488a900d0aea0cdc3658899104a237446488bb10f21ffc28a850109fe0c0c06f86630b52109a9dec81300bd4eee2ec93b98b4217d29dbd207276b089c05553b38002016a9d8c2cb15c14ebe30a861324094eb6153823b275700ac2b49298a75318542ad517589fe45d402e53a58c0217fc289805d02664e928bac5a122e94e9e0bb85faa74b13fc28085130a2a16a4331904ea74714fc03e51578c16455a877c297213914e629c90eea7431f6c386539f8a6a444a9cec229228d4cae0d2932b03414e6e17482a0a733182c2d0893b8f8618fa297c52f0096148449d851e9d9b012c7665397800a0bf24d9c04b09ea26ca9cac56d03c602629c9c3f90ee54e361f5834c847708ec153933da28e02cc0238023267a04f48f4533d854e451c8c484b50166011c0118da91b5a14fc874807890df21bc28052e9a5d2422a11dd33d200a4e3411d9391801a4a8299ed38d054e402c2b6811f1f363c8c730933d1ffe00fc819880b117a4e447b281e30c224ce29c8c80b1cc200fc153938d047600b47e28f23267a3ffc27780d9271f09843fa538da67a3ffc791811f1f3639840a985ab0b4a4e2e46088c5105a204c9c4d38902114e1601f9384a0b3148428f86a50bbe4162175c52d05d54e26000805c92af1e8c9bc47078c16178c29287070ca108ee9529005054e402c2b6860b0476255c0f182230346422c00a801d0162156c1a586d90861255e802811f1f364cf47ff8e611e4600fc819880b117a20a4153815309de3d9406c87f5020e09741cc85010ce609dc7e2832b054519762d084fe8477398401f811f1f363c8c8198809118e40342ba85130bb2145434e880f10ae202c4208829201608ec7b2822312ad08ee805860b023e3e6c7918e6102a64cf47ff8da71b56036408485ad0b4e194c103823b0322181c32e891111ad4e168199383a41a16929c0c4b103494dfe0ff93778446451a9b4c8db0f5d03260649367864a026a94ac56909e602dc94a535b9062237294ac2230c2e02ac057855b002a0d0c94a81a692b702dc4ad533da56e0a9a97bc5c30a4e141a92ac02f0ad2170c29a8506a42f0084824c2b70cde09b2766c53105d526ce297907c854f3b34153811f1f3626cc0d481ad038e06fc7b2933d20150b6645f84fe82eb011c05e920705b205d24d9c2a7136600947668047242e020c40e88630ffa495407281770a7e088c03d80b105820cc48248ecd1fc60c54137832f04c20bec17e8283082a1b1433981a70aa21baa92ad0491d9a047c90b8fe30106205481f881d0ffa0c54153802504de011c6d48dad1eca495480582010c0605dc29f807b126a4c1c06a80e3032243a4103826120a24e0a92ad0491d9a485c7f18083103a1ff4431831504c2414480690491d9a3f8c18a82a7004a011c08f8da91b5a05dc29f925500f624d407182dd07de0d2c114914ea5df17f44125255804a05dc2e3853f00f604a48f2c2c107320a02848c3ef02eb05d48df49b3a12247947669049023e485c7f180831036418c40c88bf062a13ec791826f065e4ae480686d125de402c10285ab243e26cc596867325ee1ba42a8876724aa175a977c61120923b3490b8fe3062a09bc6d48dad065e4ae4806856b0da21bac2ad86ed0d1219fc27b92eea42f) (ReplayFast.packedGroup 6 0x19cc01f80f39016232402f93fb0a29038607080f30a8615c42b98ecb20120fd479092d5200e196c0e393db1032206c45f90630a0218cc33987a90da21b9a96ac5710ae640246d18da50c16171c32081a90106206445f85010ce61b4499b855a81e703cc2778c83190e3b2c01f92d51d9e4e6680588e111be238c45e88c7101a140427f851500be1d742d18663270222646d586cf245e24729c0c03f27494b5601f92d520664f8474152d5901622f4933d39909fd03ce9f280f3200e0fd479085c724ce401a1fac4ef02a644440df929f1032438c000803d101a466445f85ad020e018c28083f504fa0e8c1688869111d03ce9f2822b007e4a7c0798f2501f6205c45e8083010a14040d491cf060a19cc07286eb0aae156496b8fe7a7024432079c03f0c3a03cc2e380fb102e22f404180850a0206a4182867327c52366168886790ce19ea07dc03f253e13bc40588c911c20174289857902a208cc04190e310324d3445f875d0a0103ce94f80f3102e22f404184ff035206b42d092d51dd503ce277880b11c201742bc82332732438a070c4ef1b4e03847f08ebd01e63f9496682f7102e22f404180850a0213fc18286730c4a44546d58fe681e700fc27794011e2603ec01f8d711ada202c464905300ba145416081570d3623640d492e10d7503866d380e11d963e640798f2102e613a46ce53d18c3e13fa6cec0c11987086c12c483983d6439207dc8bd01f613fa079c4ef259a4fd480340e181e600fc2778cc301e203846418c871d463b3c17b88bd0a0213fc3ae85a31072237c47188c7101a1454289805d00be198c099840102ba20cc4918805123a18046d548398af2187c6d593f285ef00fc40588c900ba017c28a8513026610040ae82ab106620e44798869022a176c168859304c249f2070c0f1007e13bc6ce8817117a020c042850109fe06a418786730b421d749e881bb0c52168c31285791132237c36682f7118e19ec3fa8513122e0e3c09b80e0a7a33e747e3817325c9367601f84ef1016232402e805f0a2a144c099840102ba1ddc41993d111e61cc42ed4cc3807e330c7518e831d9e169445d88c5118e204c28a805f0d360b0427487f10d761b8c0608384998713bc6ce8cc3197e3c949e88817117a020c042850109fe0c1433986250dd61b1444c4d9d89de4b347ce8d9d102e22f40428501060a0c3c33986f11f8e0b8c14e883b01824f326cec4ef259a00fc40588c900ba017c28a814b02ae23640d481b31b3a3d9a079c0f30b8e500475181eb23915006078861d2802205c45e8083010a14040d48673060a171c9f15401807e13bc40588c900ba017c28a8513026610040ae8777106a4f44475838d0e4a0e3c39885b124f94fc6305865281e713bc0798cc31d0632fc9e88817117a020c9f88084a7ff156437553d1807e202c46488e100ba017c28a8513127204cc200815d055620cc41c886905a20c3c1308085102a4f443f9859301c14ff602f867327f71a6c768c2c10d7503ce01f84ef01e622f428084ff0eba16842d380fb1d463b4474a93f783b24b5630886409da3321c641867301b21fd413082671d6219ec96a89171da220143038daa81f7168440b8083010a06a408080fb0c8201743fa85fd101a0bdc44d40f3807e13bc40588c900ba017c28a851302ae053c15593f711b2040407984ff24fa22ec4628261103e0b44042886505ee23cc41293f98b22176a9fbcea327eb13a495148d9855613bc04190e3103216b407b88bf05c21404168902b10cf236443353f3a47e3b429f8c50109fe0c140d486730b424f8e37593cf8ab21902435c86b279d367e026907e90d721ac08f93e30a6a3ff46cf8fdea2af00ac0fa809e9b3f00fc2b884f11b3e40cc78f802b22ae400432d900b11c2237c48193f1104a1b1419286ed013e1ea40d48632a7e3180c7b093ef83b644fa6cfc5711b3e366c40688e3201640049f6c60b064a1f0c31f86ed27d716dc2e2930aa7d31b5436992278baa489a9ebc02f064a1a2c9eb53e783b644329f1c11f10d614d47fe8ec90ae24f8c80093e5a7b643dc80553e3807e4a7c78f93e18b8e499a9efc51327bb176492953db838e020a9ecd0050af14f5e04f850d0c7a1bc29eac61103494cf67f090591f3121ae43585351f2e4cf47ef53d382fe05ac1f7425383aa094a99ec0cb1b3e366c27487ef0fbe0c9404d83850702003c00682b120520bb4887816b0bca052293fc1ef263921ae43593ce9b3306ec301863090d749fc4358d990a6a3b226ccc11f1b4e14d47ef8d991ec24cf47cb81731b3b03041294d999f2e05cc6cc8d9d1fbe03c49e9881727a2238449c53d3810602140d481bb061e40047e085c70d1a4b929e8c03f103a205440c87fd118e2034289851520a64f4402e53098de21bac3cb9308a7a304cc155840102ba20cc41c8923112a21a421182d1061e098417d83010df61b34350486b90d64f3e29a8e5ca79b0b8c18f838485c30c3c13082e0a7971fdc40c486b90d649fe29a8ffc90d7047c6d385351f2e3f7c78f8ec910d6030493f53ad8b6e4c2a93fd33d1ec23e5c01f927f1032203402e814b04a7083c129527f9e3e020c04281cd061e400493f8fc0a67b3d847cb803f0352020c40a9339918e144c2ec9299841e185c329486b9b32367401f84f10366036404188151032205c81f88c70fe6)))) (q (q (ReplayFast.packedGroup 6 0x52c2fa5477883e413281cc5fb0be2050481c86c307ae01bc0c154758c161942a39c311010951c6017850ca7b34f6402e546f807e0172a36c03d112951ae2ba8512a8d3006c0088128a3b300c48ec82a2a7330b4485c8772874f0e9c4459398a8cf162c2d8539992924e6287cd0f9010551960d68082a8c7014428f546184f609f4231545f8ae6517638a857aa8b700c4094945980360a82a2bc10300b951565208a5502062972a29c319011151462b28504a89f07dc09344578ea61dca22ac56d03f2027a224c45508ae11245ee5441a8825134592843b16515136a20843f088a2eba858c391072e42c2a25c0d9287a0652a24c6a9128701444a15441964e2eb42288bba978732ec1cf8d44977f0e4c1c89440977351245e18bb908762efaa24d4491776111c5d754498882114c5d65447a4760172a22c1eb0ba200cc095544383e21f1c321544183e213843e3848a900310140818800a87f19fc8f6543d908a206c044480390061ccaa05d40b0af550ee2ac85510dcd4e4e3aa9392a873227c4ac54378a7e17e2a1ad0ed09fd50ce2ac94318efa1dec386542f8062048aa16c1e909c20952a15c1bb0c060642a14c1cd281e509e8328630a84b402c47088bd0b49192640c88bf09fe1684321c6430aa21922a11c2bb284312d41a6541f80ee01e415881808193008c064541d83f20c8404e541b89ba0e02a0cc1d92115505e8b7810b088e18d2928c60324a150564838634a82713fc483863082eb088410f8174a8232074042540f839a020aa06c03f0a25502e87e84fea81306ec0415407801a005430881e3034a422c04f8645096211c445c40c98ade0322378c7510f011ba637485530de1501630b81a28f33008489282b507dd1e5e3cb87990ab5500e25187d0a803003400b82a2a7e70d2c10c80aea7db0cdc17f53ad89e615942ad53998eaa1dca99ec05101594b963c387d0a5231d641fe845321b920063a9880102b94a3e24c84c2a4cf120c882520b82060572435c6d10dd9188e2b0858085ef182c2ad4253858a04cc9d240f59e4624e2070c11f10d6038472f8e5101ea188c7318e5105ee22fc47188bb0ae213bc8058e3709d21fbc3ed8e650d96094c41242f78b4a0bdc70a50e5863a027a311ce51187630f49f640f5823e397c2b88e0121ca398c07a93e51c6d03d608f857109de03d445f88e3118a207c45d8085010615e4182830f0c46391441286c524c903d608f85a51c2a05cc2d28e1509fe168428086730ae230ec61e84ef24161b2c07a8305061e3914171928f25c9482e61d8c3d25da3992872ce0127ea38dc93388c5103e44440418e150352439282cc93b0ab24aea6d2c59f2611234e01c80aa81eb021440a8817104a238430f857881c3038407a85710ae636946d18fe120120d1c05b80af23e608a4113902907de13941c140f589de03d47f088d320b2401c80588e111be22f428085a50ce63c8401583250dd6027c36281db104a180c7b150599b4636949f648d5a75a18fa469cfe109de3e6499e8f2124fe401c2d285ab117623048318325263a06a40ea8f630c06209431a88698d8a0fd63d486ec84a7180c98e81d519e633d4192929081eb0fd401f84ef01ea094c6b58d6f27323f92310c6211239094e01f8253118a22fc40988e32066402c79282f780560c9417b4253807e13bc28084ff0ce6094c80588e111be238c463880d0a2a144c02e805f0eee0544310891d1b564e041c68763871e1fd2310c92911f60452129c03f064a1bac12990331e4a00ac17bc0b70135094e2ac8db11b6600fc40488c70a2a144c34d85d92212482c32840f587ea00fc07a8f8b1fca188445d88c5117e22f4463881311c60bdc28a851300ba017c49c814f05564e9436580b504a518867c585a51e260f4605a908281eb0fd401f84ef07a2230c45d88c5117e22f43fe88c71026238c28a851300ba017c2bc89390eee17640a5813308020aac46982f7274a16ac365869d0df6209430085910c42176c47c88f311f621a44a382d10f0a098493e82fd071e03d413d876311ad234e7ce9059019641ec98e8f251f8e07542fa82611ece168406c927c87a300fc277850109fe1d749f985a50b460bdc1e88809101a231c47185150a2615e449c87770cc6187c4128dab0d9e1c6449888f711aa0f2c08a43d18eba00fc02e805f0802234c46383d091a71004289813302ba4b5441943d191be15e449c861f113236ac36686cf0e3224c4499883702ba0f441e588d2a7e73e746d98db1064a4a4498e53e3918e20349c0425389de420c78985a51176231441288130c0601747aa814b04a54f86353834ca0e300b483843f587ea499c01f84ef118622ec46288bf0ffa231c40988e30a2a144c819805d00be24e40a8815905564e9436586fb113616442ed88f911ea21a416882610fe60c0c1c7818d0ff14e9638c8931124e23dc350872d0bb54cde8c8805ca41712e411390290d7546460a8934c87eb0fd46b68d711f1607bc970920a87eb13bc1fa861d007e22ec46288bf118e204c47185150a26017402f85790d361764099814b05824cdc3659190a66f1aec2fa9337263a347c68e92e0a66f07bc31e8f9f0da20c943765191904a164432f91910bb54b56479811487eb13fc2d085010ce60fd496a84ef1b5617f449d52d5864a445493f8f9e84cb099c13288d887eb) (q (ReplayFast.packedGroup 6 0x2f41878a7d070a119453f5511817a02b2a7fc3112a21470e0de91c287a714d41e9544d861253faa1ec1bb2879501e2b6940688931124a2654c58ae2402aa25c1b328954ae618592b88013180ca6240078012001aadcc7510ee54f5e2b793d6ab6f0d1c3875265863e4992966c4ef2599201e1c788068ff30e3c3fc55658ade5592a5dc0252975486605a9218a83b15b4a0e53358c264cd2adac213235945be0db916eaa3708a425b80b0a2af15b48ab54f98ada53e22a3c0bf0a8d542623b9508a8e311e4a8d52678ad251c24b2c76924cd1b5e36b8964a34b21cc3fe88bf103a13f404181a9234956ce1c5838d2b631b2c18055af8f9a1ba2ad6c4ef071e0e343f993cb117606a48d284fcab570c8ca4055a9870e339c60194b6a1fb43f42bd55058ad65412067c0cf09ba0e128fed1fd0539569e3659596ab4b411418050fda1fa1402ad1c81d0d96531aad0c2ef2b3f1a34acec53f0d85566e36587fd2b2d563618c958d01095666362959787160e341888300a677077c99d55898fe65622acac1ad0372346aac2c56b2b09564e30881d90c89466e1c783892336020aac8d4f328bd563e98983152b1b2074431957e8a5714ac2c04471a7fe11c437353bf804a4efa311c53b0c4555be18b956e8423074c1089533094e0952ac5c1bb2812439cac5494d804a2532ac5c38f071649d29e5c38f071a4f2c041558991761402ac3c7cd230d56163089516aafb0e3c1c4940f0b5655f2ac1d31b281d5606a088300aaff0e341c48284aafb07348cdd19b1031526627f9499010555ee27790e2aaf3065468455778a6e40da005c82d001555d62b49070a287077c8a154118ffa5042891c38d0712448aab9c38d07120a02ab7c38b07120714ab755718c1e4812ab7c4bf08b955b62b8949caad718440f28646aad3075c2158211033d559e109861703ae0682ab2c32d01352426484881f281d558e8709224aac31abc35e555f830201eaaaec85f10e5539629d94e4a39b4734031555b82220082aacc5a12869555e40289590f6155562ad916b89ee45aa974c00f00264ba297fc6330d8a4bfaaa9c32b0ddd4e2605b9024a237196c2d581530386446c40988312711451629a9144aaa3054c99fc1ab267d553e01f9032aa9b0b2c423554b80a241f2806c33120194a2e019928aaa93185c97355478d16527aaa2c5670a4e550e3458504aa83054c565553f8ace4aaa97bc56525ed54f61aa857aa0bb4174280553b8b4a0572a3ec02f0b8651f2a9cc1a3034e039410253bda77a2312a9bc047017a4092a9ac31501114b6e23892daa787107436593c2aa6703940cf5531819641eaa97c1cd0396398aa96c5e50ca554ae3c587b0aa531d7c1d251d1a37247429b7c76f023a4dbaa93c2ad0df61e0aa92c4030ee5544e2018784893f127ca8951d5a3aa257aa91c13302b954863a78772aa3f1d6c1d1551d8eb60e92a8dc4072a331da484e54b9822e07ea8f5d069207e0bfc17d854b23d540ee81d8284a87b180ca1e94b8aa2f1f1c32255158ce64542a89c78f0fa554460dc841d2a1f0224230950d9152206aa85c261050154263b78121216d541e3e286ecaa0b1f343765503931200828ddc40f049646ea90cc20f238a486286fc02521bd54061b3906d010d08763ef821d0ca953fe301841d298a47849f654fd88220fbaa7dc1c7010d46de18991b6a9f307e4a6d54f783c6027aa7ac26120a153ce97988e0a9e30b2c18a8366a9df13c4a76c575246d1d861d287610eb618d2a75c0dd02620642a36c03b28d95226a448194a9d3014401054e787520b9c14d54e58186160aa71c313294d53860a982cb00b5536e01694daa9bf1f1c0fc856d230d537632d857ca943180c20e94c5000a5282a6dc327013d411e0e19046a9b31f7ca6bc04f06994fb636593eca9ab104417954d387d60bcaa68c051267a02c410d80d2a99f102c1db548f82a6523aa3ac5e328e9012e0258078a99b0d1c05b933ca387107436591c2845b063c116845ca997052c11f51af801a46baa64c5752939086610c9028908f24e480290528a930c3c0424547808e02b2003c547000e1524a62841d108e531e3fe8300a98b10740de8194a98715b40f191faa98310241db54bf839245faa5ec1dd227d52ee0718167025152e60dd8190a96f1a5c343874a81f715c407d53ff8aa24ffaa5ac38b093a2272a59c4a50fa947de02e91f70a2552c62b9857aa95f1b2494e54ad8d1a15bc1959114a9570a7c14e826b07661d2aa54c56f065a0272a53c4bf06cd529630181b10321528e0e28088a94340fc834819305f6081c8d3541fa3124e74a0f549f8a6a170ca28549d807e1452a4dd1ed0c7d52660d49214a8ff204c0314541a8fe3cdc8b0947f1e6e150466c8f39293202e40618e8d1e06071c29d919d1e5a454487186730b4240e212cc0ab04b201340279126a93351fc8d08f36a92f1cdc2eb54958d1a1ba2a49c1c724d718cc9358908a92314ac311548f8596018aa46c0b5242141f627a852720f9508e4a080ad0bc6508c292548b917e13f2a44d0e70105521e1988302a90b13d483e5483a0520fbc26b837ca9031f14374547f8ae24a94799520b8c1624ee2b5893a8b6b0fdc9054139827204520b1c6270eb216d20adc163078a056a291c0550a454d060299340a8fb15a4283547b80de10440c154798bb2) (ReplayFast.packedGroup 6 0x19cc1c3838d07124f3465c92e70c361864a5b81751a855576603955d0ce602f4ac6958f2b860c5c042881d11565682ae1c68d1a91443e28088c5103e443aaaed55d180e1f342b58673017a4a34986d30d25e156b63468ce6a51b345494695a599d606b48a8528daad616842e3928cab4355bc3468d0eab1b19cc6b5958d2b031a346a1555d980e5574ae295a12a2955766038673017a0e3c1c5838d09de48ac978881d102a1ff43f980390616543e17d8331255f088c058522b9b1634540e39150a42b48ac17d519b8ad60e3c1c58d6b233633ac0dc8083103a20543fe903f032a152cacb519b830a076430892af039648548cd510fa21e0212a83c5a11275521e9e69549197132aeac5957d1955520e05e8cb92823083c1c7838b071a13bc18592f1103a20543fe87f305f600e49154cb9997255f46c5416f82de562c6738315262620744319123127a30920b7c38f071a0e242778d5f062a4c4c40e881510c61fcc89182810072313c16080bb02dd4f36675958b1b154bd61c5838d06165694978528d997234540df919aa21715442ac86eea12b55f465693db102e23848854cbfaafa52f465c4c07817a4ffc37487a92902469465f8c17180e360c946811e997f4254ac5957d255e4a3465f92e719e14a361c5838925194abe67592e71971301e1c58389182e301c68a8d1b251b0c5c0e8950ea34b02f41c5838d0ad61bac3629581221f0c2c1888d6aa12b0e2c1c48daf1b160c5c042881d115611840e581b919a64b9c6824c179b5e362c69a8c15862e55bca868084980f4f6c0e3865b10364f9483185430c65234e43c88e690cf086c057472f81ca069a1e0c4a711710b4e3b6909c842b443c94641478efe051c1f741458efa1aea05ec215017a0d3c1e083c90e4a1cbc1c582d3042a0e1c05e8145071e0e3427795d10622021440a87f3007202b41888085103a1ff41c5838d09970cc417d42d384de1a3417186e906fe0d0c45c8a7f14de2a944339094842b02f446982d3070e051426582072b960852265c0bd05a60e1c603837f070202a416d84cb09ba01346029482980f02f446982d3070e05141c5838d07120cc41a1941109ba0e141608c15182e301c3658303061e55741404c1589ba0e14814804d015508561c3821506fe0e0426584dd180a34d4814958b043e337a10ac38706620d0ca0884dd042a083c1c290291806562c60a48d38d1a4f3417186e908f20a72169c0bd07160e34169856b0f9a541437486c50ab219cc8d295ad0072521a169c0bd09de0b4cae486b391a64f2a169c0bd05a6137c1c042d3817a46840538343040e0e1c05e87c509be1ba41c286b30d6e14843f495cf0ef6087c8144145868e1b44a1890250e220dfc0578145097240a205ec0bd071e0e3427780c12a0e0b4c68d8c290622021440e88150ffa1fccacb95a72ba90b4ea8380c1018a4abc34686e90f52575c3e1838b07120b4cae38083103a1ff445592f52b8636d2aebc68d0dd20b8cae0c3470da2566e38887e506f94abea8392af2ba20c440e280852b822074acd8d64aba30e2c1c68db51a921b2c1879580a5eb15cc9f295a71b5d4abea8380c109de0d1c95780b1002a00e49e581a92b2a571c0e2908b19e14abe36895b70d561aa41a3871128620314957856b25e94abe25c8207070e573c10f9029255d541ea8395d10d1a0b8c374829d08f20df2ae8c0c1017a0e3c1c5838d09de57446148d0f061e021440e88150ffa1fccad983012bab00fc69d86c51a4a574e35495b6aba3541cae895d30ad61f34a8286e90ab219cc05880392b59574e27795c9279600e405855c9870e5724ad081c70c364ffc30c8c1521b1574610395d12b9715ac3e695050dd215643398645071e0e2c0d481e50106207440a8863207e063cae58ce6aba30284a8387c509be1ba41be86b705b61acc3f485210ef603141c382070972573c10f9482ab9f0e3c1c595a10106205440b903f11c2063c6828cff298a33eaa83c0c106620d1c05295072b9b1a34a40550787160e34a0895cd2a0e1b142ac87c50dd219ccae895cf2b9157461c5838d010620743fe8302ab9f4694181541187160e346878d3b0d960c3ca088302aa0f541cae6c5510ad657243e295150dd1572e187957eab9356840d481c7037e443466955c7838a071c6d755c599be562c69a55a1838e06b468252afa0fe0df26f4c56b0f9a21b60f8918689af06cc0c742d3823e37a46f08d2d0622569c0e392ae82cf135c1c240cf82ce46fa05ed5c7019e02f42b58057069e0f041e4838b0712568417795c506fe0e1436a8343086229bc54982d328e221b45558aad12a65482ae3c0cf0f9a15ac37686e90ab219cc8d295ad00721f342b586ed0d8a0e2c1c680bd290f521c05655c58dda02f41c5838905de49941bf8385068651c445c8a929be31a346af4175861e417a067c0cf02ea37c2ae1c31108c15706041881d11560e2c1c483192b1a118433995bf8f521ba20bad57d2b160e2c1c68047017a05d405580ad0d960cc418187fd103a02149ed83111a36083c6784df19b5e54dc6f895a706225042adec3b10539033e0679480ab774f6c87b94dc819f19cc1c5838d05de1a3406795bb2b06562c02380bd015a0cc40ba86cb06061ff440e808527b60c3c6874175817a011c0559537070e305c66b81751a1156ee1c583891abe))) (q (ReplayFast.packedGroup 6 0x21440a903f25ea152c3628197032a0a2c67390ff2b1d0a2e0f29584832f01142b587cd0352461a0b7c0450f9a15ac43680bd064601143e6856b060a0e2c1c6928d010a19cc40e87fd06021b143734045808a02f4182838f07160e342778085103a20543fe87f3007205bc06184ca82df05bc1a784ef071a0e3c05e8305010a20543f98039103a22ac3fe80450716065c60b958b05f60cc42a380b1051600fc1c4822319e10e262b0956f0a563492145cc392ade30a20cbc16f09de0e341c780bd060a021440a87f3007220743fe8863008a0e2c19481972b160bec19885470162088c8d291231849065e0b780bd060a021440e8863008a357c891910e82df01140b7887b018632fc359416f89de0e341c780bd060a021440a87f30072207445587fd008a15841c58389010205bc3959581032e11843d48b4f19720cbcacc80312b4e0bec6c983310e221b9c3ee87d705160a5c21889f7220e4f325a7c4ef071a0e3c05e8305010a20543f98039103a1ff41c580c50997132c056419789de0e341c780bd060a021440a87f3007235ac18f80c5204a57420b7c38d017a0c14042881d0ffa01142b0838b064648ac33983010d8a1f143734045808a2d5c0b784ef071a0e3c05e8305010a20543f98039103a22ac3fe838b0712065cac594112b4a33ac678845d20a20bec684833106ae1f749499087169d065e277838d071e02f41828085102a1fcc01c903f103a1ff41c592f505f6152c19880b1040e083c0cb8d0482df2d5c05e8305008a0ca468d941102de32aa5abc045069e2d5c60b958b19f6571460a8cf099f713bc1c6838f017a0c1404288150fe600e440e87fd0716543a5abc0bd060a021440b88e1103a1ff44318045071a0ca468d958b16ae57148d28cff298a41448918cfb1a123b346124b57aafa02f41948305010a20743fe886307160e341c48d0f1a5a332c6ab81c703ba0becab9835306aa2d145a7846516ad343e277838d071e021440a87f3007220744318d0f224600fc9508d509a1f34d4042881711c20e3440e87fd10c60e2c1c4905105f60d546878281185d34d6a5e90949a1f0e341c483550502343c6b294c51d9a354268dc085102e238440e87fd10c60e2c1c68de11abe4bd417d95730a8a54f2022c04510f6521c65fc4ef071a0e3c05e8305010a20543f98039207e20743fe838b063e030481395d1197e33acacb95a70a9655e265fc4ef071a0e3c04288150fe600e440e87fd0716083c26580a890f713bc1c6838f017a0c1404288150fe600e440e87fd07160c8c9e6820f2429011605e8305010a207440b87fd11c201149e695c506461cac43d958b2b2e33fc2a2900a808b02f41828085102e238440e8081197e1cac68d8d831a2a35aca628d7b008a015c06983cb84462502022c4ef071a0e3c40a87f3103a1ff405e830507960f241e3838b008a21f4ad3833d05f5346e05e8305010a13bc1c6838f102a1fcc01c8cd3844602ac1b680b090f7021440b88e1103a1ff41c5838d023e346c32d83010a8a15e2395c8ab0ffa0c1439583c9078e1c941c5838d071236bc69a81c508c2569c17d833d0f5a236c43d4cbf817a0c8c65f8d8a996719cc3744cad8112543422e4c0985ca01d20bad32305f502f60ba8cad0186157c6048175195a030c05e86b3196619cc669915119d733acac581d119e133ae6d781b91a09334e339958f071e0e1c1c684ef041e02ac00a80390fee4f2c40c81a9010a06840cf83170c321e9460694b71a9132ce05e8175195a030c60495ad0d6713bc6b58d8b279a074410786b2981305d465680c30ac202f41c7838b071a13bc60487cd03e2190c32285a10b3215642fe86110c1e13fca1a86ef117640fc3f980390156081c0cb8ceb062a56a2604ccb30ce6454465980bd02ea32b40618c090ce6563c6f891a50712334c1d8830b14f9334e6558cd29be332cc3398175195a030c1c7838d09de083c05580392b1132ce05e8175195a030c6048561071e0e2c6598df1234a569437787bd245a156c2fe932d19563414a448cd39a0a06cc669532d87160e241d89401152610dc25780aca45b0e2c1c4897d08da25fa8d2cd5f2b16339a6f8ccad041e520c9ff922c99670e2c1c483150dd229f42368a7e98130e1c60493cd1972075c10780e5015655a4027821502ca13641284cad82ea15841c3838b071232ccaae8df1234a19ccac78cad0106207440c88ab117e563427e86970d0e168499683172ade118460287a929354cb6339958f2b8532b62b081a92b2a571c68d8cdf039618449968cacab8f19ccac781c52b854696aae8cb3234937c66598175017a35ac68a81c51be2020aaaeccb302ea02f460b955d2b025454ad6c5610dd6569636292f4ab1b3524ab78d0eab030744ae38d1aaabb02f46598c1702ea35ac68a93db1be320743fe95992b1a15843754cb382ea02f4a408cb31be24bd43629504a61b431c27e4df18f9a19cc2b095811a2a56941c683892ad6168427e88c310c60c3c1424cb3a90219cc05e922b2b1e5574a408673017a48acac78df10d1a55f4a4086732b1e52f4659519381ca077401883b10255443e6278c07817e464a0bac175180e19cc05e910ea5a7186c9694175980e19cc9868174aabb56b4ac58df082eb557460380bd070e30240ba81f125c156862ac864482eb02f4604955d180e) (q (ReplayFast.packedGroup 6 0x4d3c40e5613844607ea1e3c5fb078e1b0a6d6cdad127156160429435102a20642d09584a5971a6cab6492591c2238c9658924ac23231cab6560f880e0fbaa79d4f30af55566aac85faac1b0ba43615043804e410ab05d4f31271492e301924a8a43014429095f9a67a0aec84a5219abf24862b04c41d27d9581e0b9960583ce048aaf5c60309de57aab01c0b510cd58060029234abff0034afec21b016145960b991648e171c2c35d55fb840e2502afcc00d016a083c05551038d96440aafbc0b5241d094605580150246101c12855f58c0616ac0db8630a243231ca0685d92241508e0289422abe7003490755f18efe1dec32b55efa3e64fcc1c88407042957b619b86cb04c248d2af5c5a525b222eaaf4d3d31a124592aefc0512bbd579e47e883d2a7557960f58124abb707a4aed55e3a54a3b7284bc91d212e54eaaf0d2a51dbd188601f8620abbf178c10d86570a4a1c2c05855ddaabe23e2310c62100bd576e26c8254ab0b20344639584abb318e4a064621a81a1454a3781330c41575e82a880b101222f446384ff27765032a57c41d164d1b1e36394aea833083ca0c55d5a6de0eec3b4864298131f1c3f8417b804e05ec60455d385ba14fc0a385f8a4af02ec023817d24ad5746254834ca2ef06bc0a9839f22ed573e0718020ab97103c0c155c989de231c9c08824a717006ca17504f8b52168c82752f582a616942d581c3271542362d2908d25e9571e02e805f02960b04a2d55998b76566297dc5c725f5571615286baab871764a0655ada54a3fd2304c60911ad424e48e82ab02b2424aad4c1bd2941569e2ee874aab4b1e8c21a4925807e15c447088df11c622f4463880d09fe1404a4e892500bd568e0da9196ab33039c99a5595836a47aaac9c2cb2169563e1cf8280ab1b0b04423558ba54a4082ac4c26b0ce15616a06947928dd1c1e27a8706ab030b04150557f8bba494aabec6cd0d9e4a725a4c41d035e2d22abcc2c720554d4e2c5935328cd55ce25f833706120d8a383c70705ed55be095801b054555a607b87f2aac7144c28880432055557e485867aa62b076c98a555d91e6176aa9ec7030cc616343c6929caa231d74815d02b0f06248c48b550f81664efe02393be88ff11fc1504945804e14fc4a2550d9e7a3bdc103883ea71b0f9c9c654f78a7e0ba48c251e9804602cc02391e8a3c7478c0c7549b87220e5415054898bde18faa43c53f20b1520e0f98096a89f14fc54153718bee1a6c9b854218d364192172c2e505aa0fbaa0fc333066a2082a08c41506054f3629f9342a76b174c3a5536583ba06929abc53f2abd4d3e4969064a65b12bc1a650658d964192991c01b05354bee1d8944e8fd712dc25487eaa5eb06c40a980d92581471611191c5034d46b611191aca45b180c91652dda54a310a949c2a507594a36002810aa45b06c4318522b802a15b40f1908b0142026290ac56d29ed47661a582290161473e0c085faa37300940bb80e503ba04928d2c2dd0d561b028cdc39f08c5460e2b6860b03f21902152c2d70549448e2b681e3221f184432342bf8d560afa450d0f311422082883c0e503b6049287fc0e503ba50ba870c1e30c22068a853c6170e5d42564a094212679419619b8700a0b3011c0598023283d3c060ed95329be306a42454de18c8a190c2e291ec9b6b1b44ae94daf8c224d3a6c9c1c503963bfa6bdc047004e449248dc343015e12ac1c0429992360a640df81cd1e8d0a6648d90a71de50a3614c828c9abf0a7441d8384875b003c97d42df85be0eb414e4d5780724bf48d74d51834e0e5c076930a9a93011ca884d35810246e48e74d1b838a07447d74d0f840a1cbc1004d058376341483280889a1301349da4d058c0606ec3194cff9fb221ec8114cfb844602c400a81a699e315442ac86ec99d7013c9034ce78efa1dfc0288524997f083c0d14219863e1a341718145053a0e4410c4cb9835207140df91cf227e3c92655ccab03a2073477c4cab9f3a072c7804c399f3e07447d94c298112438427f4c2583721074ad18088907f169441f9250982f15cc2b88e728433030410c833f0686085460ac4e305da0e1210cc0c1015a02bc1bf804d04313036060834709d20e02602c3232b5d300e7078e3f16af558c2d24b4f9b5a15ea4fbcefd0b4a3eaa327c5730ae23eb20b4c64f0be9052602682270bca038c0b48148915b15ac3e695a110fb0c8ca82487b84c24d92436c56b25b91cc62b586e70ab218fa395c56b20b11c962ba940c8d670d1c2a3c6d1137514ae1888e62899703949ab910c87930ec48ec829d078f052c1608062871318cc2a18578867b0e441c9848e832f0e5c1c981a4832b15cc2a0416f9f0e06ec79d40bd8f86460a022c16f032e01143e1834f017a0c140428815207e207445587fd008a15ac1c7838b01024bd4ad9832f0a960cf4ab783892b260f1c0dc8194878f0e1c60192131a110e261c38c05242634ea19ec387181a484c6da4197808a1f0c05e804502de065c8cd84ef071a0e3c1828085102a1fcc01c90270ad602f418f8305010a20743fe886307160e3418095b30d8a359487f957e832f02f41828085071a20743fe816f008a15ac1e483c707160becad9833d10fa1f0c456861d0e621c9404094350b4218fc321861103f603c42d8416f82de01143e680bd065215ac182838f0716) (ReplayFast.packedGroup 6 0x15acb9c811f180a21f43e68689261616dc130830f2ad602247b5965110295cfe0fb887d0f9a5a92822c30f023e5cfc82294a2ae7f047c47497172e7b10747b5573b94aa533c5205739837e054c18c94a3073e20648cc9177021a3dac2d097378c2224eab9ac0e526c95cce7318e2f2e631074b8b572f8df652728fbc03f23ed5cb634d82c10d814ba62b693950c22078c97452838c064a0c928572b83c2471ab94c40305a15c9e3b483beae4b088c7a05691a6165a42b91c4f300524492b90d1c311bd5c7e0dc9452ae3b14dc86f571bacfe3d124f5c9e304fa27aab7ac1fb2de92f1e0e0971a971b2ed45c6827d178d5c6e1cf8106ae330cc443d571784c256c2b8ac311061e3f020b3c32302cd40ee0e5839f20760222a41c32129055c4e1a1879898d331a463383ee907f39f441f8e8eae230c3408f570f861a32126a4c53f0d8121be437887a85df352429f89b305dd5c36a67807cae1706cc7b351bd8aea46f2856c1c702dd34163d48d048c4b13bc40b88bd113218940445091a15a06e40e88ef2819f033c8485709917a32ca456c1f711595c1e2b591c8ae0b06740fd570385a6546437457018ad6182c3e6963aad070c8cb4156ff8bde01d287bd0f7298932e60e38cb8adfb171c49d44d781b2135a0ebc1a70342075c21856fb800a0a12b7cc1bf2def071c79a56f5a10e5102a9bd67d0cd10bbe177967d2a6e0cfc33456f3862238daab7c3b12add5bc668881c71ac15bbe71b83191c655bb677f92cd1f5d5bae73a92cd1c3555be018956eadd3063c0c980050a960c02b73c6cf1049167e2db859eaadf140427f86730b4255ba91cc5a5118220b42d5883f01b2081c91c5697877e29f2659ccb30a012ec6188969697172e2c13e8bb0adcb3c1c0e28ef49abf0c7c6af56e38ae215e2b70c79905720fbab6fc6e90a3f1f24375930b0a5a177c28f8da4adbb1404b6dc6732d910166140800100b2041ab4ac3112d29357e171868d1abe5252b6cd6b322a15b5e1888ef888db0b8c3469495053a0eb49ff846caa2b15ac3748cf12a2a1912b6ac5710af224962b888e111be238c40b88bd101a4b24492850109fe5724b69c75d0b461b1ab68c311023d5b3e20e96c4ad9b38bc9568e62ad9750d4b64c5a10e555b1e98480e71b495b162a1854523655b0e1308c24ad830c8c37487cb26115afe20a95b0a3eb021440c880d286a168429685e3254200e48fa805cad7b1bd428856bb8dea1882b5cc5712b095ade364904ead6b1404b59c6732b555ac641e815cad5f05cc2f956ad927215c4ab686210dea5722b55c1bb286a168c0428819117e14043ae880d102a40fc40e87fd255a002420e800500020374914830100ba43d425086cf0cca1004154904ca28715ac6d7914309625a9ab54d4350b42482ab53cc05086222e436a86e6ad4b156432353a7a74e50d21c1c4a7070559ae406966aad470cc4924551583525452b50c3052b5e1f3443e8689067a33c432385bf26160c3c61a569f85761aeab4ec30f1c65592e339923a9b4b4ffc6d240bd8ad602f29d3c5a1274d43fe0bb90feab7f1a34b254389ab7e0e22b4dc67329015a663da874aad2f0c3c7bf5695861e3912b49c2e30d1a0a72ad0c7cd0ad65684b48c7cd0ad61bbab47c30f1f095a3626f968b8f8a1fc2b44c30f1fb1573e12e95cead035a046c9d07f07090d061f78341070612b438843459b26047a1a0c341068958761cb961ca74f14fc9d35687837e0222b42c4df0fe103e607c8088ad07137c1c2568187220e5414d567f844602aab3ec77d0d810d161a283eea1ef43dc9ed567b818a157ab3cc1c7037e3872b3bc0c5234159d6814837eace717f4329566d828a59b2b38d02d0d7545e6018949b002e01348bc566fa0521b0a397c2230e5d59b6b0782a0acd714ec1e3566982664d32b07c3912c1d599e0269028accb1f1c0fd5631ac6238b2b31c8bf260559864638814a8f31c94a3c805c857f013c15f565fa07e5934058565d89be0df2389c7130ab21aac83f85e524a5596e0a590feacb304f40c15657841e069a9ccc1d103723dda271c0c110ce0d0c10d95f1241e013c2714d9d88064e62271d3d3042a138c6ce46258c4a13fa98dd31b2449084e10990d09a1b342c68683eeacab2304416810c8a3f005428f56538b4206a48715247a48e169216cc2d910e5594606c87f2ac9f1dec389564d840e063a236c46d0349085e2f282170cad592e18d95bcac9319cc98756478ef61fbaa42d3412909591640288af098d4b4e96981a6809714c4025538b83d20ec49c556438d221da414e56418d521b02b1fc6a90d754ab620e81b923d64ab2a4cc817117a5262068c0d1234158f62a78584a19f1714867563b8c7e19142d081a9185158e670f85ab1cf143fe1d890fe899f133cb1bc7df0fdd410e02380bf208523a60ef861111d158d66738dd8ac6706cc04151cd859647349895631882a36ba919c21b246541be198906eac5f10748f5417b808e02ec0bd9140ac5b077c89f53558c064d52b15c177128958a6253846988d222e2403c80711ad589e2e3962583d6190aa00c399280132fe0ec8611197d57960b985c72bc9588e20b904caad355a402e56218bb247fab0fc4f904d60082b0ec391025150de2f29436ac37081c8da8238ac330ea41f756178c22069a9a7d34f25e158560bb92faa69f))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc9b34061845a03e405b80611dfe3ebc2b783250b56098404d927d001a0364b8d4061845a03e405b856f064a027404d81a9001e0034b9f81e111ea00fc2ba84f100c2333479a86cb0c06226441288c911761c9428084ff0bb219cc2d08da50e725b02030c15301b209843f98809104e22ec030810704fa140247acd011a12246c903902902cd132e06c841d0fee21ccb8b422d816e507408f856d20f203e4192809d0136078c007822d0996140446188cf8ffa165618697308997047c339830d083a1ba48448a7e845b3bc4680839f04c20c3482f900d0ce6233c37487250f9218f42ec8da481f302dc2ba84f105de38f42b783250d96027404d800d0056386c07c8e752cfe02ac7168207250503e60d4941d03c6047c716830d073e036420e971710e621d48cc8845115208b45e3400ba08a002c07c84cb0b2a24fc770857509e21b2c64a8603104a23d264ad4bd1d3523d645d96b48ff3164c3fc88f50bb524fe08f8ee11d5203c42ba84f12e221b2c49f880911763254301841d11ba21e4b8b4c9599323254410c4ff0b46140433a867704c21b2c01f857509e2017402f815902a20b14410887311365c5c3009622904313fc2d186cb007e15d427888cb0fee4e043fc92350676208249fc6cb2e22047c770857509e241a441291c32e2e17f474d8793882a088c687913e8c4b1b2c01f857509e2205440c88c7104a1fcc45f949d0e4a180427f869d026e413a2cac5951f5e34c4022968f0c4a06a40dd913f1e8918962ba86cb0c4a2324a4e869d0e4a00fc278808905c2205440c8137104a22fc300904f09fd1656022803f0aea13c43c993db038e205440c915121c6231c40688bf0cea5274392805d0eee16523c9c0450e5f379401f857509e21bccb4486cb04c250d4042881d102a20643fe88c7104a1fcc40688bf19fe5c5ca4e87250b1a04dc02e850106760ce43c9869d02b219dc826458f808a03c408f8d1b0b1e3ebc2ba8d1b28a62054463949d0eee206445f880d0d9657222c7d453103222fc27f8815118e1c942ba949d0d3a1ddc4068045007e163c02e8595ab920544b5b44cb85de38f47038e75038e132c2ba84f10d960c3c044881d102a1ff441297170bfa180c20a97351c59132e1778e071c7a39d40e3811f28a6207440a87fd063215d427886cb2d865c5c4128e2d082a17f439740f98016411407c818d03ee0c8c3e6833d07f5063608f856b031a3aa418c96c31e8a18446d781df082a132c8339716831b03c430e811f0b1e326464a803f0aea13c4b8886cb04c224fc280886f20ba230c45d833b06720b343fe88c70fe62094b8b8725031a1654623c1371ffd24fe36580f10c3a163c64c8c950aea13c433986770cea450c74d841d2e2e21cc3fe88bf112e4d5427f458f807e13c40e290e30106454440a8819118e203433b93370e4903e600582ef189238f470380f9023e0fee3e681f7064615acad7887d19e219fc34485570c8e16fc43640f985de071418c9453103a1ff4b6196312e2d002e822800b01f20fec77f8ea91f5e5a3c5ab43fb87f6163c74492f51dc1163eb7c96d887f7047c1fd8eff1d523ebc18c8b5687f7047c2c78e891dc2054c0e08221873e16acb2a85a481f30bbc70d8e071cea16ac07c830f2d664c6a07cce071c7a59e470d811f040a0e7ca2988192332042c06a80d91c5a035e30b82230341002e82284f107f600fc005832301ae3bfc75495af061e19cc28088c504c2207c3ff80f920bd035e19180d71d12325cad7887d0cfe1a242ab886d04c200fc27882211d3603643f98809206508863e6856b0b6e55aa06bc30f2e01002e01f857509e2047c0058eff1a5e34b46988ea903960c64a29881d102a20643fe88c7117e527428084ff0d3a19dc36582e12d86209407b8f450bfa035a005c58f1d1213c401f811f04c2054c00580d91d3618441cf8c9719323254186857520be19cc33b867501ae21cc40688cb00c24feca4e40d7873e0c34b8b887b082a105c20f833901ad002e0058bc681af0bbc06a80db01ae069c47f821f0442208481483f1059a0edc0c18ae28b1f047c1868261007e13c41a2804505c2528c612915121c63f142c7881d102a19dc33a8ccf0ffa231cb8b8725083e04dc40343fb8aea13c41778e3d1c36381c2b583fb06461f34365830f2d0e205440c8825117e17f4ad7867326190fee1778e3d037e311c625857509e2047c18c839f28a6207440a88191036218c3fe919910ae1b2c1308c252e2e21ec412903b050238b420a8417083e0ce42fe86770cea0fec1708bc7021601040aa893e87f7035406d80d7034e23fc410820707f6100411c504589e20bbc7d18e69007e411405b856f064a027404d8261035200340158f2926da405cb9f81e11ed6036430187f710864d82b9fd67f03fd403613088630ffa0a04806887aa6db50740f1811f1ed645dc06c800aa08b0bbc734803f1f463b549b69045202e4f6c0e3881d103e1ff4b9f857509e21b2c18782e12e2e237406a8415031a17f49b28f6aae7f3b547d19045202e4f6c40e87fd102a047c18c857523865c5c7b59739882a594611190a6a08b15ac2e3973f0ad641129b6c2ef1cd23e8c76a803f0aea13c47948153037e594480b93db103a205440c881f0ffa20348cc805b04e2035406c8f6b0d960c3cb8b88dd082a4db2b28c1bf1b7a) (q (ReplayFast.packedGroup 6 0x56bc7794f9d9f3a5a34b6b96b89f3b1a3419c92cd2d7256ac1888f9c9aa303b499a450b8a1601846a882ef168e380a6a8cd510a16018401f82e30aea0c7c3469495053a05141c8927b1d0a40cc40688e320161f0c76b4d518a1601847528c7118da49ea285c0610a16354417790bb1846385c60f927b863e450a85dc5752222205c47082e305de0c7c3469495053a0e440a291430f86402c7354d518aea4f947e282e3063e357c3469495053a05141c8883b06fa0d0c05291430d1a0b8c18f829d07325254b2187a927fe0514795856b180a5a9c9328f1f1aa253fc7764c03ace20dfa5a3c2e30d271a4c599c5350d8521f634d86bc8a17018418f82e31abe1a34a4a829d075a05149ff8391073220ec1be80a522861ea43e195ab040a3e5c0d094ff1e810186177850b00c221f47868f851c963f1475b487d85de21f46fe8e7f18063a7a43ec2ef10fa43dc5a38c311c2230d472681bf166645425a3d0f71f8a03ec7878817117a020c042850103525b9418286732b4121f61778ef51c664b347c383398f865ae4182951480c3142c27d82ef00c2002c6268d3319a23f1464d406190fa0ce4285857505de2d1c0304cd3861a38025a3c575168e300e01f81532066511c40588090ce60dc645e88c709fe55b439285a10d3617641b840619bee50947048c19183601825a3cc6118ca2c5480580611d152c5601f88e111be238c45e88c7101a14049fe956c86e30bbc35d85f505da060c026813d06e121f619c850b10fa0bbc6fd883f162a4c9a41fc03f1cfa13ec75585a51176231446388132ada1c9402e805f0d3617640a582c10bea1aec34485d70b32194c1038223107d21f61308c711cfa31b443e8b151d460e7c82f8b338ce61cc63e1856b0e624fac3734b1598e231b467f487d85de37ec73e8eab0b4a230c45d88bf0ffa231c471956d0d0224e219cc50b10fa0c3c5a190f70a1e021440c88bf0a0219cc33b94350b420bbc19c96a91c390ce617781bf0e561bcc1a795ab040a4a0c731839f164a2d1c52a837706da2c54599833921752d0e87b84f1007e3f1407d8817117a021496484ff0a02202433b8275118e1fcc39288d5826e4d3243ec50b10fa0bbcb4e82ef2d52300a43ec30f2d71142e43e850b11aa3adc7c285351ab235742ba856719321a2c82291430b86142408f96d11fb20034a5188152386334c7a748d585de23546fe8e111c6606fc041881711c215d480595471c99235601f88d51cfe3a7c0a9904d00b9235646a8b431f8a0c1465b8cb52285235601f8d131a2223541829143a4f6326246ac535228643d2285c87d11aa47dc2855327861a3a8a986c7970e951af629a86bca46b170c3e1893b0e621834ab851f7807e14d4826805f22870b0434586c2a09b14d440488c72ada1a6c34586b8968700fc04290f5102a0b04463956d0d361a3e29a868b0d791a0637d887a8a1721f42858d331a5e41147548eff0d023ebc0e6850f0de6081477f930d023d1a062e185651a6634bc82642e181b20b82285c87d0a1e47dc3478b43192e326c29a84df0a1616e491a8681228548d664b8c9b0d860b6c17684cf26e6599c1b8450b89be325c64d85350a161a0491a87f10be216743dc450b992e326c28586c3001a0b6c1768b45a6e60dc6058837101552d0e744811f073e081477081c30de60d3c9418b47168a1c7434589311686252c378468f8a6a325c64d85650b861a3a8fbc8d510fa47dc9938cd1199a3cd49ed8815208a3cd42ba811f0a6a3334668856719321a2c2dc85c90a124c2400691c319a63bc2993c87d11aa47dcb7c803f02a614d4345830f01122064406932700b517de28185f6a3ef47dc977c8f5023d47de2e185750632528c40a8819118e203429a91f6a5070efc3b692ee91ab21f446a9283266e0bbc6168c2b208a383c6fd8e3f039a30ac616850f0de608149b68e36a66f0bbc99b8c1b183241147048df70386306460d850f0de60814700936d873e159c29a868b19324bbc2dc85c926124d9e361837714a94cde99b93618d1656aa99bc2ef2cf2020c40b88e10aea143c379820520163874731930d873e14d43458b3d25df0efc1db84090d761cdc1ec86aea507551c43e5235a66a450e3dc87f0a0cf0efc5a0504d8a6a1a3ea4f891f0d1e1a042f887b72b4d235643e88d505de313462490458ace1a2c64c85b92d8123561778e071c7a386c0df857509e2047c18c9453103a20543fe86cb25de235264cc5670a6a550a47ac3230d1656ba46ad71710f6105420e833119f638b243ec2ef10fa391c7848f811f8a3aca43ec57511ea00fc64a887d1d0a3a940a9805d1012203c40688c710ae238c392900b0bb23b5c3e187f10976137c76481c10472081c9f8487d8aea13c464c8efb10fa3e940e6940f00fe2054463949d0e4a1bd42ec88250bfa180cb92865290fb3484691856b208a3e5c19187cd2b5e21f4678868911a941162ba8319010a36b440e88150d9609843fe88c72e5e0bf264cc57527ca3f146638f2b198a326467fc3230f9a56bc43e8cf10d124c2c2db893a99333f142ba8cc527ca3cac6638f1f0632528c40a88c70e4a17649f8961322d932566df800a91eb15d41778e691c72385c61f8e031882444440b88e1201639ac030c56b0f86182c49d85b70b8a1f9c98587d92aa9002e822800b016e0184116c02b01f3) (ReplayFast.packedGroup 6 0x99601f84f12016238446f88e3117a231c40684ff0a0255b4a37805f0b521ddc0ac95c904ca1d8a806c0310de63696171868d053e09ac41f4cb18446185c3d090a6986b0a7c07086d304d25582601c60b226e1eea582c68d0e612c0e01882df053e46bc1d682692e264dd23ddc60b0ad6171cacc891f0f921eea39fc06106fb182cb7e418f810a205c07d40618aea13c41778061016e0df4582818f1c1e1b2c2b78325013a41cc71c873f283a078471f92471c411cfe7198e0f04c238dc1cf830d20be19cc80686e911861f0c2d28e3e831f2c141be8061016e063c39f8cb1195e15bc192809b013a0034581941d18692c0e05b832520e63bec2b7809b001a003c04e8caf19623be461a830d0ade32bc65881e31dce1074b8b8873117e232c27f85010e4a168433985d90dd21f246d2473f80c20df4582818f007e02dc2ba84f1064a41cc39f856f0d96098404d809d001a2c0ca0e81e11f4a3d0406c860324792c0e05b90731f2e0c34b3f92948e7f01845828325016e15d427886cb0e7e5074b95956529520034581924719c2339461a4b039a6e34e461a473f8e7e018419280b7160607fc2b7809c960701843ffc325016e15bc04d800d2cfd1cfe030873f06fa2c140c78261007e0c9405b84f105de15b404e81e318060c3479f80d90fe61ffc93e88bb11a21684280956d0e4a19cc34d85d91605300e287834f180603845414c038a1e1bcc1cf928314f9063e05b857509e23bd4365856f064a026c04e9073001a004c0d48f812cfe3cec06c92471f0e50747bf8d131a2215d4278850f0de610749e185fd1a12246c2ad80ab20521b4c103818f1086598c60152959f2e132c7a04c359a12059eb3f93b7123640a40b381fe8ff3402c47088df11c6231c406872500ba054427882611b561fd430187f898435a0c17693b6960b018458280b70ade0c9404d809d2d1a0034b9f4c1d91c2237c47188bd101a5722582c061016e0df41778b05186a384460e92551c2d3076a0e8e15061a1b2c60e8c210ada15d42788325013a078c70691f9883a5c5c43987fd117e225c28084ff0cee19d49aa4c3580c22c141be80b7283a15b428786f305de4a0c61a9295187630f48fc5295873e02dc1929207861a29f261ac56d186230d48fcc3250f86026c374891f0026364e33f86890b6e21b2582c061016e2c140f191c6960b01841be8b051b26495405b941d1e123c7c7768325061a107448d908714fd364e39f8b150e7e01841be8b05007e02dca0e89391b26202c464805f2ada0b0434d86fb064a0dfc1c2833f0c16342489b86bb20fe19cc65a8cc1061a21ba6c9c8bd160f5b7427f4b058e7e00fc030837d2066202c404880f105222f446388572ada1c9434d85d927ae00fc05b856d2622054c05b941d0ada06a40f18b05064a026c00680ab040e08e425d838505da182c6849137240e353467b91771b352c160a980b7288e13fc33985a116070bbc68485f50d760bb40c1483f84d24d8a39fc73f06fa018405b84f105de3bfc71e8f851a6600fc0059073060a0c8408f84cb252a3d12265c26109951cfe1be80610e7e3344786800b107e02dc581483f80c202dc39f8cd106fa3c3400590730642047c1829085005e15a41778e1b199a078c778841d2e2e21cc46587250bb2182c9d686510f3a0f4a39fc37d00c202dc41f873f192a2c0e842907306424a540ff473f86fa13ec62f8153107e018405b82ef0ade0c9404d800d1b26002c3be83ed07ba1cd439f877b1bce060c2eb85ab16062c1c37c8b049b273f64846967f1e9d20fe1be8061107e4f5c64acc951f99317e1778e4b189a002a41fc06106fa02dc192856d013613ec00680ad067e246c684860b226e002c6ac90291b250df60308371816e41ea030c37105de0df47038e89007e3aa40a98061107e480c76a8c5f0ce6511a2cfc0ed0b3d317e030837d06e2317c7544d5f8816575262fc2e305de381c7448153007e1aec34d91f9299120fe1b8837d1d120bbc7038ea91dc220fc9c28ed4907f2d1c030452b844619521bec37100c2143c379852b06fa317c41f4c63a916206262fc2e318bd20fe17796ea86fb14ac03082e306e215d418f80451abe1a34a4a829d075a4ffc3d4883b07320df41a180a5107e3f143658c630ad656bcb53811f034e53fc7784c639f8a333c27896f91e6a020c40a8819118e209440688bf270120fe9ff96ed0ad656bcb53811f034e53fc7a2452b80c20dc4177852b168e39a2295c06105c60dc429586931e5114ae7e283711f460dc40308d2f1a6649ea285d2cf00b90dc6295850b00c215d417783711bf6318c41f4ef3867e41fa41fc2ef1bee509470443718a56142c030883f06e2318e171850f0de6317e18f868d292a15ac14e883b24ca0df4369967086e315d4278868d06e2317c6318e8b298a1b2c47088df11c6209445e93e286e300fc819880b06e2202241fc061217620fa775c6170446194a41fc52b107e142a295c50b05de01847758ef321ee14ac70e90bb863e3e763e194948a573bcc87b81bf22a219cc17182ef063e357ca4a93ff053a0eb441d837d066202943e195ab040a14ac0d096cc9de70bbc707831f0d1a4b3471f96a92b5e5bca775c03f1f3a43dc94f80fb102e22f404180850a0206a40e281ad060a19cc17183ad053a357ca4a93ff10760df405281a11dd6))) (q (ReplayFast.packedGroup 6 0xe448758d75142615b43e18af929122f92509d6a918f9283e6b6857707260e445078b7715ee2cec50980d3044605dc0fd4a1387aa0f8c8ac80b30305283e305845307aa0e541f18393072e1f0cb7e8a1315fa060c03480650041112e68b843f0cb636343058d6d07be0f54275857707260e442258bdd141215ac3e196fd0c8a2fbc5e18459141e2ee2225cd17087e196c6c68d6d142e182c1ef83d509d60e4c1c883970ad61f0cb7e864517c6112c5d7808f26d607ea50bcd17087e196c6c6860b1ada0f7c1ea84eb0aee0e4c1c884450886111c3e196fd14322d645dc8bc3141f023c6bd80d2887f35b41ef83d509d615dc1c98391087e2f845f68a17088a110c2238b5517822c0c5fc443f872a0e4c1c88397087e2f7c507845108a6113c5a58bf5177a1f0c047820501a600945a0c047004110fe1c8843b088210fc21e8bb5168227fc5f58b03811e1f0c0698205008e009489248e9986e1c5462c47f9862202246128815000a40fc004448386460b8c346949509060a723c9c56b26121f2437447638d1221b22c7c0e5085a4d92286c8a508bd0fee2ef859e80c347bc1f783430161002e030872f05de09940058dfb1c7a01842c782ef0aea0fec71c8c2d185614321fdc2ef185630b41fd88212d3a0bbc71f95ab0ce643eca1a862922a1163e0308c9d04ca0bbc0058dfb00c215d42788e390b1e38ccb7796a91bf638dc71f81d1011220743fe88150d965b0cb8b88250f2638822c7c2ef04ca002c6158c2d19620182005cc5f2d1a0994030850f0de6002c2c78305176200c46d2458f80160994751826518e231b41828061061a3a7c018868d05c62c0a005c26500c203c400585910a1e163c75587631d3e09847528c6b18de3a8c01f857509e223a4280893f0ce63a3c3fc818d90164bf40c648e9918622ec3fe91c32b625ce474747f989e221c46d595b10f2717f43c9418d919206322c7c00b04ca0184078858f0ff2164418281f70f9a545419e8d2307f51fe66368c7107f5163e00582650b1e01822c8c03f0aea13c42c8458f8a1e1bcc2c787f9186a2ec23fccea3186a0c3474f458f807e03c42ba84f10b1e164687a8085169e205440c88c7101a55b4392805d0dea04cc200882502ba1644312d55d1065163e078857509e2143c3798ea318de31ac752856b186a3a7c2c7893f1d1d163e6d788e9082a168416c9716831b4b2c35d400b801609947d18ea900c20634410858e80170994699800b1f09163e1328faf1a6234b4030858f023e3e1468d80310d1a0c7c171829f04ba0c443128088831b09947d18d331a5e018428786f307f630d40c68f8484cb1fe41328c5f993a0182132cca104ca15d41778c5f19a6380c9f28e6a99a701841328ca118be40341778cd321ee393418782ef010a207440c87fd117e140433995ab2e665c5c89f8617044610546874cd384ca328462f8061201a0bbc7048cd31b823804a6288e109e236ac30194bd1bf13706177830d1bf9334e1328ca118be0bbc7048cd31c02531447088bd2d69334e13282ef1942317c030900d1c1237f4a6288e111be21c421c8e090aea13c41308dab238656c42fe87931bf1317e03082ef189a312462f8cb180620b8c18f868d16070a7c00f81491605328617786f30a1e01841328c35194232c4b4a856b03ee5a82658c2ef183630646fe83fb19a53286177806104ca328465896a9188230fc1fd8e5c99630bbc0e28cb1187e300a658d4352db64542650c26505de018460c8c1b0f75321e344943e986b15ac01882e3063e499460ec68d115b1b4c41fc83f053d099613287f98e5e018219dc0b701f109960308c9d00c2099464385750ff24f9419d8323104222b47e7803f061e021487a881d05821ff4b8c965c8677321c2ba806104ca1fe49f280f1069e30748008dc106753076132806105de15ac078834f0d963074b8a8dad010a207440a87fd118e56ccab6833b0df649247e04c1d8a1e1bcc1a7826f00620c7c171868d24ca307461a47f9807e03c42ba8c8d1916328441083fb1d661fe476b4ca18aea328476b900b11c2237c46387250bb23b242ba84f11b56470c2fe8e9704464d2c8534ca18ad642ec7598ec9061a00fc2e388e91d2e1074b8b8873101a232ca3c4c95a4361b02286c56700661a2c28685c12d81321e0308265190e325464ec5672535321e1a7826f190e3074410811e990f3b54641c6990b27159c945433b8622528c40c880d102a231c40e87fd007e15d42788c1d0e4a1454829805d04c221ecb8b87790d3e0b340a887f3067610742c98ffe983b1b2c01f85750622528c40e881510321ff4463880d2b2e527402e87770d3e0544825833b082e0bfa5a1c02b2905099613283230d9600fc2ba84f12d66140445d88c5118e209440987250bfa017c2ec82c12d065974052865290430b8cadf473f807e01740a592fa84cb0184132872f816e08b2132c061069e1cfc91e872f04ca43dc5a1818f06223f1a132c6cb0aea09947678c83190e3074805426581e21b2c2ba8c9d2016099447088df11c60c3443888bd118e470c40695b32ada1ddc4104c9d81e215d42788eb91942327449f8cb11d3924fe18686cb23f11cbe365803f0aea13c408f893f2da2346ca5193cb102a20644638825101a22fca4e877727021cbc7ec493f927e3ada91ec061201b143c3b1c31f2019) (q (ReplayFast.packedGroup 6 0x402c30188e111be226446386c50a2a1a6cadb4af191ea2bc42798033224a00e457d8391072e172c094814b00ba15dc1328ca70ae2202440688c711c6402c5818c9e95f700cc1c883970b9604a457cc12b029606a49634af189e600cc892803907263244b288cfd035a020c40c880d00ba052c57848f589e60e541cb8af915f632446649111037e054c94f8819103600e4000919910ae008401a8d53178e368c47a8ddb068e586c05848f5992215cc9f288f51ba92bee57c857704ca00fc57d8c61194e40cc1a38809118e55b457ec69b20d52bee2b8857704ca0e4c7e293e519b233541a385650b86182c48f864119f6599257cc2ef0aee306460f8aa7188606fc2b890f90cb631448a585650b86182c8ad82232cca247a54dc22d02aa0bbc54d92a516762bf457d8af895fb0e4c1cb8c9119924b346ea860b26d62bf257dc2ef07c60f540c18571007e2bec63090331016202445e88c709fe4eec2894afb9f8a43dc66a856b0c162bea59dcc3f191633147e28db8953708b40aa8393153636bc59d8c8b19ee182c0d68083102a231c5a092a51b712d061778c3f0aee09942b8803f0a264f746e34b3b87262a6c6d78577254a2bf464882650d66329a581c03f0ae2182c9ef4afd8ad613bc3058af915f633f40d6950721c52bee30e949901f52be62bb86b3154d2ad618783111a952a6e55a8c9f254a0bbc60c8c9115363c8ca624ab5956a370c32d93db102e238495296e31b712ad61778ab518a243dc96e4ab5870e0e4c55a865b038e43dc9ed93e522a2206c2a1867320c618cc3d492a5182259443748cfd060a0c8cb558da2956b15dc1c996511a0e06b40418815118e2be49528ab495f31b44adb869b2ada36d46ea4af187220e5c9304ad18726122a116c22d02a92b3e1cf841d152508b605b822d157f2afc812422d816e0e4c2458acf040e4a94116472f873e366a116c0b705de15dc1ea83e307262a9c397826519fa08b40c18cc902a6291420e8da3283a0c846ea9073223636e2397c57707c20f7c1ea83e31a1a1cbc5538ddb007e02dc17783d507c60e4c0c18cd902a640cc522880b083a21046db9251283a2ad2567c0b7158b02ac55fc00d01f12ad66f982651ba92a9e1778c5904ca310a54dc57719220994ab68ca7134b1a6c45bc34720d522ce1ca839709ea490a457c1e3142d122e30b91c4887b011cb9143a38c2e069a0f2c1e5142d01b601281772c39019e033806d2249055668b83df07aa0e4421e89a518fa122c27588af0cb636343e3860b20ea32ec0df9111103246640aa8a5503ca33b406c95070215055668b89a518fa0f7c1ea848b09d610f4457865b1b1a1f1c30590751976444440a903f037e10e4605874707c20e1c1c9815514ae2ab40f2875b19da135c8cb82070c0a181c8a590d12aae36546be86af0d3a2a9a0aacd17134a31f41ef83d5091613ac21e88af0cb636343e3860b20ea32ec8888819233206fc21c815512be0cf4531847b157e14d4a8a8d74867b1d6ca954155837e22344a5939302aa11ec53041558f8e2b2421c833d03ca33b454580d9037e1d6c18783a31276055492f48af87be0f54275843918fa345c1c9839115462a6c4578ac70f161d6c3d7895f12960e4454d9393158922be3e3847d1b1a071c52f448b9a2e269421e8acf1ada2ad42458d8d0cb622bc3e28ac6915f0e4454d83f307262a8c24a8c7d1a2e36340e38a5f12321d6c3c588b3115e223444f83a521e603c40c281fc8917345c21e89a518fa2b3c55a8d6d07260e4430e848b15462a6c568878b0eb622dc48c4ad18f8e2b1a245cd6d07260e4411b82350f8e182c245848920ea07941828cbb19da021c06c88192332541c0844ab59ada0e4c1c88a9f152a2abc32d8d8d0f8e2adc3c5875b0f62257c4a5939315692b3e68b89a518fa10f41c98391038a283c5678a9f152a2abc223865b156e1f0c6c64acf934a345c21c843d07262b3c32d8d8d0c162b448e281fa95a3345c21e8acf0cb60df46c64acf87260e44551843b1535269621e8d17072626946b68acf20f2363432d93c903b6477c6764acf934a35b41ef83d509d610f468b839307222b3c6c6865b15462a6c21d8aae959f10f41ef83d5134a13ac6b68d17072a0f8c1c98391072e2b3c5498aa3153e25fc5e18237005a2914010804703052b3e21e83df07aa26942758d6d1a2e32ec0e08a0f03c610746764a0f87260e4452b8a55087629624d2c43d1a2e0f541f189a503f241e42b68a17197647ec6768c37030606ac99449a5887a26940f993c8934b345c6c6865b087a1cec3a48cbb134a283c6ba85d70b562b02507c395072e13cc0178b40934b32ec21e8d1707aa0f8c61b818302a6292a21ecd1707aa0e541f18393072e10f45078d8d0cb62b3c0598c3715ee32ec0c181c32236054c6ba8afb15a22694017808f00422bb405182f515e12bde0f9802b15cf0cb488b4acf941e363468b865b0aee1cec1ca874907220e5c63e80d3008e5c8c6ba90f71afa13d46bd80211a8a00940358cbb0bae16acac18be704fa2e8250bc611032d284e0fc87cd065a0cf2507c43d0aee182ca6f8c7d01a643ac2b587cd1aea112e31f864509de594a21fc1f90ada545a21ecd170aee0f541f183911ada10fc32d8d8d089608d41188237141e10ec220843d1426034c8ac8183159e023c5734a138c16) (ReplayFast.packedGroup 6 0x67c94d8cae833f03c468e8155011a31b40cb806d1a420d3c1ef83d509d615dc64c85c3040a283c21e80d280db34740aa808d18da0c5c0cb8087103222fc0368caf259a50d428096db1a6d01b60468c6d02aa347418b8197010e206440688bf033e23d461594350b4201b247ac08d18da05541ca839109fe14042d086732c3a052c8e680632b0234420cfcd1d02aa0d3c1ef83d509d602346368197033e283c951808d07260814b288200833f02346368d1d032e05541a785770e761d241c880d3005200940138d21195e34441cf819f1a6e08142eb85ab167d067e0468c6d02aa347418b834f0aee034c01383df07aa13ac1c983910f860cbc5dc4197872623d40e881b9195e34dc6d78ce0831715c4a12408d811a008c02380b3224a14fc4c1408d83160cb40c5808d02aa2f7c95b873b0e92065c6188c3f060e5594509802b18a2307c2eb85ab1509065e0c5808d07aa0f840aa834f17be0bcc95b89cf2aca2e34509802b03c22ec20c5c08d07aa0f840aa834f17be0bcc0c5819f032e352c4e7c2cb060e29aa0cfc30502aa4adc5ef808d03160d3c1ea83e105e615bc0cb8d1d1b36352c165826120ba19cc53c87151b6e1b4437387c31b62196c53b419782aa2f7c046818b07aa0f841a782f307260e440cb84bf1a220b2c536843b14dd065e0aa92b717be02340c5834f07be0f5427583e105e60e4c1c88a95153e29c4222841d0596283c6888d4d19d222bc0ed8d6125ea32d20c5c34f07be0f5427583e105e60e446158c3118760c4c25f8a8116aa2adc3718ab0811b05541a783df07aa0e4c0c5808d011e065c0cf8c2718560cb42758be31875067e0aa8bdf069e062c047808d032e067c18283d507c20bcc1ef82cb065a13ac4e78cf319c212fc5ac49cf82aa2f7c1a7818b011e02340cb819f05960c141ea83e105e60f7c1ca839709d6273c56589b1004201440518b131632368c1ab8846959734740d581b1198242c46d849cf87260e4420e8b59162e11445c8419f869e0f7c1ea83931a2233a419684eb17c6352a0cbc393072e067c0cb80a10aaa44920c5c155069e0f541f08bdf05e64adc1ca83970ade2b2c88b8ae1004200e402880a301422bf40c58d53139e0c246a5845503c207cc5d849cf82aa2db45d78155069e0f7c1ea8bab0e2a0d746b389cf17512ebe1aa83371ace1b4488a870f0d622f125b6c155069e0f7c1ea8847170a1c541ab8d671712273e435847d09d5062e95b8bdf02aa15bc1ca8397222e2b84010803900a22bf41ea83e1069e0bcc165805f10162024406885d11c60c1c5c28b6d072a0e5c88b8ae1004201441ea83e102aa0d3c5ef82f307262e1c4e780390ade0f7c1f182611eca0cdc3f98673031644546868d3d1bb648ac0ed94c5175d2bf61ea83e1069e0bcc6188c3f188609841838afd20ba2e143398337222a316257ecc31060e09842b8834f07222bf4280867304fa44544748bb695fb230c45d87fd118e414428a8afd18b12b861ea83e102aa0d3c5ef82f3256e0e442ab8ae118620c1c4e889e713d61ac44f693a111d12b865708be5060e0c246a54be595c211540f081f3060e2ec66888bb11a992b864e882cb1a223534570845503c207cc5d8cd6119d2423465a4ae19a220d3c1ef83d509d6352c25f89e4959705541a78bdf07be0f541c983910056022c5c684eb15c22b2c68e8d1106265102570c34f18620c1c5704b8d87260e44571c7c5091d2b861ef83d507260e44275944118752b2e0aa92b717be2ec41a783df07aa0e4c1c88acb059632d488d8d61142613ac6a5830928812b2e0aa92b717be2ec41f183d503060f841a782f315c232d488d81531ac22b2c45781ab19d12b861c88ae104c20c1c82e8b110ce608cc5c64ae195c22b8c031827f24752ec61f183d503060f841a782f31a42353461f8cc505962ec40a98dc3159622bc0d58cf697c712fc5a44be1883a33da5efc32b005a2f761ca839117831a341514bb183865502434c8690c652ebe1f183d5030634dc66a8c5102a64ec255bc39307222a5454f8447156d2e4e62c82cb1acd2dde62182cb1aa52d661c9839117122e4c0478a7096ab29c413e8a9496830e4c1cb961696770c7c57c4b038f8a21aa244c7c509112be61ca83910d320a8a2fbc6d124b508b63e1886a82ab05541168af90aee17dc63680b7204a34f40058b028bef17dc581d2a11a4d17de1778c2b0bee34842bb800b1a7a1b44adb869b2ada23244688817117a204c041808509fe1404829946f259206a447a83050b4219cc160814b1a224b8c6574afb902e22f440992c895f30554177822d185617dc6908577072e003401c80511a4e002c69e834715f231b4368870f0d3655b446488d1102e22f44098083035223d48ba8cae95f30554006833a8bef17dc578c0b7256517de1778c2b07220e5c63685f7001a00e40288d2715e232bc2e58af92c392bc62b888f501062a6e40a8819118e203435ec5350a2a5cb402f45f798da13cc1778c2b07aa0e541f18397004200cc0c18caf11ea020c40a8819118e203483e8d270ae255b4a0690530d36176416085350bee1af247ac1a9039a06cc69b8a1719c108b60aa822d1536552c47a4aa78b42326247ac4f305de15dc1c98391072e23d4019912500722bc45538c432ca2309c2e5812915f63144889860b0bda494a57dc57109e2)))) (q (q (ReplayFast.packedGroup 6 0x29e6570806914f12bce1f08a9d07be0d34b018062959f07b4a544ab780c60f841ef8051069a57f254ed4491502019c55b806307260e445678ae1153a2b8e0f6832d15c52a765408067156e2b3c57083d507c20bcc1c88a9d1aa633244118da3073e2e6254ec6f31502018c1c88af3183e30c461d839f016a2a72579c5710af6238445e84ff0a02238c40688df118e1882570cc1918fa3244aa68c74959f2a040338ab70de609bc567832b183231f46308c91108e24e416388e111be22f446384ff0a0255b42d6902a959f0e4434694ad053a3064ac68c90956f2adca248acb94f21a345654a7980c602145a78dad103a205466487fd207e4b3410d8dd516825c0453c4acb87220c1414e82c1061630dc4238d7c956f02040348037169e15c455983d507c20bcc1c88c431afa354c6648823173250d408191cc95670e541cb84f529d12ac62b586732575285e0ec8a1695131b442b582f68a4351242904a81927a018a53ccda319fa06e4b674a738c06468c31a4a7199764b346c64a6b872a0e44346939a943305f49184a13883a2eb2507c56d239127b606c800889130e4c1c88323091114a62b3852893cb15c4954482396ee35f2383cd6d19760234676406780ce1c1a3a0c14b0bf11c1e2b3868b24e114a634585288a07018c035c39307220c8c035405980060162211c2c116650e761c983910f9a07c424743678f8a0cba1b1c2cb20dd05563e289f8829b45541b0408d87260e44567406d85960cdc5c2406b89ba1222034c30b061e3512033c067193214d428183d500520f8401a82f30d85019e031800d0182483a031c06700d61c1c036806302aa021c989814d035206b40f28b8d065233a2033ca0f084601ac4f2806d00c602340aa8577103a205c44388e100d2019c1b194dd0ae60e721b1c3371be5019e2bb8155011a01b438384230f8a20744438a0f069e0f843a0856b230e0d8c25d847b06ce2a244f682c101a6019c4d9866886c75a2c3834069869e0d8c4f98a9101a6011c892806915e608dc5eb4423941e108c0aa871500d601b4aa396a91b8d108e0aa871500d6018c5078df3073b43dc9528dda829b01ac383806d14260552035c08d02aa01ac38a8a0f194d01ae50c8707011a30044f2843900da018c0aa834f0aee0e1c1c983910f8a29ac30e81e518ce29c459b8bcd13e62a445e78bdb175607dc3ad80d308461ecc1948c61008e257c63a839d224a01ac0348b8f15e60b0c0a6882294e302344f28a7102a929ae38387c5143202344f2806d02aa0d3c2bb8a6b14e30cdc2a38ca694d710e439d874907260e4459b8bcd13e62a445e78bdb1756034c3ad878b08f6011c3d78bd1224a5c8c4af8069004a223457985d725222f5250cc707035228642b5958694330f7c1ea83e30e0e02341f0806307260e5c64f81c303623184634861726c9284e043931303525bc41948b8c941f0f243834649a2a202140d4864893f3159c34586e693cb05541a783e10e0e0f7c1e4834c916719cc7b2470782aa0d3c1ef83d509d6018c046857713ca0cbc38384bf13f222cc27a83df07aa13ac19783e107260e440288d7b224a034c0188ab7152a2a7c84a89410dca11149a29705141d22ce0aa8063097e02341a78577072622cc0698a9f083a122c67e49f982aa1c1c046834f13ca0cbc1ef83d509d622cc0aa80630e0e12fc046834f13ca0cbc13783df07aa13ac2bb83930722034c4c08ab7152a2a7c37186df0dca2ac4559875f088a107404689f920ae319a4fcc06d010e205440c88c7101a055438a89f91413414cabc956c93f3415c61348b382aa018c25f839507260e440138d7b13f228242238a190dc64e6a383c08d02aa0d3c4f2832f00da018c64287071166368c0238d7b2e4615546cd90f71b62541ca1a48b3804e22ca383c08d02aa0d3c4f2832f1876284c3838da294270234642806d010a20644068815118e414cab682c10d3649ba383c08d02aa30ec1a7857701a62794197806307c213d40289095224a00d40188d9b1982446c6d8856b0e0d279604689e5190a15dc0aa808d00da27941a783df07aa13ac1f08a1301a630ec54080851032205c40688e114d6368ca24909494d724e41ae9052942701b41ca8397008e284c0128a6a942701b40318cc1037e284c1ca8397008e29ae010853f13cd284e1c88029004e366c6a5853f22a22a0c0358b8a93cb15dc0aa808d00c601b41a783df07aa13ac1ca839307220e5c25f944117722a044f280d3008e008401296f5040a18442b5863d0ab61b6c395406d811a055403688f586160c24642406d860a02340aa88f5060e31d4046806d191613bc0aa8a13193e15ac3e6886b194e15cc38a94b10d96238446f8825117a17f486384fe942702340368c8b171a06a403183950722273c63080311781273e32d94250b56150ca0948f586160552031c08d02aa31b4185806280db00d41948af880c702346368085103a1ff403681550722018c0cf8d1104c2414469e83c98f8a462a0cfc3290d1a474a031c08d18da067c6908085102e238440c88bf101a01b40aa834f0aee0e440698c2b09fe1404a2f85a10ce634f447a8329053a0f2453e82c1195e040c03148f598560d3c1f083d51a220bcc968963f1a4d067e0468155069e15dc1f083d50a7214d40698c2b206e344417982cb14e501b60368d210ace) (q (ReplayFast.packedGroup 6 0x2a0461f82cb20a6577c6dc43818b8e049a12bc06304560bbc0609211073a30fc6dc85911b8d01a6034838104ae1124966850300c60e541c8850d063e0a8c60680311982336418884dc8a1b01a403182570892140c55a84dd0a1a03041ce8db68a1b021440a806303a240fc0608369073a528468544dd8ae613bc042943521f62054243c61f25b1112603483810a06095c277806307260e441cb808b089251cc40a88c7090e358418884dd1be615cc36596c3104a341c2fe965689bb018c3688db5204e0d1c6ea803913c9121ea398819117e5b2427f44499b62352c18796ca870301a412b8673070206a48a843818ce601a4031838108920c7c243444980c601a42748448890f01a412b8501118a207c55a80848893018c03480c100d219cc12b83850d6e0e4c1c8915115062af454b8449061e42d21c0c3930722121a12bc06307260e4412b87070702121e26e8323090d0e0614d83810be631d463387070a1a09843398393190a5c3c20e905f14fe295c371845b15591c1e14d86730be631d413080630e0e327c0f581f118c23214b87839f20bd1c1e03180c103520a6c1c085f318ea319c031870709ba07a491c8c608e0f0e4c1c88c852e1e107453f8a930dc62ab422984e9153d17ce1e3806287030da4031425780c60f841ef83d507c60e04192825718d20da630b85f284af095c286829b064a31d41918c8507260e4420e8a93154a09f453783690a8d17ce1c983972cad0e761a3886684af143414d832518ea0c8c642830500c6329c2f9833106d621ec43988bf04360e7412b45f390ce018a286c0c100c50e0614d80630702143498e856f03ce032c0f681d5222a33646db8d0b011a359a286c38100c63034653438180c60e041e3c0cb2be603e21c0c29b00c60e4c1c88c7509d256ac642970f28820e0443988bf073b30042b984ef00c60f841ef83d5070e0f8c27f85a10e56327c2d28c61127e074c63443818d96492419880c107010a6e1c8808b863e5a4a034c06715022214034829b0e2a0e74346808b078e329a045c3950722022a1e3c6d100c652b495e8c9f231645c43ed95b50f521f1425d871118ce321447a8331037a10748f5850c873b221414d8067150201a4031839d25e20c2c3468819117e50d42d0872b18a2169460f8173006258721cec29b06160e74540888500ce01a414d868d0e2a09bc0318085286a17cc40c85a1101a0f1c35a852d2466376a1ceca81110a019c034868d07220a7455b8305073917cea1a8085103222fc280875d101a20544638a08873b50d42d0872b0d865ae42968cc9259a375214dc0671502221403485f3053631f4031868d156e0e7465d9435259a16843958d8c8be730dc1ca83910d1a17cc63e808ba0f60cac98f808b054517ce34682c100c60e74042943521ea20642d0803f101a35f429683c6873b0e541c8830506220a8c6b68031073a29c2034c8e907aa0f8417980630e0e05cc53c88230e2a17cc6b38c7500d25ae441a8d528be7018c0b98a790be6329c41a8c910ae2575a41ac52d2c8117ce165806302e603c4115839100d22bcc96891cd286a43d440e88150b42000c01d8863207e049c82e82810b6a06a40f581d307ee20cc41a888b2a5217cc00083871822375467e946d083249d2411c06302e629e4078822b104631f46be806915e650d42b88591102a2064463880d117e1884280470787aa0f84179806307260e44383852d10461c5436186c10ce61aa42808b9319b2359c4628b95103e0e7c5798db715c6329a411c52d00c60f841ef86c30d8219cc3548501118a207c5798c7d069a02d499e470791d20f541f082f300c61d1c41186af1532351435d86730a02231440f8af318fa486405a8acf0e0d2a663a383e10d5e1c546b38ddb20aa592c35d48238da223a439d87491532175c8c591710fb61ea43e284bb0e1a1a6c4118571007e2c542bc956d1192234445388bd102613fc280805f1596363482a8d60959716ac3148cb528c23302411c3d507c20bcc1c88cc91aa6208c6ea8da30b560e7c5cb4a9980c615ac5df87c30dce1bb433983050a0222ec462881f10262bcc54c8d45196a354c6a58c75007e22bc02f8ce906aa1074aca4a998a0223144098ae115320e7c5e1905519912a666b690551b4523a661b8c3111d251245658a9923152b86130905e9533307c39d874907221f0c3e285d718a230ec96685ab039e0c4c1cf8c1915322ecc0478b3e9597310c2b8806302e629e460c806915e650d440a85a1118e17d42ec85110d3648ca53cc391072e00acb024885950229e457c88850ce62b2c2808ae118ea231440f8af295f31a34442c39507222be40188ab705460b04182832b110a30dc60c8085103a221c1b08331066e31648518dad188522160318847156632446be90f5110a2bf601c83312bf92be657c8acb18ea01a46d692a51aa52be65658ae180c62b840348b4f1b5a2bcc2a2881d0ffa49241988af900c6208c62195fd007243d257cc21b12a92b8660c8c7d15c20b2c1838885066e51246534af380d20212565c06307220e5c0159606956f0e541c8803105410f462b783d085370e541c8802d06560a6a54ec329073922161b08883110a221c438880d11ca017c2bd8003208129e65408a9d156e2bcc53c8acb07c20f7c1a68063072a0e4460c8c910d1a211c16095ff0541) (ReplayFast.packedGroup 6 0x463430985d683cf210445e84ff0b4a168430f86291e26079caa48173005604947aa80d524ea2f4444c4b418ae200fcb718b4111c2237c47188bd118e203427f940d00be168c09984012bce176a3c4c11f0ae2394401f8d6f1ad63e2c60f8f1318223f9487b94c50cb63af447088df11c62d040158903117a231c406814b02a213fc280949d281a4e042d08663220e3d540d895c90c661e248274c119ca23e2c60f8f13023e171c6088ebd01f6205ca3297371ea9307e08f8571284a3f147f28c199d7a30468ac8f13160e00fc4628813206644ec7c54c0f804602cc04d4c0d808e47cc03b80790b3a04f4a7e4c0b851e2f02251c6fd09461dcc4b187d4889715ac30587c30895177e2b7854d89ea182c2ad893b0da616dc2e2886c867f5bec08542a383a2426a0ccc76f0545051e61e8c3b016e15bc07c800d002600bc9c48e5d1cca13bc36580cd023e302c0cc85fd0a9a0f1c0058e5f12824cf4a31859d0ab60cfc0a382ed0d861a242ef930a8a9b02dc066856f069e03849c880f88333209445d81991cbe02dc07c800d005600bc9c48e151cba399400585a524fe398a0ccc54d108a225c3fe8825117602dc27a805112824cf41988c0d1cba0664182856f01f200ac70a8c3d1876169427f85011cc6168433996de8333081c92482fd1c8a001412e9259005a00840d481990322389a606d0732aea0c149248e44981715cc2b88e65299a397a600c1b724712fe693b86a30d712fd63e189f897df196c730900a97d71f7c25a865497cf154c9e74be58eaa4e4c9b4894892d725ac9858be38f7e1a24374496b8dd61bb4344867f2d311f467e0841d1e9919b6336826c8e371bf43e8871b126625aa1c1d087095e0e0a5f0c3e507ae0bca5eec4f3275e4d42112c61727ce4c5411288e927812f6e03f957b22a229e440a8819118e2034b5d949c97af194c46395c297ab1b44980452f816614ba5e8c2f90fe92f3e3ae869f0d3a100446c407d8b861594305891f266a1d9403e42138c2e084a5e6c03f168103b62b5861128324fdc00e80ed0b8a4d42335c5c5123d01f62798565275a18fc335930c809301f403c804903010f4e27993a907a52f161a580b08f5f1e2c3d78bc3a87243ca5e0c4092a31131626483c309892ee63aa8bb7a1664e4a342c4f30d0a21b25d9c4f1007e49125d8c0b323f52ebe38a8846975b071c0df8f24867b111c19e452f956614ba132c22b04c90afe16b82be975713c46d54b99860e53d2504c0e51fcd065e0e281968c3315bc504448989be12222cfc60d0b3d0fee30c83fa972f14f48214b95863e52525c9c4032a412e460318d2e884f0e2c2134b8fa93652aa07dd0f701f52cee2ba8b3a971b16a48154b8b841e03044a040cd819a468210ac0b523e64fcc10a4b85aa923d825bbd42124812db6165805e8ec719fc3b1418fa1ee063a48dd025009a0d1c48d967496b31b2c53c4b55a04a47cc6cf4b418ae24f6259fc32b0dd52cee27884ff0a0241549c085a30b521b1c46e455f8172157a59bc5f30e952cb60e8945288ff11fc14f4747a05a0aec3a383ee9633003c00a80789627318c0444b03a4da13f20efc61103be19022c7c61b0b1d2be6059907895e7199494e4ae3a26a439cb194ae18166530a565c0b721092af62d092ea956b1f0c67886448f431e8465f4a9d8c2e13d42ad4a99865a11522e7c5cf27592a06023967e94f749e49804a7989de180c4128815281129c60f9908094db59fc111848b009e4cb40574a6ba0fa003497b4a09865a2c0a4f2c6650f124a7249fc7150ae615f247acb21011e29ea474c1e129b5221602380b0906b10748f588a508b9208e18395ec8e5f1cbc18b83151f811cbe7ef83191f6d04fe01883b1054504f609e813f01551c1e7678e83036e3a522f9c6d30ce1167605684b5015508b62b5822c8a1b1404462881305964f14165905c8a0706e418b8088828716740a180ee89bb00b487244d7861653ea1c0c84910f246ca12bc84110e25b1444c413580c636f207ac0f52ad9031e01a8b3a80d707ac0b9838080d3036413087f710860022033c06900ce018c0358c8b0ade04d46ba8257187e031c992907b159e420c0ea8d4d1b3633140468cf6826b04d41c9931d064a032c0f681d514fe2f846cd425780ae0f841ea8391069e2f7c6a682f3059602d453683d1016a3314567872e826b04d46ba8307061235346cd81ed263d04d698e953103da35341868d9a80d701a40338063026a0c2c1888d7500d6366a09ac06700d2095c6a68135010a20644068815118e20743fe80f101022a0461f8037156636e46d690532ada0b2c34d8d75116e1a046e3425784ae30fc224c02714d5095e2248dc70da204d40428815207e018c12b856b142e33dc54e8d9b083a4ab4a2584d7066217f410391a90161095e2248dc7026a021440c880d102a40fc07880630e761d241c88dc30bae07341b48cf701b200246cd832917ba0034aef82571b722c94596803f28ad095e031920f049a45c209acc0f00c608ac1c38cc504ae00c40428815103240fc4068a81187e13746e1836919ee06ec301850303d2366c004841d255a0004914805d21ea100425082a90269140e1c883972199137603183972bc911262b9829b1aea0e5638a8b4e84af35341ca82571ae90e764d2956c872b021440b88e110322034031945f1b8e))) (q (ReplayFast.packedGroup 6 0x102c60f48938f42102c1c887070222045ca9981a5095615542a88559112641fc814804f12ae050c35d48938e6a499484e4707854e102c2748c348d7b0dac52944d184d20a7a14bc29708161af434682d2852f0a5c0d487a126de102c1c8837b05c62f04a67909d02361cd4321809709a240a235ec6bb028a0a5c15387a10816309c1bf824f00e2060c35e80b7022206a4205839123a254cc0d291ef0aaa255a35ec40b052e06a49b783910c861da4a8c91fd04d241fa14bc4e9052d146e0b9834191260d0484881cd2e150d064498706852f06a43d086bd0aa20a5c0d28111063e533a14bc6bd0aa6153c1ba837903520a9c2058391052e474492c94cf05a642740a287370d76255c8248341025a146c35742978d7a153c1b5837506f206a49b7840b0c86357ca8c811b052e0a2435d89572cda12ac05746bd86f206a461886bd187a30ec8e84c3da4b24204a674c3b986206a49b786428d7b06a49b7910f054e102c35e8c358a7e060a35ec1a90f42102c1c8908109a21af4675960e9863102c18f951894a7293c52e8a5314c21e26154878897cf002c71d46839d5a002c7534669839a3c7a320c5532d490a9e153876d0e6a0e4436184d320510a9e20583bb02e6102c84e82a705c61b0c3608297184e0dfa153c40b213a0b8c153837326de44145f3967d08160eec088909d07221b0c360868323da19042a7814312ae014461587110cd113763bd87e6854f102c84e82e32cfa102c1dd9105213a0e4483f8269054e013c4de812c854f102c84e839120fe09a41dd8111023644143d082a706f20a7c61884dd0a9e255c3604c31a3a2013c0d2855502850a9e92c82a723a130ae3bd84ad2c1d309e254877d0576583a268c4ab09a254cc8e84c1f8496045c0c14c198e6a05cc1dd4c11822e0812449cc11112639ec0de8e8a912706d44494c11839642425edc3bb0e7203ba4abc2b712ad2f46316862b1455255e15e812c907318b43158ac08db35ca43a786d88f43129c25988b90fcd1e263a98d9c8db342e43c046bd8d7a31c465181c919111af635e8db3038a34e235ec1c703a2347a2efc04f01550a360f38a5f0c4e29720f3ca63158618a45634143851a0b4a096c11b2ab503b6208947b00de534a03ec12d1f1603b490788670572342410d807d1ae235b48b2407d9e261b6408f80ed025a3e2c9088fe11b4e483c00a80390286079c7ef8d711ada14d403e8fe50bbe4adc75e45df810207340418a5b102a4ce4101459f82fa4e8a0a1c12d127a3e2a096c59f1fbe050c7f0878903ce04b475e85df1ae235b482c412d82863f842cf8fdf0f12079c2ef812d1fca03b40238c1121be06fc78945df8f12167c7ef81431fc214fc0f3459f828604b47f2856521d6167c29980e08b3f04b47f290eb1ca2050c7f0947d22263af47e28f12828704b47f281430d7a04b47f2859f0bbd1e265e8812d825a047c36cc0ed234114a636c855a8a43122c4ab80ae825b15dc0968fdf045603b429487891fc2309c2904529825a3f7c07693bf183e1e82096c8391e2600cc09685291d7920e60968ebd0cb603b4888881b10ae14e472890f7208e57ec7f0412d8a7204b2294d0f70a523f823d0d4251e251af64d98e5081db1af407680b31d7903b60768fe113661af2076c6bd01da3f9405d80bf1f1643dc08f46bd8f423f7caa587a11fbe20e475e8bdb023e394460c80831032203440a88c701a608ac7f08da7007e1af23d0cbdb0f41306641c8bdb01a63af40768fe5035206ec0e68f551e26084610792e72a6605cc30d821108612f6e5ed919d1fbd2f6e5ed80c31f152f6e41c8ebd0b3e394241cc839023e158e2b190d4907304b47ef85770f43079c5ed412d825a14ec61340ed81da1e843458fde81db1e847ef80ed24023af23d0c0ed1d7a02cc8b081e71fc203b42efcebd1ae235b42ef40ed81da43ac3d040eda2c203b20a1ca6b1fbd03b60408d711ada034c0a18fdf10723c4c0768f55036630423d0c623023e02ec60c4143823e30ac8758d711ada034c8ff87a1028601f42b28a6b01c11e86305821b0f4101f62e1807d28a120e62b58838985743ac0198c2b25ee3f82615c5772226159428780e098333e2c7ef8c191eaa06b46084c198aee0204069962d18323c4a613c52d0a6a3f840f38fde983f15c44d98fe09833306429c8fde98334b347f28c19035206cc05e8f5498334b347f28c11a2a25b6cabd459f8b3e2f6e9528fe08b3f015c0f3859f17a345847f2459f80ae079c0e393db22a255ec40c86730b4259aa0f3c7891ca2079c60c81e7023e15c401f8d711ada2f447898bdb1016232402e940d0296176460888c5103e020c042963303520c147aa859f25c21e4a608d3b909fd2f6e40b88bd2c6613fc7aa85a10ad64fda5e8c11f0ae2079c6b88d6d17a2202c4048817117a231c04284ff0a02503418285a10ce61764b12856b0f925b1a5e8c1e703d6047c2b88d711ada589c03585c70ed22f4428088bb118a231c40f940d010a1764182856b25c25b1a5e8c03f00be0b0402e814b0ce62f6c40c8085060a09ec5e84bdb829615c446595d897a34b8c7da41e7823e3f940f38ebd259a3c4c2b895491eaa50240dd8bda90831bd4a4e41e7823e15c47f2822b09f600fc2788b4103ce202c464805d00be5274a06814b05821a6c2ec85f50bf21aec3b5821b07a2) (q (ReplayFast.packedGroup 6 0x160223bc21b22910b5605b9072851b0d34433411d80ce361208dc393072e17f4301936b1a01028625081311129025e34a8bdc80cb102c03280970142093c0c1811b15ee188c069411b89be019204bc06509be019423a84770142102c16a81830236025c1d8811d051a119423c81e7030e2a145288a8d14fe2a2c3a991d50e350a36050806508ee11e42058643023a0a32050c7890d1a02823d0c5570ea113f687684fc8f1f13dc279854f0c8a175a3c4c0a1081605dc1de47518a9e1bb239bc6412a091cd65c9840321891c863a98780830f061c185830f1f791af618790ac8c5b3f6c1878ee288530a642148e9d1d1606ac7554289804e0a22315d2a5202510a621490af1cf910a60e181b11cf50e8e0db8e92815312ac25480a885ab138403242b985aa0ae4315862716350b565d18ba70c522c8215cc2b916390a36270818285130b542684245adee3bfa0f3c1e70519061e76283071d710286032847908ea1ba2032c0a1081601941f284eb030e05cc16b94ce830f102c050806507ca13ac0c381731075061e20580a100ca0f94275824f0f421af40c38aad0816028403283e509d6093c3d08aab0512102c050806507ca13ac12787a114de102c050806507ca13ac12787a115460284205806507ca13ac115862d052e1cda0c3c6bd0816028403283e509d60a24122824f074618b43ac844d0f161c6c4af89591296227c1dd81870142102c03283e509d609141278a688777127421441878e6e115c1e190f3030e299a1d1c40b014201941f284eb049e2b1c14486bd0142102c03283e509d605cc050840b00ca0f94275824f04560eec3a6862907462b2235ec40b014201941f284eb049e4dbc561840b014201941f284eb04964dbc321824f15820a2420580a100ca0f94275824b048a1e849b7862b0d7a2dfc5f8849d030e11343c590f31ece228ca99896107761d3438d46bd851218ac20580a100ca0f9427582450f424dbc3a786bd049e18ac3a795251292236c550871b889a54aa35ecb6f173a12740c3844d0f162f0ca9542898816028403283e509d6092c127936f14ba102c050806507ca13ac1258289049e297c3d487d30456189c53083a38f020a5e8ca865e8513028403287a108160f94275824f04964dbc53187e50f1e23da143c9bd004101961d182890f1201941438493052e30ac3d0936f08161af4a8c871b0ea21c845b182930e691c869b7871f0e421d443a98b5f16b6127c14989691636252ca89478f94ba1d4c530471b81421af441d83a305121e24032828709560fa461587a107221c6c893878f02ee034c29d82a70b0102a602380a890731bf4a01478f9126295a38dc065050e0e8c144878918562dac3d08b510f1e0a5c59c86bd09260fa4050839112ae449c5b3871b0aee20e4160873492af2d4459c895712c60c24598496398161cd24abc07d05ea2d9c598835518162c7a3a8c7510eba2d7247bca5714c2224e3378a6490ff159c911483994c22c7c03780d28fa71d4c3ac8b688f13092ca5c47378806115a144c40b0d7a2594144473596d62ce45b38b1f0dfa0aa41aa887e8e432d4c5a887d312d2252c3789513169a0a4c58b43a3850e12ac3d0936f074615440d181a70496441408b8bc10eda533c390893b04091c8604a870785d20eb21d1c28709561e849b7870704962594882811717821db4a6780270e42304439b853f0e421cd412483ad07451cde147947b01351cd658c83a28e43184431f47078f420a1c25594048cdf1e044b1849e871715bc373406583520a1c25587a126de0e2c03295330cde5c1c8e8466f8cde1af661587e68cdf06a42058289a63e5462032c38b050e12ac61587a10816533c0c180270cde01940d48d5f299e501415381110682027c14480210aaa1952337d4cf0816060c01381a91abe5014153809906810e2e26a828683cf06a441c81e685a701f40e881bd1d250ae65d0862d174d0a9e2a88654850f102c0508286852f028420584a9050f13ac60c960e82871cdc136412d8cde14b435740a18142153c205889302220a1c0a1839105de0a5c056824f06f6060c89c812d20fe0adc35d42978142153c205889302220a1c0a1836f184e1aea143c2a70bda02842a8804f185619420a2c31125590446205811117b5028605094710816427439a839120fe134c169870720521aec4ab85570dcd02861378c1f052e0d3c9b7838b01420b8c39040a18e0e0444050840b072204b40a1828704d2051483f40a185c609bc60f8297069e4dbc05091af06f21af2050c7070236102c87780a106e60ae4b4080a72be102869b78297183e09bc15385ed0f1202840278c2b0cad1e261a78a528e4326c44df87210ea6309c6ce82ab13891c864da89b10f1226fa1c5c707183e0a5c3d0936f08162d745a88c3118562dac1c587210eba2d8c877829316622c7c47b960f0efa127c5b38b6512d21be41558967924e1a8247bcb5109520bd459c438b983e0a5c15385ed16c230c46158b6b0f422d449b78b5d071612ac587813911f625b424f438b852e1e8460f82a716a230c46158b6b0f1e17b45b0838b26de2d742c58779138e0444205960f0efa127c5b2896712d223fc47b866302722d8c58790ef02860a4c05380a106fd30c614b8c1f138e09a4027812c983f224c153824b022e07fc5e081fb299e15b403890709783) (ReplayFast.packedGroup 6 0x291c7e48183081e45c2342c8d328bd16fe46396ac87771e2c1dd41f7881a0ac417940e781ce07da28fcce71a5507de01881f7076216fc09544558ab24cc49bd416f8eae2792025c6231e8a05bc79e804b060e3cec1858e8f295a3d242b9851f060a00b41848f3f08aa3d1c57b8ee70af6238495b88bd0b4a3d022dec7110f3e49da175c5bd0d0902e6195915680970bac79d80b91e82012c8a28e8e8a3f05bc79e87150a3d012e0258f4305d63cec05c8f410e6e388401f90f505821a4a05cc04b1e861cdc71082eb02de3cf405c8e8f286a4be404282c7102a206440b88c7117e2384280875d115e1af47a248afa8be40acab646bd85d6012c7a187371c4202e4747816f1e7a4be41638085103e20544638819101a22fca1a85010eba1af48b08f468d7b14040b78f3d19be338c59d902b2ada1af205cc2eb1e7600b40258f430e6e38840b78f3d0d1a0caca56907b1e9202e47a288a38e2a211ca2f82c111c20a7c43893868e6f0bac79d853185d2567a025c2eb1e761cdc5cb873705d63cec01382e900963b347a4853102de3cf47a287150ae602cc9208e8f0d363b347a4816f269e3cf239bc16f29223d1439b80d30a5a3a3c1758f3b02de3cf46728ce1010a2a0c40b832911c2228ca2f92131e91228e10091d114b51cde1758f3b295a3d24a488f450ae605bc79e871528be2394496852d02de2ddc79e42eb85d61af63118f4485d71af47a487371d1e05bc79e9313103220341758f43117e1b446728ce120aa388429c853f234a3d0427f85a10fba473a175c16f1e7a3b341758e2100722db239bc7371e861af4a248f488e6f15c435e8f490da205bc79e87371c42415440488c7293a1a6c9d0473799ca3384a43414d829a2e6235ec6231e8a05bc79e85c1a8be0dc6470887117310a6640e87fd173105be0b782ef1c4105be1b8816f1d1e0a647a0802f0ad233946708325222e25ac34592672b5617040ff437182de3a3c14c92551e810a660b78e8f05320dc228fd4ad1e910a6614c816f1d1e0c942b7967719ca338405b80f9001a00ac9c48ee71e92002c7a1933d066221ec43788730ce622fc37484ff0b4a168428f8f46853305bc74783250ade0a6435e80b701391af60b78e8f0d7a2e5479d830d2d0a3cfa35ec6bd0d1a3cec18687368d7b1af439bc7c51e7d1af6192856f222a10e418681ff1e76188601882e30bab0a7c26886bb025a1b0a14cc16f1d1e0a640fc8f3f061a0dc61b88f3a853305bc747832519ca338488b931f00263cec1868f3f0f9a30146c9873682df175440b88bd010a0c140b782991e8232cc3e683111e7d0a662ea8817010a1af4864416facee3d142ea8817010602040b782991e811756b3b8f45010233843108085010606a44518f4702de1752451c3050ddf15ac55a462190161bbc7a096771e8a206445f850109fe23249528f430ae2002c31046ef8d16527c14cc6bd1e7602046728ce10a6a4d248228c991dce0a640fe8f3f0b920e7c1df8b3c8d7b3394670927a82df3a3c7a3816f010a50d440b862911c25b8c9528f4282df3d1c0b78f3d1d1e10a48e888210d7905be747842923a206a437788e1102e22f40429313060a55bc0b746efa8be3d241e491d08d3306ec30194128bab0c1430e80811e821af414c8ce523a2159ca9f86990baa170409f930b04d61bbc3de874a8e5303fc0ae90bd27251c7e38f87290b612256047820482cb0e44032847507d60fb4a67816522d1224e0cd842e8b6b04c411785b4886711cc21947b18e521ec23a4c0b720e11a56186971689130c249f6437783f252a2151c12502520ec410041d58f5249aa068c06b011a047403380d11b79065e33984fc823715d453c406b80ce13bc063808d023a0e441bb86230116356413081d5192e0c3c244811f0236378c0358ccd006e072c55980891b9a205401f8fc50fe62e4406c8a171a0101ae08d8de30722022c6ac830f072601ac6d78b91032e3404a5196c3255a107440e88151bd60cc43fe903f118e22dc85196c50d3652746e6411b8722022c6ac830f04c2304c277838702360744044881d102a206440f87fd118e22fc9528dcd007e0a8c27f87f30cea14cc6f588b70d36145428b8545026e0c0420f904e8a671b2c2ba88dc8913122408e41d580ce188c08e8391011635642b78325016e03e404e802b199a075468085330912047a299c39307220c341cf8a1283ab188c0338ccd023a0e440458d5906ee031c046873b07aa1d241f188af03aa07846f185d71722060c08f85ab02a60c34575437780ce031c3118c48818f0bbc08e408d823a0bbc8ce811d00ce031c6ac8533061e02140638d5904c214cc187881d10361ff4831808d072e34041bb8de30c164eb43628301083a4bba1bbc0c1172214cc0d6811b0d1632642d086350f520ddc374439787260e5c30b936a811b0e4c046848b1a0102360638d590a660c3c40e87fd11260984624808d0d29224e198834710f637aa34ac815267a3734278800b007e37ac3f980d9199a4a6c2a989ba811b031c6ac853307220e5c34a8de3288a33340468bbf023d1a565688d0103760c3c044881d0ffa1a5491f8dea8d2b1a5443d437786ee2cca3e9c3310a8d1e263d4915e8abb2eac464453380ce2bc464b853300ce2bc42ae8c968d2b0cc4433411d8c460472321c80d0ce61684ae3455d8aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce4270847b08ce25cc0d2897f0852187419e44539322264c4be81b3174612cc4ca878717c906ce09c816512ee263c1ac897912fa264c00c845b088e25fc44980aa827305945d08bc30db225dc4c9898f132225f413c84c912de04e421c845b08a6111c26084a712fd04e65e186d9131e26444c9875b02ca25dc4be8279099225bc5c98953215625e45cb8403174213e427a807d0d2204e436081b30fd22604817849712f506ce2aa854f003a2ce423d846712e60694a8b81b2827305944bb899313222e4c4a488eb128e23cc00f8013003200743f8950309b6138409c44c982ca25dc4c98b93128e43c45ce873512a642ac4a4888b129e24cc201897d1742260c3588bad00fa1a444d78153099226025d6c97d132613e427b844712fe1a2438c909f16991b660b28977132626444be9393128e43c45ce86d888b7264c4be845b12e51ebe4bb898f06ba2602149c7d721b10a4624a87ae82cb1fc45db8ba1052207dc25489930aae153c00980190dce1bb435b899100ee05944be82930872119c5d1cbe50f1625fa149c4a90026006403b8bad065d0a464c9826f17860a44149899112f22e8c4be4bc38aae153c3734bb7976e264a5e0cb1d1eb52ede4bd898f13221d3c5db8a07131a1e044a389232a4e2efe4c586b713052ede2ab870f16a31ad44c14a0789f213d45a84773880a1dca3adc75b0e9e281a5d6c54f0026026459c84c0974f007c0098019003a2604a81823712dd2e8e22c90b4973b13e427a83cd05520aac5ce897b131a265481686f325c92e863f88ba1003202b25d0c5570a9e0dac3764b9d89f213d415482ab12f640bc4c641398bde17b44c289870c4e04e4a33897501e259625cbc0130032426251dc6fb147527c637c89f096ff08ac65c429b853649ea52ec6d514b92dde184960894cb071c5324b6f865a56ba5b5c3f721b914ce2788532877715bcaa9414785de051a09dc44d0775044609d8110825b0adc0964a3d8056441a15fc349057d04d60358134945b01ac6ba40c7818e30da515c5432701281617895d28997217c9904251861a132a0b8c17104a127fe81f95a893fb0c6481d49eb809e45e24efc4ef27951d1e3be87468ff306e43fc49cf8386273a4e8c3112d8527361888c24935f10e44be8979135e11ec07f897284ff27ac4ef89d504fe27420b0c83702c126a63b785d6934727fc0828a2a933b26744fe80ff134520064e689a9147a28b4502813110012da63b385d694035cf408f49eb93d609e413d8a0096cf007c009868d05412d960338dbc96c70c1c4e84b618ef61e548b54b5f8c4e27025aec30b1da51cbe3978ec91d7e0c4c759413581a204d25adc41d2dd12d4eafa933f045e49425a8c2b30d5d2d364c686f913292cfe29f80d296771dbc1df4b398a9e004c04d847b01312cc62ab854f0d1a2cfa229c9811326114c4be4b218eba0b1c46388e1115d104e9e98412963f09841658bb2963b06d443445298c2a14a204bc567012d2c6e74d8e89036e3b8258cc1cb28a52b0e12785f492130c2c78c4891958622440e281c903823a2a46ec9090c691ecea0a921e8f5b433c99a4049805214dc024471f89de23721d1c94911b623ac4a7890b0fe21ecc3d6840708721c9c38f867b01e22c620d9c1b307463b1258cc26f076d2c3e068806b011a3482568c4a906e62b22542c40515092b261279168958f3bec0e58ea4958732ac4488e7d039e3aaa458ce8103863b12448c891175a2994767489199563a8a295c4052196115a255c6170a5510cea45889a879f03fc22883a51122222c85088b1079e05721b7c4ab095202ba0fbc36f03ed066e0cd84b1086512062408c0a912711bc449428f851e5302260c24b22d10dd6206837509d5125e24b84c09583101c23a84ea874f054c1d34ab5a2d210e485a4ab387fe131c86095b88f8314dc3e04aad880a04cca918833107a23cc4a985db0e461dca555d3410a492a869ae80b0935f0fdca8e45b5932e26bc4db89c9137e0fdc2da8103215254724cec105020226724d8c9b1136e09f44e14a8d826252d2222c445150b1d5407f8bb694d31df415d83ee94cf1c3415d871094cb070c0e48e828a0f159c28347138fb645c438989ba94c71b443864a5d8f6a1b9a529c4bf038a5402523c77f0bf1160e2a88582942f1b442b5943122d647b48304a138c1a4182320c3292d21115622a864093cb4fa443f4341843609520cbc5a1032d0a6614c9312836706cc0df8341009514763bf877d0a3925b60d981bf009625b41a0c08101e20d044e2c4e12d1525b60d981cb12da06a46798cf522d926d6902949e92db06fc0d98de900951b8638a94f28db71b6c370855a8c1b18343b1496383e6536a4abc5570a9e0cb44ab86ec92c3153c86a495f865204fa348c3f9177106662eb8691033125663da87bf22d5255e3de87cb22d524165f091d691ef02d4567486981b2180c2d585a51176230481f882d20c6505a04fc56d013d1ec63e695050dce0c14b244117822e533a2d7c8eb11b61ec42d746bd8b5613bc3188901120a209445f86c52502487a349c90310d22262066c0cd254a3f0a066c0c91c8a033408f86931f8e4adc7e086bd1efe1cde58a94c48d7b352c271462f8bfa18ba349c69322763dfa349d67b023e0bbc0a380b720f23c1c684857702a608ac02b856d069e4a947e180e10016) (q (ReplayFast.packedGroup 6 0x1d9c84f81391892019496882cb04fe325c4eb89d51332278404783f7088a26c207ec77b0f2a06cc5b383550482007c27a813900e217b43bd8795036613e403286bb205e2564035806704fe04e427684f507260e1c6098dcd189200fc9688b6d0596325c40589d713aa27744ed89e113a6098404787f507f2162c199849b136203f40c48c4680cb0194371806b00ce31241658b6284831dec3ca81b300260074094835b04820194371806b00ce333418389e913c6040c4cd42418ef60f341ad87c30ef61e540d9827f003a004c094824113622674666895884831dec09c8555003a12140478203040a09040d3839312b10d6e3bd879503662d9c1aac95906a3019c6ac42f58aaa1f6432842ada3b6047a154c1e115cd0a5e4dc89bf139216aca954287848e195212dc77f0be108d687486c2836713e427b81b2846315543b5878e80cb1d945b0401f803e1fbc032801f0fe10196032801f2c8e2562032c01f142a288c27c84f500d60d5c1ad89ef13ce40bc37186b8803f01943f2823100ca04e400f80130032007451287c5046a0e441ea83df13f62b2427583f9134208ac123824d13960a1c0988728846b01945148a23144a155c11a825b13de1c4437e835506a227644f38a07090228844fd82ad2726251c49190f10d421c9c41c425b80ca08c451187c505520a5c206825a852f0bd4032423580ca28a45118231046a0aa414b82f5acfa2562154c4f909ea1bcc37c902d14410a5e206855709f213dc12d87b92862365a12dc4a9144a04e456884eb1342091c20287851396251c87894b2846b01945148a230462155c4f787110dfa365c4ac423180ca04e41b9837913de279cb1482f51415019609c87e700ca0dcc14b40658fce1f6c3f3806513de13d427c902f095a04ee1a682b10d81019651387e7144a1d3c256813900ca2b244d08773128e227c09d84eb081a08c4360413b8272155400f801300320074123824d13960a1c0d0813b1256282a118c4f909ea0f643ed86ae80cb1f9c512854f095a155c27080651342096c37640658462289c3f38a251446153c2c084ad143a155427a814b0bd6050411a8a1b0c7e01944ec862713f60d541548ff3156a09f439a803f288d08c651387e7144a288c2a78581095a1dec09c84f909ea08c4510902f13de17e4127823513b20d54154806b0e6a015c14b80d312ae45a214bc9ef02720de426f89e705ea12cc50542318fce153c2c084ad046208d42fc425b8872007c0098019003a2b0423d89fb150a0a1a11ac13906f6155c2a7806f049e45a4069832d0dd908c634d86c083670e443b4874a827306cc3e18138836708c400f801d00260064a8181b3027258f4b23825b0366260411a81390026153c04d8099090a114c21d8456846308c400f801d00260064a8181b3069e04e411a825b92fa0e443b483a4846b06cc4c0899107fe04e49c98953215640c448c897512fe066c4b9823508a21312118c1b3130206ccb23963d04b604e414b84850462115e08f83cd80ce2562118c25b052e08c411583cd08a604e44bf819b0dc625d44c5849915662642229c13912fe263c96d835712f50f360d99647027210ec4ac839112f90a5e0d99647027213cc14b8a2d12b10f0620e8f5a846308c44c8429792f20d6c4c74231852e08c41e681b302720e965b087ee846304e412d81b3174e119c4b28989130204e41ff8231130a25f422b89750ea625240cd888b12fe10ec1d280f10f8a081214bc7bf0271096e09c87bf03660a5c5d3825b079a04e42aa8973226e13e427b87b907821d2a1e6d63d17210a5e14b87c502710a5e09c8555003a4cac14b851b12e50a5e8e889728487004c00e91f083670f3409c8985036608ac234824326de20ec4b780f113222ab44c385e91305090e00f801d0026006409c83cd130a090c3b381b308a6540c30e897d04560a5c22d4469836604e41e689850ece090c23c87cd08a713cc00984f7003a43342eb41b382720f344c28767048625cc2a780130132114c0d9847912fa10e427984f70f8e26442eb83f901e22ee20d9c4f909ee0f041f4874b07aa06ca1f4c3dd07d213aa229c54f0026090c04c83cd0272155427c84f309ee0d3c27484df2c7a04d44c289730ece0f0489b874a8783155400e879b0f6e06948e84243892e090c09c84692a121d9c22983c1132203c44b7897d12fe25e4202844317710f0609c847d0781125e09c83cd092d090e09c83cd0486125e4c284678232119a121c497079a090c1b5898512de263c4c8897b2a121014251875512f9090e09c847d0486132427583dd07aa2562264c3e907be256224bc1390fca2652234c3cd1309119e3b3845284971d9c5b042438486092c1158139079a26144b789752a121d9c229813112fa03c41fb815d107a254c22dd3931321114e27984f70c7a175a214c9a313810f361e681390fca263c4ca899108061d4c251866f12f625fc2548468879b04e44bb84290fca281c4c78b4d13221d4c3c08947124643c45df8a07131a04e43f289950f060f343ea442992ee155c2148b510e1910a63f28138867b0cf451d8a3e867b1bf437f8a3483670f7c27541398fe2153c2ab8139036611d437641b38272101c0b2c5570a9e1b9c87786ec827304e44c9875b02ca1ebc2aa801d12ee263c4c8897d2a4a0d644a4897911b606cc34880f108a6) (ReplayFast.packedGroup 6 0x15dc341800b0a3e090c7d092cd1dfa0924125c30f1f05092641083111f31090e18280632285090637985770d06002c12182490481090e0428819117e090a124c57700165b2ca4f8fa0848719cc34585011f4109062bb800b0de61a0c0428fab103222fc40a824105da0b6c1608819101a147c031805f00722d12120c577001615cc5998fa109fe43ec2778486833709042bb800b0d960d1c327833120e63e841238ac5048641cc7d0887b10de21cc33988bf0ade03e404e802b0dd2066c4fb81f903c63e6488f804a848f13bc83d8f83061a3e642b7941d14e252a40f08fab1dfa491c0254243a0f63e0a120c57700160d1c1988241064a1a0a120c305010a20743fe887b063e3e0a118c2ef17ce3902104c6d1068e0c7c171959a829b0cdc16583070299077e346895e8367074ca994165871a0e3c3f94163841241da09cd199251904ae2b59515060a58ec32485591561048e3b790b6820b180c89741018ad6077a07ec32f12d501c600982b7057a008200ed101009500661b5932c802700643f880130033006407e89588033155489b40138fce153c2ab86e70032004c08284f909ee1a24358909f146e28e45018a110f16111c5f24019880e0402009c0190aae153c3768019002600740b284070fe1007600982410033004c1c8869b0f8a25641ee95190d1a06cc24086ba80270074009869b003204e42ab84f30f7e1f1407e895916c250c46e4964700e2058a07ec0190a9e13cc86a8b6480e309341b983e8803b004c3d08139011e04143f88287049a03f2009c071020a004c00e812b0bde048a038c0190aae153c27984f700e2331466389590dce1a2412182310bad090e00c84f30aaa331466389590a9e191c1aa8f2a8463090c2a784f91bc101c62ab84f309ee01c412382490bae4af43e182308493155c2a78296848f26741d240718a9e13cc27b82470f6a1f0c3df85d721aa041409c8071003213cc5b28b6122d617b43f783ed07ba2b0c0c14247820a04e403885570a9e1bb43f887e7050e093c256896101a60cb4564424188ea1fc20d9c5570a9e1baa0b1c33d13e60cf44f889f4820b092c2a78a1b0482041451287530b0206cc8b5816316c21e6c514866f1415058e50e81050482288c1ad81b322d6092c50d80190aaa153c2798a270c7e189c1239016820b28943a68781129223ac4a7890b0e9a092c50d8019020a03c42d9872d0492058c51342498e9a00643b28679143d041639d824112b22524475824b14360064513810502c7058c50e4105929e242c1258a1b027215542a78a270c7e0a4c21c82f513f604140818459137a268412489e685eb1d3400c876d143e19f413794c10d850a4e00c824b144e25243a68a1b0b5e189c50e424b8aae153c14b824106b606cc8b582930f36282c1258a29093e25a44a582f50bd628944d0837b880a1e12149c24106b606cc149435b8a9e1602123c01909e6091c80d87151fda0a1c3f842978ece1dac3734293a2d61f643f342478fae1f9a121c4f309ee1d9c2eb87b722d5090651180190aae13cc3be877b2862288451486f91b9106ce00c84f316c901962b896e31e46145200fc571162a15e200cc0650fe2007c09c8019049a01943d08379011e03f609c854f21aa2cfa00cc019003e17bc0328013003a03f41188123048604060b2855708ea1d4207ec06517850066120806503660d5400c80fd146228bc4df874f0f02252446d871b141a119425940fd84820d6c03285550a9e18fc1e684ad01fa06cc1aa80190722091c27c84f70b5a04044e489c70e4225241d188db13861db484f90b708720a5a080c10113561c844d6894911b613e427b87590746269c38d876d213e267a123c01f0ef601942ab854f09ee13d47988f1b21aa14fc79a8e1d162a517c149401983660904256835b079a13d427c8019205e01941bd8439048e0624275840d07c61aea1d2c3a5137d0f8e3bd84f7070f1f6486c4247887212b407e85550a9e18fc3bd81390aae13dc00e822b048e20040d0892b070e0e9466a8f1b21aa3cd438a82939e720a4c37343a5933a265c08189b686f706cc12084ad06b60f3407e80650aaa153c31f84bb02720dec2708f25133a16d4214437b836601942aa854f0c7e0d6c00f81390aae004c1bd830521aa14fc06986e716622b9c3398fc700fa143473141b3848212b41ad83cd01fa01942aa854f0c7e04e42ab824d074a1bb207ec1390026007407e81b2879b01941ad8241095a04e42ab854f07990066032835b048212b409c85570a9e00641e6c24f15920f343768013003a2b0423d812a879b007c09c807106b609042568ac9081e093c3bd854f09ee060c86a83e301a60cb44b54019848200640b480b0874b11ec44a4387946226fc2268a0c86f701943d0435b80ca0a1a1aac355146227243148a3286ab2f445af89be850f04e42ab854f06f21bb20d9c013003a04a40d9917c84ff0f6c8cf424180ca1f9a0d9c013003a44c207ec24d02490196032853b003d019607e80650aaa1fbc3e284c9031244dc4ac418987aa01ac1a784ea81fb019409c8555050e1fba032c77b00ca0d3c035895880cb1dec00f81390aae153c03280730d6e1bac4ac8305058213d41ea83e100ce373462482f306564be464b4065803e03f429f801f0bde092c03384f51b9a1dec3ca81b316ce0d4403584f909ee))) (q (ReplayFast.packedGroup 6 0x1e4c36a86d3075a1eb2206c57121fa502c49c80f5108e198c3ae88e30556203446c840128dd0abe0c6803d055e0ce6016856f064a499417194ad18390abe7c3835b1f010636157833903190f8e19793fe8673004c68c856b00c61f0c19c860d1b2618fa19ccd1900c61cc2157c339031a00f49689055101621c415783e317323ab43688bf487c70abc92a818c855f0ce401e82af03190f360098a88855f415440588bd10ba0b2c58382af0da208b495e830511650ce60c6803d079a3df419c92031f190ce61f183391d410f8e7be83cf86563e721e6c03d031a0f341e7840d24061f0c1f1440dac16480c74f43cf881a15c434683cf081e10a636892bc881f1c5415b844b1d590f3e01f85711272237c47188c7101a503402e85d90296582c1e78ea4881b00fc7c08e9f25e20c2c40a881721ea50d4590930e87c70cf436889f8879b00f40c692b7079a1c543e183e307f30caca4a43e380c6344c7c486d1071619fc15e43cd8ae224e407a88e1007e13c442382c1058e0f341f1802d065653e48ab921500960cac01688710d1a0a7c12e87f501b22ddc77c43e38ae224e446f88c7281a00fc471880d00ba052c2ec8f81079f4ee4a0543cd871e3e04a568fa6871f43f4a88940a871b231c4068a2a8483425c87e418d807a0634120838f071a0e9402b857701a61a2c68c8ea10ace018c29a8c9d193249e477b81cd14b6081486b86e6874b413482a438f807a0634120838d071e17dc182868b007e0e9487a808505822054463887d2ad90e969438e9e871f14d464e90371dea0cf474f81cd00fd0e367558f9325a24a1c7c34241831a00f40318241071a0e3c1d28ea11f1a34649668ef705271f6cacc8292874b09bc02b857701a615c496890551d4a202c40488bd118e140427f956d281a19cc2d0869b0bb217d435d9171081e47cc179438f807a06341c68241071e3a847be8f8d259a3bdc68c806307450e3e01e818d071a090401e838f00c60e946918f810dae092612482972afd0e9603183cd102a22ec1d243cd807a00fc03188c72ada1a6c1e6880b00be0d6476886730d1a4c3c74f43cd902e22f41d2d2f10b4a31c474f8e7d07471b5c125438f86b6582c752438d807e3e947558f9325e20c2c98792d1102a205c87a8b21286909060c6803d0ae209041c682af071e3a847ca92cd061e16421c7d2d105962ebc756438d8ae20904031838d1d423df47c68d191f2a4b343468ef70b22566418286e912d652043da87bf0aa601f43a581d12b12020c34d961110290e3601f8571056e0d6c38a8ead1a7634fc978830b261e249440a90f5286a1d744638355858e22ba15bcfa70dc23a92120cfb31d561b847c9418d831a00f42b782410026346415b42418482415440488c72ada1a6c3ed8a6285eb0a5c92942db8da2298c38783490e1653542fa424180261b442b78063295a344c14b855a831b4adc01e8241031a0abe7d382db1f19063601e824105ea0d542b8803f09e20abc0c686730a02511c45d814b118e55b4a0686f50bb23bac2fa804b0b42180c219418d803e00fc0c688bd27a22eaa157c03d0ae209bc2b7805700c635047ca90551016202445e88c70a02169427f956d281a19cc78185a10d36176452e8af70d7617d4acc814917c224140bc83ef0fe20abc3df8b3686ab24e442380f511c2237c47182cb0eee22f4463880d1f2a34545158baa85eb3ecc7c982db85962eba120c03d05b609041958f81067a0d6a120c03d04820bd47c08fa71f1a00b434688a285eb00f416d856f007e15c4031835506b61bac9ff86d3067a00b441f82c105ce0b5c02f8809118e50342ec9109226e4dca120c2db0ade0bd47c08fa71f1a517c470830917563e5c301824085eb15c41aa82f486b715c449c884721fa502c07a88df11c61d742d58663118e203433d940d28de248409984012d610d56339868d21fa0cf67c487151ef90bd65a085710ade00fc17a805f1016204c37588bd0d8a13fc30f871e85eb0b0416a83591efa00b42ea42d58ae224e487e940b01ea237c471875d0cc60aac463880d0cf60b5481542db8ae23e947d98f9328ba1c5407a88df11c643f4a058663118e20343ae867b05ab1c94a37891702664b5215ec0130da215ac50991ca807b0af4359803c857b3eb40cd803c850f18d4121c5fd17a90646103822324a2012a01ec2431f063e3c1658d291a4a015c2bb82871d4e034c989830b239a207440a90f5110e218c3fe903f000600e4000803b007a0a04141875f07ee02ac05682070662492417d835f0a961b3c24a843b079e06444504287850e004c2b78d2b056f018c83082978c261f6c149c2490d46298a143c2431f063e3c7d6824f8e2a0532121c243063e0b8c5ca819b2b823eb2121cf8f250e3e841218ea706164c3c3398d2b00c61cc49438fa104863a9c978881711c2517c7d686d7103222fc695806313ee092eacc8249a3161ed495f4243a50e090c7d04247816e246a121c02d0ade1a3419594ad0c9e3eb412182e3115a4992121c4ef04de34a46928f8f28be1c5447088e521fa502c496875d066e1b2c832953d11310906474804a8337090c12080b7033602dc07c800d0159090e3798577048e090c3414247860a15dc005857305aa02dc7d086cb048d090e2bb800b049615dc00580810d1a090c7d58311180a3e62121c2410de6) (q (ReplayFast.packedGroup 6 0x11a468c8063242511a6368830b15624c3a22dc22d19564544226c673067911162258571045a32acabd84450dc23bdc9668f92888b3ecc2d58f02885f15c42bb8e351c6e034c1858395286a4bc49878e410b422054339872b1c7e27fc222440f80e6088401e85311bf50cf6174959c845b011cb15407386a6088411680730ae20cbc19e4073845a3e341108f811f2e01cc77d839f158e00f471c8571040a0adc8b8918b0a7e51c459e422d80e6088401e822d089a112c1028cab00c64544abd85a10ce614fc81c8a5a845b08b46fd42bda9825c32116cea1081e0af4197822c87c7004c2b590610c1a0f8a15ece9f1d420af4207cea31d3e39f41cf831311223aac2d585a511862304431882d0216001482f82810ce60df6160959c80e701cc1a9c03d0aee1acc118407386fa01ca19ecf8d045a0ada15ec571081e3ab41b8893880e70884197844d057a01cc110833d061a513a0add1d123cd01ce110832f089a0af4012803d008e0cf4186845b065e0cf41868073065e018c0ad426da0921b443878a6310ee0294259866d27fe069a0adc013008e00940728021030a03c40bb93cd0a7e2ba417882dd02b609b4419873d109647bc5b88131041501ce023804b23a2080420e838516562c9c039842f210e12bc2538b11178a2c8c59483531f29116e009832f0ae23aac7d2845b261e3ecc33986d10dd24ffc3ee88b908d203940d38021014a41243874469809634d410094ae867b3a8c03e8f9706164e9a15ec57100c63df474f8f81057a2d3c987833d0ce6011c36893ff0fba05dc9e68a0522551136110832f0ae200f40318577185a38d471c8e331c6e37ec06992f106261b8440a930f1c8219cc36887310dd21f7471f88b913fe1132233c3810e3d114e2d58630857b0c1c1848f7e855f1b2c19b8309289a180c0039600844300f42bb8221046202dc55f422184420f341578023057a559415782bd1502114a232c013228e15bc830819d23f5114e11082af057a018c2b7939d228e47cc8fd81ff0da250c406782f126e50abe0098221007a15bc15742bd857a0882228c0130ade4cba15ec03d05790e0e3d28434857b02cc2b78013055f41846168063052d08862288221005e4214157939503f2012c875803d1c6a390471b868516ed0abe157853904410abe2288221210a06a48398305005e15a401e8e351c8238ec71f83370e2a559471b838500961a2c2458a5d26f22a42110c4510c9e00f4110845320f615b48fd81f90352303c18294c30096011c83c82bd07060abc77b807d01b21074b8b845790ea02ac422964c8707115c5cc8b771efd0af602590790ada0af47d38f031f3e09841cf841d20be19cc52e872b086a2cec549422188a2193c01e82211c763e3c7d68fa11f5641ec2778f8308ca208a110c45320f6088422d846707063e32233d45f11c22eac232c6031502012a22dcf931f0e11665cc845791a65172110c04700460af47d38fb30ade55948fd8f9f035214fc9df80771e06052c11044539c6a390483d945d06e238ca228c03d016638d47208e3b0c9e11442e08e3288a302cc6168063005a0cac2288e392a7e517c4708bab0bfa29ea228d45d11c221c45d584511c7e2a6490a8e3716ee012a228c8bd0c06169402593ef1c1d1136245804a888f004c368856f20c2183495e44238f520e2a1c1c56f1f2a0e0cab2809b013201f418281a9070a29b402543858d96180c20e83810a650e0e006802b015659fca8642bda0f63e22157d07b1ef9094e3be964e848f4e2400680b71236026c2a9943084832d548b8418d91922bec468403d848e0634031803d03371b4445b94310d460af201ec18d048e0904157803d007e15dc0cd8683061e021487a88150582231cab6869b2d521a3c7d342478482063412386b30d160abc0c6803d007e15dc341830f084643d2123c18d0d660904157818d069e00f401f857703361a0c7d98d3b1a7e3e9c492893904a61c6433995ab126230e47cf892701060c6440a90f5118e2474ab64241848e09021bfc8e111be238c45e880d0a0213fc02f82732ad1091e0c68325045a063419291570ada0abc137819b016e3c0c1bb809d1f3e078c186839f009629f420e94c1070629fa120d2b7007a0634157837f0de609041a78063064a15bc88a8673048e094e01f85710a02511c45d88c5118e204cab6940d04a6017a123cd23048d0dfe01e818d088e063401e803f06fe017c226880a86ff0b040c6832500c6066c05b8d4106fe0e146848ef2889b22f42b78325033602dc7d3809b0b4a00ac78144478aee111a120c0f5108e0b344d292b70ae224e446f88c7281a00fc471880d00ba04cc47088bd01ea211c2bb8447001609047d3444780163eca222d1ad00950abe1578445168e0632222c18d03363e241a38d1300c61c4a157c2af031a00f47c085770412002c7d34433a6e62a82157c433055e063401e8b950f8615dc104800b088908261048b94888b0c7c3468ead1f664b343108f0288670abc0c6803d007e018c6898e9f03363e2445b869b0d4655b403282bd11923e1c40b88bd010618a427f42af855e15bc0c68325007a0ce47c08571069e00fc2bb84330ce6511c28088bb118a231c409956d281a017c09982ab00164e92219c577222a002c7c442af8ade0634192834f007a018c157840d1a463e0493282e30d1a) (ReplayFast.packedGroup 6 0x196c70084bf06260724a5f823f026214ac1978a8a807b15c47048ca305ea00f20a1cdfd02863ae216dc6730b421a6c2ec82da85eb2024463940d0bb20bd222cc1c90362389a211c06303b90d9619889ba83bb15bc26f816f8da250c414b4143a98a238445e84ff0a021d74471880d11be231c32d84f905a904962b7829709bd0286050801d02de0d940c594c511c221c445e850109fe108c22c812517323a02092c01d014205bc1b294c511c222f428084ff0846116423394c511c222f427f85a10ab6011c9e682dd0a7e24d40bb802501ca04a4092802103ba050c84e455ba98a238474986031755119e050801d02de0d94a6288e110e222f428084ff1732108a22cc18b00c6543c22c853f197a416222cc3712989108e2d08673298a237c463818b0ae2108c74681770a7e4dc435c44238316018ca878cdd290d0d9600e80a102de15c41b2842308b23b12211c063081e3644a4343658142018c7728df5290d05be2b884f10a7e108c0c5865b298a238445e850109fe16842d485a302de119c38a836488cf062c03184671d5d0d96a6288e5110e23840c5853f0ae213c4031857708ce39fc63c8c7718e600940bb8047277e1b1c9e689351b520b0416e8e9101ca47bc09281dd1d6212fc1b283312299119e29f950f196e41620b7c9031d7635946b48f1102ee2bdc51e8fc91ea607243018da902de18ca211c5711d723f747de851b0ade51744728c0f230a221c182832d0582529c7e3415f910e55ca050c01d00c6119c0c5865b298a238445e850109fe19cc0508529084637fc72d8e1315ee057a211c5a1298a239c42c88e11206196c2b884f10e2a382cb1c8af71cca072425f823f029628f471886031b5218cc362842289f300fc5e6956d00be056433182ab20561c5446c40a180c6007423394c511c221c40c584f90a52028470f8b991c250286a6288e110e202846ff8b991c150286a6288e710b2239444388e110e2196c0c58af70142396c0afc07d0392057c182838527de38920afc02b0ade15c4278911703b63894301869281432bdc5cc865b18b6315c73281c9097e538c8db94bf047e0b2416180a1026220cc0af45298e6e007227cc06308ce531447088bd09fe168c2d485a10a02239c42c865b031615c427882d51c86393c6fe8c2f18661b1c6d48e1115ee388c7228a3d039212fca6542d585aa211a233c4f90a3615542a78467065a2bdc294880b117a5a6c28044678ae2119c294880b101220a443888a7117a231c280956d281a19cc2ec8569060a156c3408ffa8ab71c542ad900f22ee3bac7bd45698dd21ea42b48ffb00fa1bec186887a8ad31c548078f39062612fc0e0919a8a9f39e438a8e5888cf03c42b785710a9e0c142ad8d8f1b163fec03e86cb27de3d740d7841d2e2e119c4398607117e232c27f8501281a1d7433a93528ab700fc2b884f120aa0b2c4058809278e22f446382610cee13fca06855791aa1fca2aacec50e2a3b922a7c54f1b2214ea2a7c7151bea14eeacc896a8a373f7438a8fbc89f324e447088e310e2203401e851b15ee13e228dc93911c6203447088710a3613e627c853b0a5300fc82a90331e35146e49c88e110e2146c29d80f10a5114ee73c8b991cb114a62b890fd1272238c40688df118e502c3ae940d2cd251ba28fc07d20aa398a28dc93911ca221c7ee8fbd2ae63f1a27cce4d2a9e3c3a01ecec51d724154704401d803a00f471d82ef044113de86c8234885f1b9423e42878f9a1b9a110c2210da2007401e8e3b1a560a0e03187dd046314fc8d2818123160a5ca1b84ed0469088600e8f8f1f5a0884753864f0dc1079e0da804a803b007429c801d03ce2d1c00e8283007a38cc118830f010a206c8319547193a0a1a118c23103cf10bc01e81e71c6910be00e954705060c2c217801d007a3274042881b20c60a1e29c85670da21a2c64c8e3f1c1e1b9c2d081cd0f520a1a27ac64d0fdd01ce9be807289e71c4405282a68027004c29444ed80261b6a274c0132dc10896009822489bf004c83044c980264cba262c0130ec5128e009886c893f004c892449b80261e5a17bc01305ed125e0098798890f004c96b44818026415a23ec0130ab5043e009810e8043004c010442f8506007401e8539085d11a60dd804a885f15c471a86e11c810d4e775804a856f0cc44424283844200f46fd81e78a720072039c0630aee4dcc8a7401d86a610bc1108073007a00740f3412b80261f74023802502564f3433990e90d72038c90b412b8026009402387dd279a0b0487495cf050500760098063003a15ac3e6812b1a463e3415b86d114261b9a00ec01d1f1a0f2415b445b8652525215bc571056d00761e480470ae211a4966845b00c614fc23e87151a323bdc9e689350f8a0b7424086e919e219cc8a881a9003a47bc88644818ae20c14042943521f6207c30f853288fb14fc7ca8f03061605dcaac44699f261b847d9445b8ae2582ca05807f1f2616840d4801d039a253477b41e78ae215dc71a8e3901a60c2c370930f286a390433985a10e561f14a408e3f03ce11ec8b8442f80e6088401e8dfb05de08842178e9f088b0ca4ae6442f87923ab4750840f8ae21162039c03d00e6103c2988e38881f01cc110803d081e11142174231807a15dc1184445807a15dc1048230885f10bc222846908b511d6198814488d3)))) (q (q (ReplayFast.packedGroup 6 0x50342ec8eeb1ede1c547ab44f9a0361c547f642258d1a00fc2b884f10afe238447288e310e2221c406903309f20eec2e0822511d23cb478a95731e3d17061958cf90a763bb21ddc903263e06a46d486030d8a18cc3d483ba89f3406c7f68f2b12c64fbc8008b771ed9091e2b794f7003a018c123865b06560ce434684f91cf2153c62a8e5928be25aca4088e52b32221c2e044f98ae20f8e01f802d06561a3437593ff0da644dc41f82c105ce0b5c02f937317ae2022123d4f704de0074b7188e111ca240c443892d050e0cac98f83390d1a06a427c83e3044a23a42f785c10a9e1c5412345ef9cb2062c70945c18b82062c73c95731cc5170670f95731c2913e698f81a90a961b141dd87a90c661b2c73c43e38ae213c41f1854f1b5238c438a8e2487c722f4137857109e20f8c6d488991cf239646298c4f0c0e1814832869d09fe14043ae929c87c738bc7188e25031638344b195731c4d0a1eb7188e3101a237c46388e1117a108c16a84ff0a0216a427c419b8ad61b440cd84df28620f8c64382868b6b14e476c45af8f8613742d745b38e62321c49d45af8e621f9c33f8c870fae433c49d44478da250c4223403d877e00f22c8cfd10a72393a2c0c7c309ba1cc22b4c3371069115636f84548ab733c437684dd27d618fa295c6d3219d14a6054837489a71f2433544878f9a0cb46594423807e15c4b718065179a238446f8153117a231c27f85010a261d7447743bf80c60e1a1dbc00b1fa10e1e3e1920b09ba1f9c2db83870e610e9620383b6819b033403e439d8a7e2aea1c6c4d32c6d094e1a3825286e31ddc3bc8510867f0dc449f428f83b60394504848684ff50cc89b426d9b8a1c4a0b4c6cf1131028601f8bcd2ada017c8498500807b00f4177803d014209b400e816900c609fc1478c1b1bfa380c82285350ace1a2c94d8c99228638041028a651bee17241cf83bf26cd0a3ea6288df118e0e7213fc57704fe15dc01f94c511be238c463880d2ada1a6c02f82c10d1e002c76c4169803a0284a6288e1117a062c01e826d0cb6018c27f85a1051e007c6fb8c1b068e22dc11d869b0d56019401c80b102d205e49b9428f8aee14a413fc00b1c1509b6136856f064a4454435876500c61b4433f818084db007495b856f064a196c2bb800b016e03e404e802b0352091c73683651e59091e32d857109e2062ca628e1f19b6335c47088df11c622f41c68692814300f4177803d01421acc2bb800b1dc90286031823f0141060624d8180847f0c9412340a1803a13c42bb800b016e3f7473c80f9007e0984006802b1e7240cc40587f501b259fc7bd40778d4617ca01ec03d014201da071c39f10c6466419f40a18792007405084230a723b5c76481c91d7e12fc3978c8d1d6614fc36880e31d0a08141cf87dd234a0cbc5948b2504fe583a071c0470a72323429f86d100c600940bb93bf279a24d43ee90e901c64c1c0108201065e09b20c0d43120b611f2050c6d10ae2018c0c0823f01423afc2b3929b193227e445885a10f522fba050c65b051e14d42b3868b253632641d280a1183629745fc43a59bfa39fc1b2c15317990a3e70180a11d6508fe76b8e091d720e9476241818ae213c495b81810cb608fc7db8e53007e531447088df179a231c0a881532ada503478a869b15ee01f40e48f1515ee01f443889031ae635dc2b786d109be1c3c2fe83310c6218cc130830d24920bec3ac858b0f561fd4366841d100d08fe95b8063047e4adc050856f09be310414b423f8cb6391c01f94c511be238c47388c7101a2164ab690330d363c2457b8fc1039252fc1038af71f821b44387870d09660cc41848f011e9a1f448f541818da239ac7f68fcf20aa204444381810c3240020c0c2cb097e0c4c0a1c36506bd0286a62900520a901de01e8571003a028429c80771d663afc76b8ed90cb61c541b8857c80ef00740318143047e14ac32d8539127e3f4429c8dc9004615bc29f80b3008e543c8c28c0f2aca01dc79682dd051e0604801423f8a723fb47e785391b8a008c2b7853f0166011ca879185181e559403b8f2b05ba0a3c8008181830212fc1cf80a91529050e29c806311c2239c42c8143047e14ae29c8d79290d08fe32d88710a7e14e429580230ade02cc02391fb2aca01dc0d4814b047e12fc5cc90028a5714fc29c80631a9e41620a1c8e110e2406c7f68b991f9d028601e801d0aee02840698143298a15dc06988e3101a14ac75f8dff0ace4a6c01f90331d0114ae471880d0a5641547018e0b0a6a1c5455d452b9bfa3acc01f8567253640cc73f41439dae155429a8aba8143007495b80a1298a007495b80a10cb615c447088df11c6240c463880d0286394c01f940d206601742ec8f15029617d49f785a1245a3d5a0a1c01d0a56238c40688e110e2050a295c8e3101a23944438e471fa200fc38a90331e122bdcab98fc0828741545cc8e6c81433fb47e7901b049e39aa01ec01d0142050c01e4467883a0dd454f41438286119ca6288e111be22f4463850109fe168433986d10ae2018ca18853f0fba469435c818126e1119e65182838da20a0a17ac50109fe1d742d18af280e7018c0a48072828714fc36880632862008c0598c0c807b028400e842300c6050c01e865b05ea007c6ff42f5a98a238445e84ff11ce2164471880d031641541e4857701a6) (q (ReplayFast.packedGroup 6 0x26c12480810a1e01cc0658acf042a0364065931d03522b3c3018067064a03242b884f104be00fc066857f278608fc7e840cd81962b3c19280c90ade0d3c2bb850f019a03841308c1515062eccb818279152d097e7238e5d061a30541cf970314f908567848f1f061a10741438a7f1e5a422443541ed8cb60d920bac65b003903d60f68ae681b700e4907406980d20204287926300e501a6040850f00e624f495b806881370204287809b00e5026601180b30ade55940ff80988137498c1e380db075200fc02b857101363d747a890550596202c4048847117a231c38a84ff0a02145428982db1ef5026e1d480db0ade13e404d8fbd11ee03d42fe84df0a360b5207ac0db1f8e06d405a8d6301b20ea401f80670ae213c420e93c3232e03d47ee8843042a4fcc40684e7210e017c1ae8a9e813715bc06c803f045613c41bf825f016a23dc907886700fa0034198809b060a05d212fd6e3007e15c482a82cb28be20245d9865f118e098c12f890f12ce14522bfc1b501b2098420e87f71086465a27cc03f00ae09242b88f0f1e364154165880b1012211c45e88c70e2a13fc28085150a260b6c79c40db89f20ea402b80da87530ea427cc06709c50eee58e8c0109c201f21d4c24909e202d447b856f127a483c43383a9001a00e4198809b060a0eec7268e1d1cc603640bac41d04c205d21ddc24909f10ea627d80691c5d09268ac824885f3176409bc1730be9045e3e184dd22d901a6040850f00e609242b884f1243223dc06d8117007e01a409b8f151f6e3d5c128807c826f1b2c38a945f029a23846d48f4c80d300fc47b921909e204dc78a8fb71eae01a403e4137807e23dc90c80b500ce04dc17c8d4f1fa23d347e087d127e6085418489ff210e2024554805f06ba139c54f42f984c20c1c82a82cb1766202c06c885d2b1e3d8209bcf091dda3c7c183905513fe202208bc8f72432385c7298e471c5239740e7839f0c06045c4118e6c822f23dc72e92191c52310405a93f3210e10745498a57022e57bc66140db8102143c03988f7243202d4115824909f2036c1dd807d0d9604dc2d28b1d11863d2c3fe830d2d46219a09bcf051dd20c3414340db8102143c03988f72432019c12480db00fa04dc58e8cef042e3d7a09bc067049232f410b8f1c81b700fc47b9219016a15bc09b83a90b4a16ac45d88c5117e204c471805d00be053c163857f118e55b434d8571281a019c27886d109be4fcca188a630bfa421c3cf88250d9a1a8449488fb0bb6162439180db21b222bc93e82f915490ea603383a8826f00fc2b884f120aa0b2c13083071016202440687f520ba22f4463816511c619d427f940d2dc61de409b861f2dce413a2bfcfc9163a3d4a27cc8f7243213c42bf85b5081e13e22dace1300fa2c74712457f9c22388c58e8e4489f302d490c80670ade098427c85a50b5622ec4609063241e003401c80990fe606a406c8e310afb15bc36884df286217f4009861321b24a241c544f980ce308c0928e1e842f1b4410b43bb8e2a211c165835a87533c4465b8124870b22ec2d242178fb645c45338217224d0b9e30a847c850f06f41c242498102143c1e8807281eb03d442382cb050d089638a82d480e701cc298803c83170ca4ade40a18d1a5832039c01d049215c4805803d044a08244708903003a092432d803d044a01cc368953f13f24c042d087a90c5d01ce01e8225295a0afc4738859003a0924368868d28620284701818b1bee01cc6ff86d1286215dc069865b0fba27ac0558207297e0a7c70040a1844a00f4a56801d0492237c463956d0d361b4413786f30142238c406803f20663a14a18868d057e1aec039c2e700e5092601e8225295a018c36b8ca304910dce8b883730e250286a6288e3101a237c46388e1117a196c01f80a109fe55b4280805f0b5255e21c7c5b51c150a7e1949480850f15c442382ab071d057e0af88e4848f081c15b4225844a4a1c01e4225803a00f411282470cb615c427880630aee0a1c1d48ed9191a380c005868d004e0ba475f8715127e1b2c47088e51b52221c74b957304463b244428329033e0a7c14483ad076609ac99692d28753007401e8225048e1a3400e85770776002c00e83bb298a239444388e10316018c1d484f907c63a0227cc22d00c600740c594c511c20eec1d488e5110e0f8c6ff43a990e215c427884f91bee31947408e83004e011c174819f065213441d683a907660a7cb0f86cb066e4dcc12e8da9060639ec20a92d289f315c427884f9297a0ec40cf83391bf113e61168e008777062c705822d1d190a1e32d826f0ae213c42bb803f298a238447288e3110e203481982871db23a1400584f907763b2227ccebf07c71c54ab943bba97a3a5c19cc6cb1b51091e03185771dca002c7628555048e4a1c76b42478d1a09bc2b8945d11c223944388887125a0b54704802705d21b2c19b8bab0e0617f43e795731d9e0ca4123829f0daa1ef43d3825d2821091e17480270d1a328c194819f05122e3c1d493730bba1962112c247003a018c112865b0ade0ce48a28e6b1b8a521a19cc57100c60f8a112c56f044a00748a2857109e241ec34680b3016e39b47358e530e2a15f447088e50776221c71488e92ae63972112c56f228a0074031857109e20cac19c868d044a1bac36284f92016238446f8da9118e) (ReplayFast.packedGroup 6 0x9ec231846108421064b22416f89e208f209bc5a5163a22ec74988c72b864a62071c0690ae224e4a0588df0b4216ac4638e8105f2503205dc0691d5e320408e916d035207ac0ec81f11d023a4c03e839f01b216042d986730b424a14280404380de010c6a18d4701c204742b8850f08963ef487b92cd003a3c1410b95491f7e3d2ca048a7910321b2445f82f48087010c05d806f01c201a4287801d21ee112c72c8187031d010e070806f0176112c1878085103222fc28086770cea038c0428815118e40fca1a85a10ae243ec022811d09e2561472c92cd0c52187c709882502e6085c2fa80430bb25af205dc0e1017614fc287801d089643dc03481870ae250d404285a1102a20642f888c7117e176428085110ce6487205dc06f01760382071c30f1b5902ee4e28a1900fa168418c943480df0384034850f00de00f407180bb1d7631d410b40bb80d202ec1128dfc817701a4287803d01763aec0348c7918ea09e205dc71501760e72071c0e100de103c071850f007a05bc15980691c163b9482a82631016176445e84ff0b4a168409b8e8c82df019c03485af1c16588413140e38a1e01bc49e803c80df05bc071806f0a2a038418580670a1e021440b88e102fa393c72694c506fd05f6042881711c220644068815118e50d4987875d06aa414a0b7c31500de4b44071851500ce01a42bb850f02fa007406990f71cf205bc8c591ad09be1f14372815a82fb03842b8831500de4c4c022930f0cee19d4a1a90fb102a231c81f92d101c61454278817d0c52187c41280430567019c10b4227899a0d92021c5a30b4258e462d81732a9217d471885d90a261444000804324ea1a843c8922e82fb4c4c40c880d062a4c3c33994350b422054463881d0ffa218c44392d100ce39e436887dd18aa15c40be870f0d760cc40fb82c10fe20d7c13082fb050210ec3e2851e82fb1a6c355851127a618e2037c30b01c2019ca1a8085261e168440e8673110e14fc12d806f2b39038e22580e180d20bc407080e30a7247dc6ff40e385e2038c11380e102fa143c159801d21ee0b6a159c535023a15c4287856719321a2c2dc851b0d861ae4159869b0efa4f4c4b585f9060a176404296610a210b6e29a85670d1632642dc85c9023a39646c8803f05b64c22113c53901c1038eaa380e180d20bc475f8fb702fa3fbc2b8850f01c2394c0718fed27ca00741878226847b20944638840844f01a475f857109e202145a78815118e5274a06821b0dea1764b39882481c701a475f80e31f6d038603482f11d7e3edc0be8d79023a143c0708fed127a00749ed81c70cb6206c42b8227060a1cbc3e294810fe21f9c678867f0d1212ec3ec823d0e96081c85f422780d23afc287893d003a3fb49ed881d0ffa35e408e804706ba22141148227075243a49e68f1486bb5c647f740e39af204742b587c30f7616042d98f150ce64b842d085b70fe206a44b58083060a11ec40e881901c601f2178c35d071e0a64178451b87ca2f84a9b42f18a3605f41788dc7070d0bc60be851b06ba0e3c989901b062a20749688e6d1b92371c443850f0a7e011c49e801d00de3524a9b93cd05763cb44428207044604147b7406f808e0b0417882dd26e62214055833100de0d7ca1b84bb2c6e43a228dc35d071e0a641ae838f02fa14e49688c5d18b201a464c85670d1649e42e485b913f20d9c984438f86ba05f41c785151fa10e3e1ae817d071e14562b886e0871f14d42c89547193a1a2c01f8fdd1e22503c40c880d25fa1b0a1aec35d0a1e00f40be838f00d23b6438a954d127a380a1c7c35d0a1e00f40be80690ae213c41c787152a9a019c8698c1b193249e498085fd10450e3e0348571071e415434585351012231c90e949c89f34974392435d80d23acc29a817d1d761c54287803d21a637f401f893911be238c463880d28d617643a0805c84c715c482a925d281905f611f826300d20d740be811d033505f6034817d00c6066a0bec57709f214fc0be8a4716ca09e227cc06909f24b4461f819a89f335340cd43a9840e088c0828f5686bb098c11f835d050724f4368943105050d762b8850f06ba04747f693e506ff085c00e435d80d215dc033835d062a462c8d682170f8a034c197815a842f1b44a18821686cb4df4550435d8da250c42b8850f1f9e4f9410b801c85b71b0c18282c121e9098e287803d00d215c411f8eb319163afc646827904c6380a13cc0bb22820bc42cf423f8a6a019c11f4263a0aa086c890880884bf019c2d74231852e1b444dd8beb0461094629a823e84871b4412182498ace1a2c4fc8abd0a0908fe36885670d1627e428285090ece004403b8180842b49dc64c41eda25615644dd40e1823a0e1a034c0e100d202f60f180bc81c301a4040850f243201ca034c067070e01a206dc06722d9033625f830922b9032e3fd854b298d01a695b80688137137c2fe80db0afd01a6040850f00e624f4034809b1cd6026c12480691e5600fc7b684f10ade033406583252a622b3c7e79001073e0c34128841d14fa406c53f90db10d5033604d824900d23cac7b680d91fda2c7c9318fce80d301a404d80810a1e03340708325019209242878eed1c5207b400e80cb2a622b3c7a68f61073e3d847a68c152e06481a066c0690102143c06680e1a56a01ca066c0690ade1d2403483250ade))) (q (ReplayFast.packedGroup 6 0x4a220ecc01f295a3a240ec8211a50e3b520ecc03f003e52b464b8c9b0d1a4bd42d28ea91176185c463817b841e4a648b9952d0bb2145c34d95c4807b007ca568e89192e326c346853902f63b5401e81d91d36070c434829f023d076600f94ad004e0ba415f8047192e326c1118bc526ad0676a0493db0095063e0e393db2af64544321881881cb0394010417da62e494207dd1471762067449e81fe81c70c247f54087a77a140203fc3071e1901a678c8feb25ea3e42032c56f181d00f6a7b8ea8803f00f4943801f00d215c403f401f803e020c042830503521bbc032406980d209ec0328c3f031d01a613f8065810e01a4032408781f6021c2bb8065069e04d400580e281f701940be803d0a1e07641a7801f042203ec45e85010ce656ac5bf4211803e00f4137823d010505f6043817d00c9076610c801c82fb00f413d82190aee002c0ec4087803e019428790f7003a01a610c803c80cb007c28782e700ca01a40d480872002072c0e281b91e5600741088f6c810f019400f82e704fa01a600f80690ae2020c03fc03f1032203402f82c1102a231ca4e869b24de00f2034c06505ce09ec00f8e531cd6397418b8087102e238413d85711ca6143c61f945f20160dfc736406580fe01a4173801f007a09bc287804500ca09b40be807d039607140dc8f1b003a3d7497393ff060a08f40424065803e00f4137857121ee074417c835b00ca01f41ac862920a6483427f407f80d20b9c00f827b2a5e00f42b8807f1c3a3964731831705b636b203fc1d105f20c2c03e406980d2007c041807f04f600f413782d505a60b6e033854f0dae315412542d5803e13c42b88083102a55ec40b88e12dc6187c41288c706e2206445f803d04de011436782f480d3007c04182e7007a09bc03482d385aa0b6a034c2d300ce007c0418815118e01fc8a8957b0eba168413d803d04de01a42b8850f1cb2387462a8e630a9e1c5418b86d1057e1f741aa93d30bea1764ab143558aee00740698205097e294452c8ac122d25152169c067003e01fcabd827b0a1e4b3487b82d3003a384c6118715043658e414b912a82fb007c01e826f061605f2032c03f003e01943bb96d485f350d431490fa85e3271400e42e7888a00f216dc17d04790b5600f80831032203403f803d04de00fc02f835904790b4e2b8801f010620544638371102e238440c88bf101a4544abd803f13be16fa168c3b103d250ba038c0710d5d09f628781c704fa0072159c60b09a616dc985847c84ff112c00f427d83a207340dd8b851e3d09ee298803c84f30c5c52842758f6e18fa136c68d0079090e3ae919080e7174c9bd401f80e6090c00f40e781ce464c2c793b480e7143c00f822b00e50996a1d87bf0301007e033801f0a1e0dfa0efd38b03bd098e30d92e6836b182c2e7401f836a007a0c7c03d026f1a342c040f3801e516200fc069026e3b9401e8ca9194a1a340c7803f04de15c427892871db2007c07988bd02d213fc17a861f113104de287801d026e063a119c6d505cd05be3699588826f00f410c868d007e09bc034857109e208cc16a87150aaa31ec63f89c500fa04dc74095491d26180c0b788091176017c27f8501058216a42d186bb0d8e1a6c44c88c9293908ce01e9287043201a42b88ebf0436517c47088df118e50342ec86530bfa2eaa0c7c50f031e00720dac03d0d1a019c2c0418f807a495c01e80690d1a382c034803d043237fca2f88e5125a221c38a857120ca1a6c10c8dff138a1aec70082c1066e0c241b041698c0205a2070c56722f50346103860315c5018ea75953a808703640da810a807b143c031803d00de010a031c043069e15c42bb8063031e038401f840d047a020c06893db04ca03ec21188bd046613fc280871900ba24c440488ed118e40d4a4e423d8ae2205440c88c7101a22fca4e905328de13fc28082ab0802198c112c75d11b1063e031857109e2034487b80e1007e063c0c680fb1f8a144c40b88bd09fe1404964867704ea155c40440e181a2010c2bb806304ca43dc17780e103b31acc73c40e1869e01ac1c340d18a1e00740318043069e01ac271406380860d3c07081d90456018c11280d121ee3f141318085060a551c11e4263807e15c440a8819102e231c40688e1293a503402e805f0af604cc0ac82ab05a24e94432816f11e64fe2112c22b00c615dc11283b6848708ac1df423d9ac63c3c34589e524b50766021834f161e07620f5c3232835038607080d10a9200fc2b88a9a81a3038429a8043069e0234068857703d608ac177800b193232742d096790106206c831823d0cb618dc12187a918ba49e44fc423d8a6a1a2c2b3850900223264177834f011a315473c9279068e137c03b85bc844b0d1c0f8c27f0e2507ae1a7808d03b3143c0c3c4e30039038606880430ae215dc070822b030e00fc87b800b203622dc34d949d1192234446588171026238c041805d046615e20c3c18705de1acc7364187845615dc00540e3a0360d1c13640e18086143c00e8577069e04d427140d1877e4fd402140bb873e072c086406f869e0344271404381c201bc02180691d5e143c01e80bb1d8a24f46ff80e300d215c449e8dff007e08ac63f8c7b023a271403e801f042e3b1c09b8e812a923a4c169860302de202445288bb00be13fc28082cd04fa16a42d186270cea) (q (ReplayFast.packedGroup 6 0x28c0b9817116ca03ec7e6813f0dae047c0538331069605140b28f6a82e308ac078801f0de605c40bc8c4882e305cc00f86d102f6392c0c78331069605c20c7c6d7014f50c4053871082f708ac07886f302f1029e0b980a72bf905e601f830b25e250d497c930f102a20642d185a9058e0b3c81588c7101a145ca3781330c4a05720b8ce4b0d1a0c2c9788815027e047c0e8962f1c5a05961318431029d04fe19482d1003604fa051c041193a007c0518dbd1f9a1b44a1883a28147010400f80a307220d446248b91007e063a051c08101a647cc36894310146453c056870f047612e402686a307de05e4053412b84ce557a051c34b06624bc440c880d103a1ff4185808101a647cc36894310082007c0a483ef07e20e8c7258d5b1f0a51bc97c8151286a561416385a90b46151417e82ff04ce105421396511e9d010600f80f7008204ac00f92d102e61b44a1880f72626205418a80a30e1e08ec35180a7809e003400a95990fc61f84219874b0b9a0ebc09440a3809a003400a834b0146029c274817103d2074c08f89ff1c5904ae96886d12862007c07b9313102a0c54095414f841e06ca095c1732a92086c0a495fd1c5a0cc49be81bb23d61074aed811e81ef4b4462440418102034c9898819101a20744318315193a03c400f80f70072010473482cb00b6052c00b800d002a1b44a1882611eca0a04339839900ee04a42e685bb0e9618543f08711014e1952020c039262620542788165003e4b4471e86f30fa6098400f92d118964c4c40e87fd062a03c402082fb2e7238b207bd313103a1ff44318887062a1bcc00f80ad066203dc734826124920b2c3668f6505020d843af87170cf223b449840f78de6007c02292d1189638f402091ad1c5903d62248350819f021c3689431019d01061859313103a1ff492486cf0d9a152c13082fb038e218c4438819102a007c0a280f50cee0104140835f06c20fcca9487171266223a020c26109e20b0c16480410fe6037c06e8426808322fc02084270b4613fa07ad3131036418c40e886309fa40f414285a90b460b244018760819f0094023849f23b2026a066c087003e3fdc0668ee1003e2bdc08f83d11f5e12fc0678e75003e52b47ec82cb097e0c4c2b786d120aa202c42e88a71eca19cc1c587a922ba13247bb40cf95ee0f4408f856f1bce378c0ec918901664e746078f77210e0d2423380ce819b007c7fb8087019a39d401f801f1bce378c07886d10de60c2c9688fd90dae03d480b808525f24c3ca1a881510320b1c3ae88c7101a40aca3796690a2d03d62b389f92a7e126c91340cd803e021c066822d1fb1033600f8ff7010e007c18a9313103a218c6f38de30da209bc29f812a8137011c9e6814921d1021e03f801f010e405c36889f9250e17dc01e808106cd021e01e801f00fe3cd47fb86f309e2021c73a803f25a20c2c97892f9261e50d4285881510320b1c2d385ad029e03dc463902b0fee4d6433395dc810f007c03f8de71bc608c203fc03d0da2007c03f81cd281e206c8318087013608447f5408780fe033404d8087007a503c40d9063102a0734368801f01ea08440e684f11cd23dac01f82e081eb1b4410880fb0da250c481f8dbd1f9a3dac36b916f24a22804103832908b61f2c3de93ff217e1d2a043c09b019a01fc01e940f1036418c0e686d101ea05ec108940f1032203400f84f11cd200fc043417ba81e2054463801f01f61b44a1884c90ace39a47e6803f0c2e0da40bd40f5807a503c40d906310322034368801f01ea08f47348fa3007e538211ec1cd042327e498087a90bfa2a9c31a40f5807a0204069801f01e903ee346868b1f9903d63689431072e1324111848b2cfe471c6848567229e00540068017040a11bc7e6834b29ce13a2066c01f013614e46de8dbf0461026e01e92cd00ff00f400f8f1900fe386c01f809b1e5217dc1828085103220349438b6d1e19026e01f801f1e32333c66586f325a2242497892f9286a4c3c40e881510320b3c16385a90b461ff4463880d205651bca4e8517026615142ed88f911fa242c44e867b066a199c17e40878596132c02d407f803e3334668823080d3177427b403d8da2007c01e8ff71e6a3b84a568fd9256e405c0348e7520aa0b2c405885d117a4c0c2b786eb060a0cb4130958f023d01a60ec80f4807b00f411e80fb042201fc034856f003e13c413f92b71cd23dac7f5803f01b20b2c9c7880b00b6054c7d188f7016a026c08f406980fe15bc00f806911ee02d408f8087019a09ec5e040cd803e047c278809b1c59021e58e8f4e80d313ec00f8087019a09ec03440cd8da250c42b784df0b56312471681b701b2004c309857d21b209b2043c01f1f0a4e14725407f8da2007c78c8e1b1de201fc95b8f2880ff007c78682cb007e15bc82a80871016202433988a707161bac03f87a9065a047c4ff80cd016a3bfa108c0fb007a007c7618c971d123adc703827b04a23b5207dc23d042203d604c802301ea15bc07d84de84db1bac480832d207e002408f4211803e084211ec03d047a09b4228827c84ff007c95b8fcc84fb1b4400f8ec31d6e381c30b93011daa09ee9c1905484db007c2288e88847b007c0ec8211992e1b44a18823083b302cc232403d803e52b4744803d1c0e076474d8b1b0422180c2d588690b4a047c460845b20c6) (ReplayFast.packedGroup 6 0x11f2004c6d100125124009868d295a1b5c0c782092862031c3ee87db053e062410b918b11721efc0c086e509e6122c0ad42178fb61b4410d912d054e09920f2c5dd2239031e22380c681cf0794073419184360642108c441052107de2b9839483371d540cd41138d2e044a06ec77b01b90776307827482db05b4a1b41d9866e00f20eac56b09a505be343816e83a700c415141b38ef2413a0cdc159074d065e277924681d703ac2f3418f80ce373208ac115151a23f20c6c01d1f5106260c4807d06163b2a0c4c30906223b020bdc24d0c89044e1d987cb0ee103ee089800f2645021e043811e81bb1d9c8524087a732021c770400981f6037400980091b9a07720bcc169086e05c60b483d7094e0ef42484169891e123420383bc81bb0374004416594de023c58b414f8f4a10c207dc00900ce077206ec56f268a01443548a630c96149203bc02b03b6445a004c00900ee004ca248fd2801301dca248009002637342d7400980ee0374a2486b30012004c7378edb1fe2407418a80851036418c16586d11fc619cc0a780fb20224c042fe8535025d053e0e381cd03763ea47978f7125ce053c2a8847081f7004c76d8e6f1fe240746e58dcf08720b2c7f18675062a021440e886304c20a043af8819117e20343fe8b6d239a13fc01d8b6b07ee168c444888b100a507c36792488013512403b8013203a3b6c08f80dd1cde1acc7f882cb0de60cbc7f185f70ce6404437487a9062a021440e886305960984140839f1e5e3f8c33a839b07420e640e88819117e203440a903f1156373c6e58b6d239a13fc000814b0b42168c004812701f63dc40e9892f1f521c5c529413f8ce63f8a097c5670dce1e24282412b80a2409a03bc25f00ed040e86c86ba80ef01dc081801328923f52081c0770206004ca248eb48207512403b80130206004c03392cd1e1635541494103847e3f2a066c7c50fd901dea24806701ba004c09580cd1ce258d43598ff305964c4c18a881d1032218c45f823f20264f1c27f91cd21ea19cc2d0814b00060a041cc810300ee3cc2066c067027e033207dd46d100a12f420d845e819b037409586b302ca033407d82cb26260c5487a881d21f6000c01c87fd0a8a04bc8b195fc825f034c92740fb802603ec11081c727ca150c8d1926a81f74b3478b86d12862019caa48f59281206ec34c881b102e45442d0906311c204bc07d832e819b04ac3598067027e03740b280670026033416580dd0a8e45c410b81f701a629da0a1d3010bfa0922066c6d11fd2159c0a184c901990596033813f0026395418a91ad231634147154143a60227e42fe81d48257019c06e80131dba1acc095813f8cb60dfa095c0131c0a3b041658547066204ac0a192490a8a15e44728887027d050e8348881027f46d41af4077a8d201dc12540e1812e038206ececd01b904e601280e481bb0a0c06e413587b213aa097c673071104ae18783071d8104960928fb906123f0a092c30d060e01f208ed21f120e114a07bc5ab0f6503760098dd11b9a08c2067c32f0dd103360dd8f5881970e7c58c89fd02722062046c6e927fe3e6a020c261083a0c342bf80d90195004e3598012807b023409a4013802652b4020801f007a325c64d83a3002501fe0b9813e807b0104368807f0079021e0de8e9a8027007c07b8013023a36240924013879a021c64e801f01ee03340098b6503b903366ac81dc80270f34066801f0da203dc2b78481010e2bdc06783d1055a047c184847d0bfa50c406e80131a020a5a009c11f097e1b442b78481002610d420e81dd07aa0f7c1f08c4903120bcc1658b9a81bf023c54f40dd803e13c471e804b01ba415420e854504ae202a06ec01f09e238f46988d2d00964154130841d007e0b2c9e3880b101247ac33b867510ba1fd40b4833506660a0406f80dd0e660e6c44e40f78082007c75b8ec3019e381c16590551022221c1e480f681f705240b981e90436049c12a83ab044d03de76186d1023e0c4c07b8ea9097e050a07bcc97042d033e1e680ce81eb0f7c0c440a78ad61b9c0cb863e8083010406780a7089203d2053c041019e029c04090eb16ca066a063d2130335029e02080cf014e031a07ac56b09be183c21486870d2e285a063c53f014203d4040819a814f029c9898819117e010406785010ce610a2053c041019e015c06385ae80831b44020807f8ad60bda020c041003e029c7c88e5700fe3fac7e28f191b1203340e393db22a220644069053058219cc08e86bb0d46092a053c041023a020405380f704de066a07bc01f0082362408e92131f75029e00f80410de6395c03f8feb010e033407b8fbb04560c3c0c6803f09e2021497c943510320b342d1880d117e51bc28082730fee04bc053953a81ef00c4078822b007e007c6c38d8302e6077c08f81d1010655ec8a88815103216842d1903f118e203445f922120a651bc5158f5b080253ac0ae80a79066248c479891d26b101feaa3868b0b26021a020c07f04de01040668081003e03dc0cd407f8082033400f807f1c963124626921280ff01fc02080cd007e15ac00f84f10da21bcc3d8811f062e021497c930f286a205440c82c70eba231c406902b28de145c099858b26b24d3447c812b2ad1028e6688ccd0e9501fe02080cd003e551c5b28fcd1b7e484a020c61d00fe010464e801f0da2))))) (q (q (q (ReplayFast.packedGroup 6 0xc9407c809d001a00ac0b342ad803e00744e78f3284c7122c113c4b30955085e277857911c2083e481860325fe36a2095c4fb00a60072045d2a11ee9018616180550aee00f4030808b259a007c09584e3041e4a9400e8175038e4f6c9f29151103a150c2a286730ffa49ac3d48b950dd23f5c182832304c20c048048415083a59447ba420f9e0615049f2412b8ae64f94095408b8116023600f958a81174a9400f820f1faa2e543d4808b07320c7c34682e3075a46bc10b82ad044602340584217803e3dcca7f968d200d083e00f8dd70ae6011427786cb061e09840429435103a205440c87fd104a22fcb4697170b1a1404803841f0cea19dc4e6860881970c3c13092970109018602a8577007a032c15b8061003e5782030c573003e13bc9528c93003a273c8058e8711c2237c47188bd101a14043398149041e0c7c17180311aae1b2c16f84d11b52018474c420f9d6a21c4ad58ecb23861a54b9c8e988197007caf14053a542014c2f1852d0a461474113821680ab032c02a92a5029d0156aa380cb00aa07ae00f92a51fe5032e06581eb041e007c733420f83d6032c2bb803d00aa39ac2b58c410a9907ae02a80cb03d6551c1074219882a44ca107c01f1ce107ae2bb803d05a5032e2bb8009019601542bb803d254a2bc405b81eb0ada507483c87492276007400f90151ffa3c9c7e5815303820e7c0ee8f6903c65cea0f5c57720360b4480941dda2ee233c41740cb858601542bb803d03ba07ac107801f04c64a942c087bb160a16cc3398f271f961684b4680cb1ff9083e00f862a83d73b5c2bb8ed909c615ac0058ed3191a15320eec0550aee00f4aa581eb09c64e7c29a85c303ba17c42fd85e103060f64176953683d70a4c00f8dd9204207ac00e92870a6a450c9b08c9926923f5418290070b423cc405dc08502a602ea0f5c6cb003e030410c8fd5061e0984042881d0ffa0bf419881eb200e16547b9820f05910b4e34595450a4e159c52e86b90efa1a9493b412f8a6a48142824055a54a01540a78055254a4adc2bb803d003e3604760812f0c2e007c6c08577007a0854980412f9eb2180c0dd94091036418c29a868b042a04ba0dec1c9037a012a15ac2b5069908ee00f8e728287205c9ed405580aa08ec0a1401388621e8c009423baa9615dc01e823b0aee0b46271800a847708ec30e84e3003a05d49b082d115e23b2c64e8c99250e3a1c10285c91d6a0e7c833423b89c600740ba93db1036418c0e38c990b4218dc3d4823b13f10b2636591a72491050e02a954b0592015400f814315e23b7a0a1c2c900aa0adc00e81750aee00f400f822127b6206c8318535042a050a168c1a903922b2c76542c98aee0d1c01e81f0856f15dc147c03d09c5034630b828e80ab15dc01e84e300a9001e30186cb0b2a0c343fe8007112d015606880550aee00f43ff80b70c3a0adc15fc3250ade03e404e802b03fd0ade2bb800b016e03e40068263184109b6952801c81a315dc00f92a5056d01562bb803d01a2007c7698c8d0c3a14b4950821700aa014c113c38d20fe59bc27a84ed0fe1085eaf8838d0a5a4a842f190d1290a01542fc85f10c2613943f8934716d103461138573003e5a340688577007a09b427192a51ffa007410b8319103a20543fe8ffd0c3a5c5c8e184151ed2088c14b426d803e4a947e542278aee00f41648347003e098c38940d184ea15dc01e80d1006209b415f831f044d0b0e2bb800884db09b40c382c2811b0d0c04642c384da4f6c40e88ab038e15dc004808b172a400c1cc87a906221184a7f84152ca23dba136c03104da0b8c379831f018d09b600f826304da0d1c97690a3003909b680a8fa7200601440608b8b015a11d47b740d181a2007c1368ed2856f002480a426d8a5a4a9a068c27504da15dc01e80d10ae604ac32d90f8830f15cc9f2412ba54a061a068c01f01a2196c0958e171cce39b402883470162081c11182c282571874068822b040a15dc00493db1036215c32d826d003e400c7969015208e081c4a0895506da0c4459740d181a209b40418815207e04ac91f801c82570d1c095895503223bea068c01f1e5a3e9c06082b701a10b2600f92a520290ab624182ac8587503c40d8857020a411c71442bf803e49cc76940d1803e40547b780d112810ade5c5820f12ba4052156c31b08d909d63e28b9481d3068c0d0842b01d209d208ec0d90c0606c408e921f249608bc847425797522cd40478a8e80eb011c294825700e90a8e02393cd01360b0411482b706bd043e023856f01664ddc9ce9189176202641a6918f237e0ad408742978c2e54e2149c01f1db90a4630181bb284e5022142c7fd207e5b12088c11101e507de18b81f685072384438815a84ff3fa47f98f5907763c5a13ec7a9292909ee26c84cd07dd09d617283ac84db07443344267811241b41af4265803e3b02131cce71b75097e308843e84b71fc425687e6827f04fc2c941dd8b8615940ee825b1369095e05484c08197072c06542518f0a4e4c39084050219092e011852e849311ec3f8423f838e4ae210ac6d30daa085211ecfd720120e7c799423b8d16326429a92790efa1ae2118c31116b5089e17180c68443339c6ef42179ffa08260e2808283030c5c0dc8089103a1ff45bb415b97323ad20a7c01f1fd102ee98c80ba818f1a342ea4013829e) (q (ReplayFast.packedGroup 6 0x9bc98f81f5024a36840ca8f20824b1c540af945e81b74a94003800100ee01fc00e856b003e15dc0048edf0ae61c54a2f940b11ca1684443815b1d9602be3e6891e80ff01fc2bb800903de007c0578ddf01b502be0f7931f003e0d3c27785730e2a517c87e940b11c22394339892d16de049203fc01f0aee002476f85730e2a502c2d094430aee002400f8edf28be239449685730e2a43f4470940b069e13bc0c480ae80ef4a94003807f03c6007c2bb800900ee2bdc0f482ad204107a603b8af7065a15bc00f84ef0ae61c54a2f90fd2816238447286730eba24b4107826f11d207a47988dd3032b0cdc0ca420fa8be238c406871515ee007400f820f139e0534785420f9faa523c79841e9803a007c0ba89cf1dde06c410b4077803a15bc00f8577001201dc8109009055a05d40f48fd7263e0cac0ed8f75061210741198435177907a62bb8009003e40240e48ddf0ade019c1658313278e19cc52e93ef2b323dd421a896b083a2d2c0478aa280ef00742b7801f0ae61c54a2f90fd11c22394339888703aa4c7c19581a90492273c10781e900ee55cc7904249aae6401a107c4ef02ea083a0f4d5731ec5078e03f92a5000e007c2bb800911ee0f44931921903aa40848048f33163a3dd20eac01f069e13bc2b9871528be43f4a0588e111ca24b4092c125015d01fe9528001000e007c2bb800909de3b7c76e85730e2a517ca0588e111ca16ac4438e8700fe00740ad8ecb297a0ce474c415b8aee002400f83e31dbd01fe003801f254a000476e857700123b7c2b98715281616ac743945f11c221c487e867303aa3b2c03f815a83ab3a1c438954916ee3a62067c7c3019d06562d3812a824f00b419580c6815f21c45cc875d0d9602bc2c68898815f21c419b95b3025500660ca89428003112c003830b000e0754ac8801f0aee002481092cd1e6602041a78067261e50d433985a1000252f47ba81bb0c060064069801d02ea524c3d494810492297a00cc1490442086c0b9807f03d23f5c12a81270596133426c827b08f20ae41588aa08003001c0ea95910aee002400f9021010a206c42b8081201207440008007069e15dc069801d02ea12fca5f8a8714be2abc1038201052e177c00c80ae8003007c2bb80092b22408480481d1010a205481f881d0ffa50d42d1930f0eba4b347998ddd008a55247ba8603000255f420e96c514f1000696f8afd00010756003830b23e904ae09586c711321c0c380878d0cc64a72095c7750eee1c12000c3170106205481f881d10c60b2c96f8267000600048a98280814f5a3403e405380a601f409580a7028f15b40f18611064a44640d093d50962004a053c0530256184400f800700aa15dc01e81471c0a311449d85b7014d051e09580530aee00f42b58a9d0da651d41fd81d50ef6128a095c055000e01f413f8053025615b400f84ef016e051c3a4907904c653349c48e2b1c92386401c804084c702dc83c856d0e92051c00f84ef254a00747158e731c9238640d7841d0082165406c803908ad061e2b582628257007c029827f000e15dc01e812b03f64a94622916c8257014c2bb803d1805014e03e8007030e0adc029801f057e39c2029c055000e01f413f8187056e15dc01e812b064a01dc00f8053139e3862029c05500fa15dc01e8052857f02dc1e542b7830e09fc113c223044e0a5a029c4fb00a5061e03e827f030e0a1605b82be830f09fc00380550aee002415b801f030e398c7178e091ce239e40418051083a27340a28815000a0cc4b2f418785860a146fc81871c610a1632d82c91c163994041841d06224f9440e828510290b262778573220615e2161cdfb1c8238dc3fc804a856f06f47318e3f035e38ba0dec1bd08b238da13fc577007a138c03e41eb8ade08cc111972b09164de40574195816a57e2053c56b0f8625ac2c083050dba029a0b3d20f08ee5364433407d800e007c9528e5480c307d422a9156800f059c003403b865a5202003c06103d606540308055000e4a9400f801d139e3c5a003c1950076018402a85770012007c03e80070ae656b203ed3ef003e4a947ac400795ee01f49f781bd0ade08cc2bb8009007a001c13f8d971f2a3efc32d9599065652dc10b427f95ee01f495281752e4215e2003c01f000e56b20cac03b00c2015427d801f016a48641e8948d04fd00ee2bb80610076034c0ca80610aee002400f94231d8106560f585770012065455c801f04da4f942b9852d1fe9065695281748077271410d801f0aee002403082b7007606547f942b78436007c2bb80091d82065602885e329a2195c29287df225100ee030807d003e15dc0048055259a0744abd85a1007615cc0ca96af1fe900ee02a806100fa0744041881711c24544abd85a30eba168440a92cd008a007c2bb8009045613bc01e85790c3e209433282b71afe3fd478b86c90d8e201447f8833109a00ecaa48f58807707440418815207e00ea15bc21b2be201442f194d10cae14943ef82bb00c74f4c2fa403b80c6000401d942b24ea106410640638c06020c40c88bf101a205481f805f00ba0b3403142638f86156a030c06102cf15dc01e8386813b2324a0640618aee002403080550aee00f405b809d09c64a940b38263057d059e00e89cf003e02dc2778b432e560ab40ca8eef2206402a04ec0b71a12007cb1a83c70ade) (ReplayFast.packedGroup 6 0x16a1e3c3390783060402543bf85ea01dc0b6860309e215d44114033806600ac03343bd844205d41ddc6030a650ede4148871272e04221d9c68d0e0d0c56165831529e21bdc1af43af836208ea1d5c1c708d10ea63118008874f176464a41e78382079a1c1d5a5070611f2080c61108f901ce308847d00e604021d1d199267d0e86130807c81cb097407240d195ee03421cec1b1038e0bd21cdc1bf04890d1608f834528a50e5e0f0811e821f0f741cb40c98192043a118c1b90461079630981e4872f0f5420943958b562d4a1c7c145023d0e3625f831306bd04d62548134810f0b2c04640018002021a1c5c0010781038e00080e2871300048d840a38002028a1bfc00123550dc60008b1a86db0004484436780022802122c00104890d96000862c868b00041a243638002346a1b0c0011bd90d760008c4886b7000462643598002340a1aac0011bcd047e000811e8697000464b434980023b8a1a1c0011bc90cfe0008dce867300047d8433580023332199c0011bd50c8e0008d2c8637000469843018002381a17cc0011d510bd60008e9a85e300046f742ed800234ca173c0010e390b8e000866085c300047f542df80023fe216dc0011fed0b560008d8285a700046c442d180023b82166c0011bc50b260008e688587000480842bf8002405a15ec0011f450ae60008f28856f00046df42ad8002333a151c0011e6d0a4e0008f348507000470d427f80023a2213dc00119a109b60008efe84cf000478c426580024062131c0011ced09560009022849f00047c8424980023eba11ec0011ed508ee0008ef0846b00047bc422180023d3a10bc0011a01083e0008f7683ef000471641e980023dc20f1c0011eb50756000901e832b00047974189800239ba0bac0011fa505b60008eda82bf000480e415b80023fc20aac0011ba1053e0008e74829b000471e412b8002395a092c0011f99036e0008fba814f0004725408d80023e12045c0011fb101f60008f0c80ef000475b407580023f6a034c0011ab9019e0008ed4803f000476140118002326a003c001127a3e42000c00700d2029c2bb8009000201d4116807d003e00447eb831500ee4f6c40e88870442019c04d82a3097e133c8044075800e01a403e807500ee4f6c40d90630cb6071c00885770012007c11080010a7e011c0338f330b56560cafa86370ce6022c3d492af02da1fac11a407780ee00442bb80090119029e00f800105de00442bb800901b501d600885770012029a034c001136601a4092801f00020bbc29f822b002215dc0048edf004615bca7b80b3181e2ec4a87956500ea0af411e9009097e2a52092c00105de01a41158077002215dc004810f1d8d01a603b80110299014e99681a680230044ac880011366004403e801f00a6000429f807705de011c2b980671fe636049ed881f02da1b2c53c871f1eb217f495784ab1dd62fac3ec806880a700041778124802301dc2bb800100220076064893d0012043a008c001136600040a7834f00ee0a4c00f80111d0e08b402940118002053c1a7893d003a007c02380111da613bc03b829302ea24fc472892d11c222f44818c8f0e2a15cc0e185ab2bea487c22986371d3217fc3ab92af066204ac1378052829f001c00082ef04c905362bb800105de24f4004810f1d5904964d98011029d04762d5811c80fb01f413640db93663fd2053c0010022007c4d9901480fb24f4000405588d6069a029c001127a05d47608283127d004629c8000800f26cc000c01f000e4a940008e67256e15dc0048007254a39cc0008c1700aa1b847024007800e15dc0048001003e4a9400895472029004600395470002015400392a500ce007c12781371f95001e000801f254a15dc0048011000e4adc80a4011800e000400f92a500224adc80940118022001c0008055254a1a3419587150ae6007c931801d29ba239444392b72ae652047fe4011800e4a940008055256e1c5400f814d1f95001e0039287000e15dc004800100aa007c95280111dbe15dc004801f1fae4c4c40e8863062a0b2c6ef806704c20a0464e821502aa08f2008c00100aa4a9400f871500a6001c34585730ace019c1a78577193214d4284800d002201f400e80d32b7602b41b18fd480fb159c11987150ae6086caf89277269e1a6c2f94053829a3ad2003d2a50002015400f85771da6002480a87150ae62d745a740018aee002400092a5047601dc00392a5003e000473885770012305c029856f065a2bdc47b8e19003a05d40538e2b03c223a4a548e49016e0cfc03e40a78386180c35e4053800e4a9400f80011ce215dc0048c171c0a014c38a95bb05e1014e053800781b6014c38a92a5003e000472f8e710aee002460b81252432001c00e412580a64a9400f80011cbe07dc70240db803e4a940008e5f1ce238ac02987150aee002460b80db024a0074b9094dc824b38ac30184ef24c6208c72440db803e4a940008e5f1ce238ac3fc8e0480ff10b4295407780ce0e1a003c15f29b900062bb8009000e007c00092a500ee01fc00e80db024a056c57b94f9090e3ccc7eb88c502a60b2ca3f415b824a4a940038077003e15dc0049009061215dc004801f1bbe019c39886730d1a14347eb412581b64a94003800100ee01fc2b9871521fa19cca058b6f28be2394496875d11c2007400f84ef03aa))) (q (ReplayFast.packedGroup 6 0x99209cc0e905920b2c092800904ca022440e87fd045602041a780d3088a4fb420a848b06cd046e34684bf053e047a074c009003903360a2842504610076905801c80ab049495c8264803b007414882ef008e015c050805504c2001c18380cd00ce0d245cc887310be22fc074811b04fe487c339959d255e463ca8d84aa81d309bc95283be819b0154148801d05de015c0508007060e09bc0ef8261127a011c07492b92a6a0ce41998265103a205440c881b10c61ff481f919920c604e411a8247072a047c151802502ee4f3416082dd05020e64a5d812921d20354a1e82072a362214ae880cc82730a4400e80570142015400380e92572098413295351036418c40e87fd10c6221c1838047030a046c15185ab263619cc33b92af0662492417d854b0c6a08441be835e823704e40bb93cd23ca51a2074c93d07560d8c0e691b9023d001e02382ef000e007c16f81c7061e1b2c044881d102a1ff443d8331136602c40ad8207237a0e0202ac05701420bbc00e829100aa0b8400f82df01d2078c36582ef1366046c0ad40e985de015416f86cb003a007c02b80a1000e071c49e8047030a03a408f831101120e0440e92af052e1ff410c40e9830a0a44177805505c2036c00e801f05a600f402b80a1008e0ca48c9826707024abc30b938d2b0619cc12283b3095e069a02ac057014200741488111023e0a24172805506160a4411189b3297a185c04292f3103a206446487fd233241449f68003082a069c0748125058615d4174853f074d03a61859051000a03a41d0853f23ba10fa074c3290765015600e834b002201dc19482230c2e1a340cf83b300aa03a2172c2890d960a4400e8057014224f4172806705f201dc17a84ef0c0626cc0b685750a662094418884912020e54116827e85cb0a24148801d0222047c02b80a1127a0eac18589b305ca012c209818c85cb26cc26b881f077a0c2c26b881d0ffa414412e8047004e0ca41d9802085130a4400e8111023e015c050893d0672099403a834909ae0c2c40a8819103640fc8cc9063051208d41ca822d05450a261488265065200741a482ef00ae0284023919305464c6c3398223255e185c144932d0766069a088c057014224f421c811106720d2426b881d102a1ff481f8247053a08d2123c231048e0512088c2e507360cdc1848057014224f44d983b5078e4bcc25f853f11060d7c1608110876b05b414382f48223009c184893d008e4d0c03d811100420974828887310ea1ff48cc884520c62074042806705f209fc1ca82f4822310e406a8111289a19cc11e82f52b0608ea1cdc07703020882172c439053b24f4113401da4160072011c2b7008e008c24f9486848b0b941449619053903ce39c80f3076a03ba0e6c1cd04890e06177822303c50a4601485370a0d08fe1cd81c304fd077e177893d05e20bb41698011047e01a203cc04705de12d4052918f00f106ce1f683eb07ce0f6c0d941bd862e01da0d9d38d086506260c482f912da09b20c4c14f05ea06ac13f414f92da06b411d40a18142095208ec235001607a2081c6010365025e0ca800900160a8a015c14f06ba0024131802b09c604ac04b82832a9205cc1e881f7060206ec20692b9023e077c05340978056025c164814f023a07dc90c8102823b0024131814f012e0b24015811d031215d41ae84e3025613bc30181bd24c611420dec00904c6025c164814f005604740c4857516b20c0208ed48d02074b34180402b8012098c0a780970592053401581bd0256040c0fb80d9023a19cc148944d0076047a148c0d9029a070c2d58301281e0a440828819045e20aa081c14f0012098c0de82230c2e040c00a800d034e0e041fb856f0552004a1c0c223001200ac078814f04c605340de8103002a44f430b81a70256070c257842b094e047c1028309097e0cdc12b41038c2e088c0818285aa361952081ceeb0bc6002495786172cfe034c2b7847d0da640b42ee835d06b608cc8c78102837b00240de402b8012053c141802b037b4a9420d412d95ee0a12015c00904c61b2c09583f727de2bdc01581f7037a047c301841d289a0c241c0853301aa06242f1805125621494096802087ef04ac0a6830101a60c2c26b881d102a207c3fe903f27da414420a8005091607dc30194a50a66081c1fb44519046029a04bc35b06ba11442e59599012e21fa228c28306ba0024aa58451256e0c040a7812b04c6073495c9287014d1146271841a8897086c0b9942c875f0ebc10781ab05250286050844b08a2301c16d445185de112e0a780a12cee3962050c44b0de624f40648c070a7e0284045829905a1112e311814e874f0e9c2f8444382a604221c6c2cb07190f3630a879d08f905f60be8042876f459c17f41a582a606921cbc05705720b840a983cc834b21c4414810d02120edc06a80050606105422183970349111e45f85a4888315bc033443f839a4b02214c5a113f21ea4214433f8eee1de428c833e886b4d8408f442d938a047a1d4c3a904c910a60e688dc88470a8c143819488430d24005816c88370bbc131800b0311106619c800b0319104e3018089103e14ca207c1cd037608ea206c3010ff207da203c3172945068e23f81a2875f070c1d743f7928206221f9c32d00c90fbe95c817487c72e6404643dda57208821e6c2c90793049416182cb007e) (q (ReplayFast.packedGroup 6 0x7fc0d288828047000c092800500ce0cac002806700060494a7c856d0e920b84016809f242a303c0d481b0800b000c092800506160c441708275023d001615e8023037e0154164800904ca023c2d08089103a20643fe91990886554406a8005047a185c11196bf034d008e0f882b9057a023c019802300120994005830b05c100ce0e3811a8047008c04882e08047000c0928023023e0ec415e805505920204047834f01a60ca45288a7d023200ca048c023023e000c13a81248047000c0928031057a002413281c501220b8400582c300a21b2c18894a3103a20543fe903f01260cc405882070462008a049d62f05fa039411e4091857a00241328407103a1ff40bb81b92e72122202ac0030a620492019ca4303362a2a001c26f057a00cc17080550572000c03381bf0121008e957823c8007000c01982e10012024c01182c8812709945cc887310be0c1c1658f650ce600ea02ac00315ee00cc1708307000609bc04785a1057a019ca5e823d035a0154044881b20c6024c53982be8127171c0474033ad1a000e04785a1057a047c00182e105de0b2407582bf039200cc1cf8153017604340338827016e40fc049820724a20252019c00305c20ae409c806700660cea04ac095047904e615e811f0632528c40e87fd0012000c170811f04ca002c2ca82c3047a178c77540eb80060b8417782c9023e023c2d082bd01d6019c18c94a3103a1ff405d82b9023e04e434a83a8827310546d7836681770c6405d40eb80060b8415e80b720f20ae417782c9023e00240a3826503ba08f2001c08f00060ae4075811b8b8e0afa075c11f01d6046c15e81c90c3a002406481b0823703ac00193ef057103e65cc833720d222041c640eb823e09bc15e8067038a024600480548007047c18982bd097e09bc04785a1056e2d9407881c1073e02440a5800300ce022440e88191156466422e80430216105411e80d501d60afc9ea85b70b8a18ec080918100a903ae30e820501ad000e2d0800323d20b22048c11f00060b241cf81c1021a20b48cc881b10aa0c4c25f808904724b140334003873e070418982cb02a602440868281105a000c407805a8123054c4308863105a20449d98bc6811f046c033808f0066024417081d101f102460f5808f8012046c03380eb011e024409c82230c2e038c08f81e103e504e607582e101220c1c092868d011e046c033856f056e2d9409c896b04524cd430985dd002a546c32c413981d60b84048808f0272046c0338307024a15bc15b8b65033e11f408981b326164a4c99a419f8f8a442a075c2b716ca0744120821104c9024615c82bd01d20b240a9808f01220744521800903420992048c2b9057a067c08f81c101d20b240a9808f0236019c15b8b6505c203ac09c8acd148602446a8896a833f002413282b9057a03a41648153011e046c0339183057e06840cf8a42839747848b741a181d603b695280ed05c1067e15e80e90592054c047811b00ce02dc17080eb15d61f140e5409392b6250404940ed80160b0a04ac2230796256c049c2c300160992047c093011e0ae415e811b00ce03a407582e10642074418e811f1a120494a6781c103060e7c52a83d703da421c1b38a928127046c03381eb064a0b82047c2bd01d20b2415c81530236019c04782e10642074408f81c1148202540f6838306ce2912047c2bd01d20b2415c81530236019c049819f0272023c0fc8485149a292415f86271495024e07482c902a60c1408d80670446185c0f691c7280a06840498415002a11f495786c5066212bc17f801310e623a440692a5079103ae0f5834f057a046c03380e9059203ac18280ed0446185c0f691c7280a06840498415002a11f495786c5254a0cc425782ff002621cc474880d072d07b630b822303c20254047852108f903b60f580eb01d20ae41a782bd0236019c164823d033e04e40d5808f03f20c9c24282bf024a03b41658a7511ea189c53b41eb823607ac03340eb8236019c0f682230c2e03ac0f9d119034107b6075819e83d74fbc0cf81f30271074605b81418236019a075c1d1035203a408d80670ade08cc0048265069e0adc5b280eb023e04e430b93ef03d611f48dd8eeb1aa24a9407186d3028217b486c833704ae51ec81686be81d703a408d80670ade0adc5b28af70f8a25ac67880eb2b961fc20e8c2bd097612fcb45811e81db03b42088d090305072e577862715d904e615e823d0272046c03380e903630b2415e811f097e08f41a7836701c6002413286cb16ee0cdc83483b711021ea41c683f90249037e06f8bba833f0af411e81390236019c074819f057a047c25f823d069e0b2498f856f024a0e0c1b382cb1692241458b419f8236019c15b8b65065a15bc88c933512d504e608d8067035206c450782be823703a4040813905c2067c15e80d3023606a40d691c70479067e4e28009039604e4170811f062e09940dc819f1dd602242ec881d102a1ff446390510426000ca3582c2839704e41708331066e09940e5821b03d9072e09c82e10662020415e914f0236088c0d6823c837310e4185823d06ce140c0dc91eb1029067e0e881cb057e244c15c4139833e04e4108c00b03e34a9416141df810625c4904419f96ca138a09cc265068e2d940f8411b8616022440e8887001204e402a817702360d7a0bbc009066e) (ReplayFast.packedGroup 6 0x2e643fe881d29020cb4042830080cb19cc2d08025005615ac001811f0f9a0d6c1ae822b00ca0a0c048800500e20c04a7c81f9065a05a40b88073035607dc03f810081231dac175407380562a64007837729f2029c19681f9025600241318307066e01cc59180a5211501ce1ad835d005610dc3a184c480e306fc58140658b4200ac2b5835b06ba000c08f822b15ee17440398301000a07dc0d68b02804b0d6c001811f00560d7467f4003804a00ac00180a706ba04da024c1352ba10096001802500920244074822b00e20192048d4f705de019a038d4f701d216840488009069201c4023843905b2414412e80270d1a0ba4150936f128902460e28c2880f3339c0aa40718ad60bbc1698449056603a2024c04705de036c184804915f22b84059807d04420dfc20e80d9001201d419b86cb26be478a024c2ef01b60c240748439045601dc0e2804900cb170c002404980ee0bbc07485a1162619cc06740258006009403282ef01b603a403885cb009101c617780db0612022c059809503b60884125800902ea0a1c03a40698b9603a2032c22d004b000c0128065004e011c17780e9001202ac2ce80ad231e5bfc03c406585de02cc032806786220c2400f40658166000c1778065003e14e40244065845602cc0388003004a019429c800480cb03a42d0844d16250096074806906a2009405980650b720382032c2ef01b601260048110804b0bbc06d84bf011601f40e1835100d210e41158025040a01dc52c827901520c141ba804916ae0012012c43904564dfc04a4003800600942e380e906b60d743dd4025804a019c09584bf06260194141839f0382000c05e81f7001215a41314067800601942b68025050610e405b806725d202dc1c4839f08720e0c54940678ada09bc21c97271676247a032c02505060e7c180831900ca08ac21c8091068a207445581c108c61ea404980670fe1024e001802506ba061a048c00309764a8a033c22b06d60de499e8009083501960128283073e0704001826f087208ac09580d3097e019c0fd8a55074a2962012c00304de10e411580e905de43ac59d8005001200941ef83e100d60ccc19a81d901ea12fc1cf834d179500961c380038006002405040038056000c01282ef04de10e4a87832e804b0194048804705de007c00483490a7e4d0c0088025093e09bc4d9893505ba026c9b9951b0caa185c1df409185de08ac07485cb000a019404781c90b4230a2001c02b045602440598003012603a42d08b2d103a1ff421c822b040a0bbc04781c904de2c4c004832f087209bc0748b3b05de2c941cf827704ce41441514093887208ac10282ef011e0724074826f003e09fc25f839f01262c940918b2881270bbc21c832e812300ac11580970122024a04bc22b012e000e29c8002812f08ac27d856f00bd02562b791fa812703a42d0804704fe2a04055839f05ea081c0be409180560bbc047807104de10e40488205065e2942048c0e90b42011cb8e8c29000901c60e281c905a1019e03381c503820c0499d827e80cf019c177933b001201c41cf82a304fe4ae4133406781220024033841a81230c0409580092572098a047c30f0626007a038c26f08720c34197807101d21714b4b40718602098c95c812a80cf01446738941267a0fec2ce821f2892250c29686ad069a0d3c01e84c52cdd017e002802d00aa01c402f861d26ee019a02fc61d26ee00ac37992a5032a002c01f82671dd6176439288c911a221c44098b9900be01f4160812680e300140168055011e024430e861708fa024c1c2861d0de64a9400286d320d20254888801f02da2e649c2807700561a3419480270a7e0ecc0389332812b001422388188127088c1028297238e004c06984af1109024630e823f04fe099c041881d0ffa088c1b692b927da01f420a8445052d023e04792a5012d023e002861d05de019e97a802a80ab019c016800500aa00240ea93850c3a00ac04780c90691023e20d82df0c3a00ac02381c30102020cac1881d0ce61ff430b8223255e11f419886c50616032c17f82fd00ea105412e802705d2068c14e4055800a187497a89b3005500b6002802d00aa019e00482a280ab015404785ab00aa18741d780090132019c1a4408f8c3a42340154055801208d2016c61d000a00b411d805500564e1495281e880ab00b4002823b0c3a0ebc17781e301320bd4ac18673067a0f72016c61d005a00ac04c8603075e015413f80831366207c299819480ab1874016802b075e1bcc00e85a100aa019e3018083225e50a440c822f07450156002861d005a00ac04c86f3003a168402382ef09de007c4d9816d0aea0efc365894502960152016c005211a001401192a50329008e30184ef007e15d484682ad0016099c3659237066e14cc5d58823055e209413f881310f2232403e811f117600b498f805d00be1a34a06949d09fe05640a882c1058e11fc2c5869d0b5209742138302800b0af404785a100060494004800500ce00b401194f7064e0b24048896311d20ae411e8153267e4a9441682c3101e00fc02d82c1018d0246002844080ab180c9ad933e806700842cd81988047002413280ed00060494004800500ce008c08f82bd011e168415f832b29ee0b240e4802d04ca0adc5b2834f097e038c2b7931f02ee1b2c063896b058216ec2cc835f0572)))) (q (q (ReplayFast.packedGroup 6 0x4029920f018217940f295fd043657c4119804d0c2e11f410e930b0f7e044c009805f8fe20934a02404d8042449c1a684b70fdd0086a5b82b1057609a40b7874b0f7e03cc3b88021052a5252000c21b2be2014c9f886530cae15442fe86150c261f7c0378001009a017cafe94b700c301cc1a6405f809e018a026c05304562c3ca728333059a00d4028805f031e53bc1a54035abee127c1a5803500622d949668334800301bc10d86530c264fc402680010e76127c01a80310bad0006030805304364fc4037804d241e030cafe95f70cae1f7c32986130c2a17f42a89109253257c42228331023e00041a482d1069a019c1ec82bb15560ed2000c5a1023e00040328145041d019608f83170112206c83186350f5252dc373406184364fc4037804d241e030c49e802b2bfa0cc4afb85a10ca617f494c826f0456007c16d81e30376020c40c881b2332418c6cc863505c6243c446838f0872112c13380d90212042c0ab951e809b111410d86570fbe4a6402986530aa2017ca6b8867018608ac08f804d06662c3c10b81810695013610d93f10ca6154432b87df00be013402786130c2a4a64af8912727a652dc1a08203054a27aa02fc04f00a602d43a4828c80b3185c0eb4053a3820022021c37112da103c14940418c460532016c03f1182233427f93bb28d5009605a8024804f01f4966812508523262012d08300310076001803d0032007483c80b705a601c200ec03b000600641e88055001215bc09682db05be078cacc801d01b60cac169803d12d500761868287254a056a001c03b00320f4402a80090006012c00e801907a20154001804b0076002419c8b7710e6217c5c882ed061207d4030931f004a2be40a64025811a0d3c02e8ab11ec9007619c830904920a1c952818c800700ec00c8055001215bc001801d046a03e4110832b042e0d6429d401d8076000c02b84bf06120d3c95b801907a2001402a8439035e107400e802701ea24141f48937005a0b2c0b28024805b006402a8009007601d45bb887900e2022c95283bc804f00ec20e84bf0612009c06f8b48804f00ec02a84390ade0e0a012cb87126e2e2200ec03b003215bc1958bdf00120074178853a803b10740d784bf06121b2c19b827d076d006601d801924c6015421c931f079e07fa00cc05500124adc01d80250032009c0028339009602340f384ef0b2a0e7c186804110e6466442f804300b2168400e814c804f006402a80090076009c1a880750442036489d808b289a138c06d4027a276006402a80090076009c016805303c60e2c03582da80a700ec00480550032009c147402d804e00f427182de804f0e7c49e802b0596009c42d903f20d22e6412a89ed046900660128055001200ec13682a3047601f41868019032a00b41438292805b0cd40f78116803300ec18680090546015411d859510ea211400c8055047600ec20e80b500124c7493f81a90526108cafd9228804b00ec0018055256e08ac21c802d004a002402b8053070d015600480bd256e48642b780c91dd6185c068802b0bb2178c23e80550d8a01fc124829302be054c032405d810e093a029c21706a20cd41ae8b9103ba0cca01dd2b7007615bc119403b8076014c08f832d03f253e457b825f023e1f34374811f0f9a05e2029c55f0077158c02986d10d8a15bc08f88f715ee0fcc02a802b254a017c03f803b04920a4c0af82db02a600fc02e880b0d1a21c45cc808a80bf015420c800b00be057a03fc00500be09b40c685ab0aea00fc93481970bb20d4a029c563023e2bdc47b832d0ade01fca40847d07ea19fc34486730bfa184c0518053059a0d5486c4053800a017c029407f8552078400780d680ab095402a833880e7463cb4f40718ade018417b405380a6012a035c1cb0b29019627c946e80a706dc07b40338e8a525a013c30d2a150096004811f000e08ac0ff8293041e095498f81dd0115001e001811f004a0fcc0048025008e0bbc0748003023e001ca5e82230c2e4abc013803300a60d348c782bb00ca0a2c775924d0bd21afa032c5971dd5014e30b8223008e0a12019c2ef008e1f0432a951b231d009e2f58eea800f002400380a1004a08ac87580050ad603a42e38189004e0bdc30582330da644dc867806b06660d4495c834a800f009c004802505de001c1a4801f13660efa003c007073a009c004802501d216841158033000a020c40a88191036207c81f919920c6014c30183950c6a1ea4032833305e20a8c12d809a80cb26cc1dd83ee80a700241ee8234806700941ce80e9087a16e4041881910364664831803306b20382019c02501d216e42e5843d0b4248b4032827b01c1001e01282ef0012009c00380da804f08ac0129577000a009c00480330142071c07485a12af500ce11580252aee001401380e90b42000c08f96150516053cabd4027804a112400480e90006047c0088027014216dc2e2868d0c81009e11580252aee000c08f832900e20024013804705de03a430e90ff0066017c00d82690aa2088c02992ae80e300940088449001203a403880a10b6e17142b5930b05ed01c601289b3004a08b4004834902da15d41158071000a0bd4af5827e80e355dc0124065820a08bc99f40258006047c012802b0ad602ba012c003023e0094032802b0f9a01c422d80a680e304ac0048263060e) (q (ReplayFast.packedGroup 6 0x14601c834f007a0902027c001003a00249528420809b170c2b2863e806700cc1a78623007a15ac0c385810dba0402019c00100665a34113404184aa002c0af403980f2002c12982f0806f01e400582f08067188c02a4031846e2962017c02f2246438496d9214805b088c000914f280e02c2015d2e301f6074a012c0c5068e26ec2a985848043188c00380010081006e8d68a6c802f187400081a9073a44fc11f401582620832009c175044215d4a048a790a8a206445f8815118e00fc28092d109fe0cfcb694001802e08ac0098b0f069e0f7c1c983910002014c00a80c3016a0ccc1a8834b065e4ae427087c51be1005e00b822b00262c3c1a783df002a0c2c06180b50695005e00983d507c2000449e822b161e0d3c17983df00a600541a680c306660d740368350802b014c10d85df0519004e00d822b043624f402995f10002004c00b85e500de00542f585e9004200943c2895112220b8c5c0894f1266096405a89c505ce047c016832f16e5009610d893d00a657c40008013002e179403785e3002a17ac2f4801b004207941158b8305c624548558025224e0d045be953705e610245bc87ef0fe2192c3b3802b023e113c985842f16e900ae21c8473098612545bd402184560fc401082e3121e252c0158add004a10041fe912705e62e7a015c40327261bc43c0840507fe2b6c3a78ad315aa2b5c1dc8ade80432b642028b828037086caf88017002a17ac2f285e900de014c115801b07860f141068853122a0b8c0108025224d00860108bf7080a2bfa010c3fd07fe2c2a00dc21b2be2005c00a85eb04b202d40378013000208ac00d8785128e25444a9884b2142244485582e3004200ac57f8499251e131c21c802d065e2bb2016c08f037900ae098820d0416124c252849d093206145fd90c317d9008612c80b50456139c270824d023e4c14033832f176a2bb459780ff0262057200dc01b043657c400b80150bd6096405a85e50bd201bc009800100a608ac0108bd900562fdc270811f00ce0cbc5e4402b961604c424c820d109e214441b88b502ba009494780f108722cec5f4843b265a2fca010c21b2be2005c00a85e50bd201bc0298025224e0082012c3d907ca2a84534813a804308ac171890d1096006c0378053004208342498499069a2f4a010c0170bc600542f5801b0bd201bc029813115ea1fbca9b87df231d006e10d95f1002e00542f585e50bd201bc000893d04560cc425095fd009e449c00d83c5026200843c28b0b16020b8c48a90ab098e0d5c5864021894225444a9891121560b8c57f84c706ae2c2200dc4a10036213c42988511296245445a82e3004a0084a898bfc804b252c17983f10f0a2fdc263835717fd00865d2837b15c9006e250820c802b004c037821b2be2005c01285ed04b202d40108141138a047c905893d0056178c0f285d90002014c197806712d62f8c2a88553054e08743ec90d90e961ba43d487e5068206a400a805904060184afe800d007204a40268399005a0e2c96f8349077e0b4200ac053002a006cafe93e10ce1009603781e50026000410d95f10062154401289c501f900c62fd817f03ca086caf8865d043a1f649e98aa105620aec86c86be8043079410d95f10a6a17ec010812f0c2a0f3432e402182fe14d40f2821b2be21544153821d0fb24f4c550920505620aec35f4017a54a00c410d93f1004257c432b87df154217e427383412bfa013c0318017001a194c30986150aa244241e990d90066043c09089a880671ad433880dd0fe100c610d86570fbe014c037918f043657c401086570fbe194c309861500a601bc88480310bea17343a5803721b200ca01bc21b0ca6184c30a95f100a600c401086570fbe05242fa85cd0e9601cc3538747068204840874031804200c2019c2b50ce100c610d86530c26014c9f885f50bf214d4019924d2ce10086029821b0cae1f7c32986130c2a01bc94c80012be224f40b593d302e605fc02780ef154229a48c795f7092e00dc29a92050d7d004e10d95f10186219c12c802117d612dc00986568043030c10d95f10bbe57a2000c6230001004e2f6858280030194009800100be17ac0288597043657c402992630bca01ac2eb8021006201c43da874b296e09ac0b78073068204841509637054901ce26a84e70e8e2a82038c05300a2017c93180010026165c032806b0042179410d95f10fce1fc412d87d909ce1d2c550874702dd01ae03780530c1615ac0b387c302f61fc2032c21b2be2004c000873b0ece1dac2f285e90fe21b0c16b912680bf178c0004051802600042f49036802754fc931920b127a004c0288039002a00042ec826f00a60084271805902820136015804d05a20b6c12a815f0aea4bcc04e40598436185c25581a72ace12ca026c05f009a0d2417a805902d9017e0f182df02b60166301855d0e49013697888151032231c40688bf006a07540f48181085900d6392851720a613fc28082ab171900861158b0f06d20ccc10b82cd16ca0d2c0c7860309de53b2009d20b002600d416640138002014c90780c10bca0794afe821b2be2004c2a882a7043a1f6402680210699013610d95f1241e079400982a70fb252dc02695fc805b118445588a9103a02241a4802d02d901362a8821b054e1f6410e80c100a6463c02c83ad06521b94218805e8027) (ReplayFast.packedGroup 6 0x205481f8047032202aa02fc58700c9016e02f805b00cb000c00c82f880bf00ec02f805b0491017e032805b00be0012032c30b16ae016c01a40638c46047a014c02900be4b0a027c01d0049013609e841100ad0126006800706720f0408f403ba2c20124604804909c21f342b5803b08f6461a01dc049087200ec145804f0f9a13742b58cf10dda1ba431f804d0daa1b4c33985a1000a433c581834a809345843e18003003200242b58001230e012400581fa80931f0c9518003003200242b58001230e009402481fb008e4aba02cc025000e0be2009c0011482004c52c405780ae060a012c05700b10086012802080bf14dc010405d8a7e008202dc53d004100a6014802080ab02fc010405381660082023c0470041009e00180268047000c01140518c3a0732008c0110019013e00181888087000c0214045980e0082020c223280900fe00182b8807b000c151403980060a4a01bc00304fd00d6001826c8067000c11d402f80060652016c003066900ae001827a804b011c03d401f8c4600360068003007a007400f8025259a0142012c02b070d003601a919d001a000401c400d806a46740128051000600f40038057045600742b3801f00b24f6c40c91990a6a326434585a10a125544006967f006d009695b919d008200ac0da919d003e000c01e802d006e03640d58565222200945358032804b20648cc880d102a4674001803d000e054c278803f00b609c49558024805b159417b919d005e00b438484aa805f088c8ce800700ae08ac0058059280e4abc2e1802e806b188c02a401386de017a001c01d00024a94001818d000e015c02c816d006600240ea801302ea1a3418592f1103a1ff4828825d12be047c5bb801b03d1004e95280030012075400e816d053200ca008c30b05f1000e0098003003a007a001cc9d003a000400180130022001c82a880b10e200245cc83488023000400280350022007401a80010006001c02b80590d1a011400d800900260d240008003000e0b443658575007e13c417a82011b52062c40592fc808b002400983490002000c003805705a21b2c2ba805909e2471c17a8603055e226c08f88bf065255ba008c013017200441a587ba806b004c00e807680270004001800700ae143c0408059006a013c0298c9d000a01149688009011601d400d801280a700040788003006a013c02e861d000e4b4400480750aea4bc440a8819118e203445f940d28de13fc1218500809f00d40128549006a00940008003000e03c440a8819103e231c40688bf0012327402980050aea51bc27f8501281a05443ae8675009e18749a6404f809e01440818532806b002401a405da73e001201ac0350002000c003805d000a018c0328407010a047c18287cd2e12202c39f4065800201740028003000e00d440c880d117e414c28082c10ce62adc6014063800201740028003000e00d4137805300c6532434d869d0d3e05bc0328819101a22fc829946f09fe14040ac822480cb0104a328209006e039c08f40638002000c00388c911a2205c4099465041251bc01b965b023d01769cf80359906000400280450002000c003800900ba13c4078868d006a09541a18575246e0c2c97892f3286a4be4987881d11921634160875d0ffa53242d8818b27da1a74478811f083e235a01ac68d0002000c003826f007e071c9ed957b103a205440c881b0b4222ac463880d117e215c829946f006a0b0416782c7029605443bc818b28b6047c1cc84bf062e118c6568627022a45fa02ec26f0002000c003805100a6071c9ed8575102a2064463880d190600148a8957b20a651bc5e7949c8007000c002806305f201940108067011a017409f40678006320c0024065800601a4002406380064eac00240038072018c00182f880c7018c0108009067215d418d803906460c2c968930f010a4be4a1a808d0ce61d7440e881510320b0416782c70ffa231c406818b0e4a5274a37811f0912105c2c581330d3a51da031c009067200e49df80b305f24bc440e87fd045a0f8a005c00b14d900b6005802c8093002c02440618016018202ec00b00b9006e005801a80bf002c8b440598016034a02ac00b05c1014e00582de80a3002c16d404f80160b52020c00b05a500f600582668073002c12740378016078a019c00b02b5009600580da803f007c005c0012cee002c01292a50831002eb3b800b006600dc0128234801700dcb3b834f00560024005928700ea10d400482ef0042013cb8f8819233245dc64e82a2806f00dcaa5834f0056002a01bc34f0056002cb3b86f30072010401b834f005648d201cc04f2cee1bcc0298037069e00ac9ed881d0ffa002c14d805526c2165408f403194be00c4520402b8c4600f2005d2a5009e59dc002802505de0084040803300a610640d680391032203445f805100163f14829946f09fe0a8c8a882c1029605640a885a1180619cc3ae80410c06168c02c831f005501661b0841900a600e440a903f103a1ff40278081008a06b41778021069e01541b282c504e619d421382fb02c6064a028d677004a1064029804f03aa014402a89d12d1a047a028c039102a40fc40e87fd063e1a3437487a900a256ac08f4051809e53fca0080cc807351940274025869e009401e803906e60094028404facee013a02ac075001605d2029c0330239))) (q (ReplayFast.packedGroup 4 0x400480070492000c0288035010200440448047102a40fc0c880b105da2e440fe8617235a3bac2558beb0bba1f6486c8060801b006401d814b0102000400480070022011c1248035000601440448815207e064440e8887001a02c4198835f0582004c02580d7001e01740104013803200ec04080010012001c0088047049200d400180510112205481f8191103a221c00680b106620d7c2008603289644d4a75849d002a0584427400b803607f40094009807600640408001004a000c004800b008607f40098a5f001a4a94530803102a600e4016802b007a00cc01786030286008c2ba8883007e077c9438215062a009a009c01914b2342400080030026290426d8056806300ec0408001004a002c0218249006a0b8c0ce890f1032252c8cc8250803f007401b4019803e08ac3118007009e188c00180190076007c3118007001a12fc001822b0976342400d804303fa00c402b804d0816293c52a959314c1007e00084bb2d16007c01d80410c4600d40318249039e000c25e8009003201940088025040a48940058a5f102a206402582e3207e466430180d924a2568c486843b1096005408340418076011402a824900a600440328035244a20743fe8003040a002403183390092122420a8040808b016c02f8045007609241858035244a) (q (ReplayFast.packedGroup 2 0x3400e82d100b2005c005400d8012001c0028153003d0026002800100c9001601d8001000602040048007049200d45c882ed0022014404488192332003c00680130096036400240138076003c00680010012001c124800300a200d40408011011220648cc82ed1722035c06a8005887e00a4002400f8076) (ReplayFast.packedGroup 0 0xc86a800080071584000c03b000600040028009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42436 : (runProg 6 (evenMask 217) (s42436,get4 s42436 0) p42436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h47 h52 h54 h71 h85 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u71 Z1999 71) 101) 111)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s42436 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7691,(R u1 Z9 1)⟩,⟨Z721,Z4448,Z721,Z721⟩,⟨(R u27 Z1402 27),Z5879,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2284 37),Z6720,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z247,Z3545,Z247,Z247⟩,⟨(R Z904 u2 2),(R Z4802 u8 8),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1544,Z6056,Z1544,Z1544⟩,⟨(R u116 Z2570 116),Z6905,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z472,Z3742,Z472,Z472⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5009 u124 124),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6262,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2829,Z7196,Z2829,Z2829⟩⟩,⟨⟨(R u108 Z611 108),(R Z4008 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1251 u120 120),(R (R Z5294 u112 112) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),Z6460,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7401,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3401,Z7785,(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z764 71),(R Z4572 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1457,Z5963,Z1457,Z1457⟩,⟨Z2332,Z6764,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z331 71),Z3591,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z933,(R Z4840 u8 8),Z933,Z933⟩,⟨(R u27 Z1570 27),Z6079,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2616 u52 52),Z6934,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z504,Z3783,Z504,Z504⟩,⟨Z1135,Z5086,Z1135,Z1135⟩,⟨(R Z1814 u103 103),Z6310,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2916 57),Z7239,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4084 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1325,(R Z5383 u112 112),Z1325,Z1325⟩,⟨Z2117,Z6497,Z2117,Z2117⟩,⟨(R u121 Z3144 121),Z7444,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3443,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z805,(R Z4733 u8 8),Z805,Z805⟩,⟨Z1504,Z5992,Z1504,Z1504⟩,⟨(R Z2377 u112 112),Z6791,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨(R u71 Z387 71),Z3637,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z989,(R (R Z4869 u8 8) u112 112),Z989,Z989⟩,⟨(R Z1628 u64 64),Z6190,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z6973,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1181,(R Z5120 u112 112),Z1181,Z1181⟩,⟨(R u37 Z1878 37),Z6344,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2938 121),Z7297,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z683,(R Z4164 u112 112),Z683,Z683⟩,⟨(R u27 Z1362 27),(R Z5457 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2152,Z6545,Z2152,Z2152⟩,⟨(R u128 Z3197 128),Z7512,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3493,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4765 u8 8) u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1525,Z6034,Z1525,Z1525⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6831,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z429,Z3690,Z429,Z429⟩,⟨Z1027,Z4937,Z1027,Z1027⟩,⟨(R u128 Z1648 128),Z6234,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u118 Z2796 118),Z7010,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R Z590 u44 44),Z3879,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1224 u8 8),(R Z5169 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6378,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,⟨(R u57 Z2956 57),Z7343,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,(R Z4304 u124 124),Z705,Z705⟩,⟨(R u91 Z1384 91),(R Z5601 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2200 108),Z6605,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u111 Z3251 111),Z7634,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,Z7703,(R u1 Z17 1)⟩,⟨Z727,Z4472,Z727,Z727⟩,⟨(R u91 Z1422 91),Z5906,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2299 u47 47),Z6725,(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3563,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z914,(R (R Z4809 u8 8) u120 120),Z914,Z914⟩,⟨Z1548,Z6060,Z1548,Z1548⟩,⟨(R u118 (R u116 Z2578 116) 118),Z6909,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨(R Z481 u2 2),Z3749,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u21 Z1097 21),(R (R Z5038 u112 112) u120 120),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1761,Z6285,Z1761,Z1761⟩,⟨Z2847,Z7205,Z2847,Z2847⟩⟩,⟨⟨Z624,(R (R Z4024 u8 8) u112 112),Z624,Z624⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5316,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2064,Z6464,Z2064,Z2064⟩,⟨(R u57 Z3110 57),Z7409,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u111 (R u71 Z770 71) 111),(R Z4588 u36 36),(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1470,Z5969,Z1470,Z1470⟩,⟨Z2342,Z6769,Z2342,Z2342⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3602,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z941 27),(R (R Z4845 u8 8) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z6095,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2626 116),Z6938,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z509,Z3791,Z509,Z509⟩,⟨(R u118 Z1139 118),Z5091,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u116 Z1847 116),Z6315,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2924 57),Z7249,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z671,(R Z4108 u120 120),Z671,Z671⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨Z2134,Z6502,Z2134,Z2134⟩,⟨Z3158,Z7453,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z814,(R Z4742 u8 8),Z814,Z814⟩,⟨Z1508,Z5998,Z1508,Z1508⟩,⟨(R Z2381 u112 112),Z6797,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨Z391,Z3644,Z391,Z391⟩,⟨Z1000,(R (R Z4901 u8 8) u124 124),Z1000,Z1000⟩,⟨(R Z1632 u64 64),Z6198,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u37 Z2714 37),Z6982,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨(R u71 Z1193 71),Z5127,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1883 37),Z6357,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2944 121),Z7305,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z687,Z4184,Z687,Z687⟩,⟨(R u27 Z1368 27),(R (R Z5491 u112 112) u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2157 108),Z6564,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u118 Z3201 118),Z7520,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z178,Z3512,Z178,Z178⟩,⟨(R u65 Z859 65),(R (R Z4781 u8 8) u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z6840,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3707,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u116 Z1031 116),(R Z4956 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1652 128),Z6238,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u118 Z2801 118) u120 120),Z7176,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3883,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1228,(R Z5190 u124 124),Z1228,Z1228⟩,⟨(R u101 Z1938 101),Z6395,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2979 121),Z7353,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z709,Z4336,Z709,Z709⟩,⟨(R u91 Z1389 91),(R (R Z5635 u112 112) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),Z6621,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7643,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7733,(R u65 Z22 65)⟩,⟨Z753,Z4496,Z753,Z753⟩,⟨(R u91 Z1428 91),Z5919,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z6750,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z288,Z3569,Z288,Z288⟩,⟨Z922,(R (R Z4822 u8 8) u120 120),Z922,Z922⟩,⟨Z1552,Z6066,Z1552,Z1552⟩,⟨(R u116 Z2582 116),Z6918,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z488,Z3762,Z488,Z488⟩,⟨(R u21 Z1103 21),Z5073,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1786 u36 36),Z6294,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7213,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4040 u8 8) u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5340,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),Z6472,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z3123 57),Z7426,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3420,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z787,Z4616,Z787,Z787⟩,⟨(R Z1495 u85 85),Z5974,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2351 u38 38),Z6777,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3615,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z967 91),(R Z4853 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),Z6176,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2676 116),Z6948,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3828,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1148,(R Z5099 u124 124),Z1148,Z1148⟩,⟨(R u116 Z1854 116),Z6319,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2928 57),Z7259,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,⟨Z1350,(R Z5433 u36 36),Z1350,Z1350⟩,⟨(R Z2140 u44 44),Z6510,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3181 u64 64),Z7466,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3465,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z824,(R Z4753 u8 8),Z824,Z824⟩,⟨Z1512,Z6006,Z1512,Z1512⟩,⟨(R (R u111 (R Z2429 u103 103) 111) u112 112),Z6818,(R (R u111 (R Z2429 u103 103) 111) u112 112),(R (R u111 (R Z2429 u103 103) 111) u112 112)⟩⟩,⟨⟨Z399,Z3651,Z399,Z399⟩,⟨(R Z1011 u52 52),(R Z4914 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1640,Z6204,Z1640,Z1640⟩,⟨(R u118 (R u101 Z2729 101) 118),Z6990,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨Z570,Z3863,Z570,Z570⟩,⟨Z1205,(R Z5135 u124 124),Z1205,Z1205⟩,⟨(R u101 Z1891 101),Z6365,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),Z7314,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z691,Z4256,Z691,Z691⟩,⟨(R u27 Z1376 27),(R Z5538 u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2161,Z6572,Z2161,Z2161⟩,⟨(R Z3233 u64 64),Z7529,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z185,Z3519,Z185,Z185⟩,⟨Z885,(R Z4788 u8 8),Z885,Z885⟩,⟨Z1535,Z6044,Z1535,Z1535⟩,⟨Z2537,Z6850,Z2537,Z2537⟩⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨(R u116 Z1035 116),(R Z4972 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6249,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u118 Z2805 118) u120 120),Z7180,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨Z603,(R Z3979 u8 8),Z603,Z603⟩,⟨Z1233,(R Z5212 u36 36),Z1233,Z1233⟩,⟨(R u37 Z1959 37),Z6452,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2998 u124 124),Z7362,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z713,Z4404,Z713,Z713⟩,⟨Z1394,(R Z5677 u124 124),Z1394,Z1394⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6665,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z7652,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7746,(R u65 Z27 65)⟩,⟨(R u71 Z758 71),Z4548,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1450,Z5954,Z1450,Z1450⟩,⟨(R u101 Z2320 101),Z6755,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3575,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z929,(R Z4829 u8 8),Z929,Z929⟩,⟨(R u27 Z1559 27),Z6071,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u118 Z2586 118),Z6923,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z498,Z3776,Z498,Z498⟩,⟨Z1112,Z5077,Z1112,Z1112⟩,⟨Z1791,Z6304,Z1791,Z1791⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),Z7230,(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z645,Z4060,Z645,Z645⟩,⟨Z1307,(R Z5348 u120 120),Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z6493,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3137 121),Z7435,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z88,Z3436,Z88,Z88⟩,⟨(R Z798 u8 8),Z4704,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1500,Z5985,Z1500,Z1500⟩,⟨Z2362,Z6783,Z2362,Z2362⟩⟩,⟨⟨(R u71 Z383 71),Z3620,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u91 Z979 91),(R (R (R Z4861 u8 8) u36 36) u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z6185,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z6953,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1161 21),(R Z5112 u124 124),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u116 Z1860 116),Z6328,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2933 121),Z7281,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z679,Z4144,Z679,Z679⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u108 Z2145 108),Z6534,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 Z3188 128),Z7503,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨Z149,Z3475,Z149,Z149⟩,⟨(R Z828 u112 112),(R Z4757 u8 8),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1518,Z6022,Z1518,Z1518⟩,⟨(R u111 (R Z2434 u103 103) 111),Z6823,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩⟩,⟨⟨(R u1 Z411 1),Z3666,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1021,(R Z4930 u112 112),Z1021,Z1021⟩,⟨Z1644,Z6226,Z1644,Z1644⟩,⟨(R u101 Z2740 101),Z6999,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z582,Z3873,Z582,Z582⟩,⟨Z1214,Z5146,Z1214,Z1214⟩,⟨(R u101 Z1901 101),Z6370,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2952 57),Z7334,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z701,(R Z4276 u36 36),Z701,Z701⟩,⟨(R u91 Z1380 91),(R (R Z5569 u112 112) u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,Z6580,Z2170,Z2170⟩,⟨(R u128 (R u111 Z3240 111) 128),Z7540,(R u128 (R u111 Z3240 111) 128),(R u128 (R u111 Z3240 111) 128)⟩⟩⟩,⟨⟨⟨Z190,Z3525,Z190,Z190⟩,⟨Z894,(R (R Z4795 u8 8) u120 120),Z894,Z894⟩,⟨Z1539,Z6048,Z1539,Z1539⟩,⟨(R (R Z2562 u52 52) u54 54),Z6872,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z465,Z3721,Z465,Z465⟩,⟨(R u21 Z1060 21),Z4989,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6256,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2811,Z7191,Z2811,Z2811⟩⟩,⟨⟨(R u108 Z607 108),(R Z3992 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1241,(R Z5244 u124 124),Z1241,Z1241⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6456,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7375,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z717,Z4428,Z717,Z717⟩,⟨(R u27 Z1398 27),(R Z5736 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6715,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨Z3323,Z7665,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7695,(R u1 Z10 1)⟩,⟨Z722,Z4452,Z722,Z722⟩,⟨(R u27 Z1403 27),Z5890,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),Z6721,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3546,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z906 u2 2),(R (R Z4803 u8 8) u36 36),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1545,Z6057,Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z6906,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z475,Z3743,Z475,Z475⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5024,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1758,Z6264,Z1758,Z1758⟩,⟨Z2830,Z7200,Z2830,Z2830⟩⟩,⟨⟨Z612,(R (R Z4012 u8 8) u36 36),Z612,Z612⟩,⟨(R Z1252 u120 120),(R (R Z5295 u112 112) u124 124),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2059 u103 103) u112 112),Z6461,(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7402,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,Z7806,(R u65 Z62 65)⟩,⟨(R u111 (R u71 Z765 71) 111),(R (R Z4576 u36 36) u120 120),(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨(R u21 Z1461 21),Z5964,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2333,Z6765,Z2333,Z2333⟩⟩,⟨⟨(R u71 Z332 71),Z3596,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z934,(R (R Z4842 u8 8) u112 112),Z934,Z934⟩,⟨(R u27 Z1571 27),Z6080,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2621 116),Z6935,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z506,Z3784,Z506,Z506⟩,⟨(R u118 Z1136 118),Z5088,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1815,Z6312,Z1815,Z1815⟩,⟨(R u57 Z2917 57),Z7240,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1329,Z5388,Z1329,Z1329⟩,⟨Z2122,Z6498,Z2122,Z2122⟩,⟨(R u121 Z3149 121),Z7445,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3445,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z806,(R Z4736 u8 8),Z806,Z806⟩,⟨Z1505,Z5994,Z1505,Z1505⟩,⟨(R Z2378 u112 112),Z6794,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R u71 Z388 71),Z3639,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z990,(R Z4874 u8 8),Z990,Z990⟩,⟨(R Z1629 u64 64),Z6191,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z6974,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z554 91),Z3848,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u71 Z1182 71),Z5121,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1879 37),Z6353,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2940 121),Z7298,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z684,Z4168,Z684,Z684⟩,⟨(R u27 Z1363 27),Z5462,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2154 108),Z6546,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u128 (R u118 Z3198 118) 128),Z7513,(R u128 (R u118 Z3198 118) 128),(R u128 (R u118 Z3198 118) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3495,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u1 Z840 1),(R Z4766 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1526,Z6035,Z1526,Z1526⟩,⟨(R u57 Z2490 57),Z6833,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1028 116),Z4939,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1649,Z6235,Z1649,Z1649⟩,⟨(R u118 Z2797 118),Z7014,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z591 u44 44),Z3880,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1225 u8 8),(R Z5180 u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1935 101),Z6380,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2972,Z7344,Z2972,Z2972⟩⟩,⟨⟨Z706,Z4320,Z706,Z706⟩,⟨(R u91 Z1385 91),Z5606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6606,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,⟨(R u111 Z3257 111),Z7635,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3352,Z7706,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R Z746 u7 7) u47 47),(R Z4476 u36 36),(R (R Z746 u7 7) u47 47),(R (R Z746 u7 7) u47 47)⟩,⟨(R u91 Z1423 91),Z5907,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6729,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z284,Z3564,Z284,Z284⟩,⟨Z916,(R (R Z4810 u8 8) u124 124),Z916,Z916⟩,⟨Z1549,Z6062,Z1549,Z1549⟩,⟨(R u118 (R u116 Z2579 116) 118),Z6911,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨(R Z484 u2 2),Z3756,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1098 21),(R (R Z5039 u112 112) u124 124),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1762,Z6286,Z1762,Z1762⟩,⟨Z2850,Z7206,Z2850,Z2850⟩⟩,⟨⟨Z630,(R Z4028 u8 8),Z630,Z630⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z6469,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3112 57),Z7423,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z777,(R Z4596 u112 112),Z777,Z777⟩,⟨Z1476,Z5970,Z1476,Z1476⟩,⟨Z2345,Z6770,Z2345,Z2345⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3603,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u27 Z945 27),(R (R Z4846 u8 8) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z6169,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2627 116),Z6940,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨(R u118 Z1140 118),(R Z5092 u36 36),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 Z1849 108),Z6316,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2925 57),Z7251,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z672,(R Z4112 u124 124),Z672,Z672⟩,⟨Z1345,(R Z5427 u120 120),Z1345,Z1345⟩,⟨Z2135,Z6503,Z2135,Z2135⟩,⟨Z3168,Z7455,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z815,(R (R Z4744 u8 8) u112 112),Z815,Z815⟩,⟨Z1509,Z5999,Z1509,Z1509⟩,⟨(R u111 Z2420 111),Z6798,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨Z393,Z3645,Z393,Z393⟩,⟨Z1001,Z4905,Z1001,Z1001⟩,⟨Z1634,Z6201,Z1634,Z1634⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6983,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u71 Z1194 71),(R Z5131 u112 112),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1885 37),Z6358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2945 121),Z7308,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z688,(R Z4216 u36 36),Z688,Z688⟩,⟨(R u27 Z1369 27),Z5510,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2158 108),Z6569,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u118 Z3202 118),Z7522,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z179,Z3514,Z179,Z179⟩,⟨(R u65 Z866 65),(R Z4784 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1532,Z6041,Z1532,Z1532⟩,⟨(R u121 Z2519 121),Z6842,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨Z1653,Z6245,Z1653,Z1653⟩,⟨(R (R u118 Z2802 118) u120 120),Z7177,(R (R u118 Z2802 118) u120 120),(R (R u118 Z2802 118) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3884,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1229,(R Z5191 u124 124),Z1229,Z1229⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6449,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2980 121),Z7354,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z710,Z4348,Z710,Z710⟩,⟨(R u91 Z1390 91),(R Z5636 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),Z6622,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7644,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7735,(R u65 Z23 65)⟩,⟨(R u111 Z754 111),Z4508,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R Z1446 u124 124),Z5923,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6752,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨Z289,Z3570,Z289,Z289⟩,⟨Z924,(R Z4826 u8 8),Z924,Z924⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u116 Z2583 116),Z6920,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z491,Z3763,Z491,Z491⟩,⟨Z1106,Z5074,Z1106,Z1106⟩,⟨(R Z1787 u36 36),Z6296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7227,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4044 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5341,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2080 57),Z6485,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z3124 57),Z7428,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z790,(R Z4668 u112 112),Z790,Z790⟩,⟨Z1496,Z5975,Z1496,Z1496⟩,⟨(R Z2353 u38 38),Z6779,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u71 Z380 71),Z3616,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z971 91),(R (R Z4855 u8 8) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z6177,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2677 116),Z6949,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3829,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1149 21),Z5102,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1855 108),Z6320,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2929 57),Z7263,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z4132,Z676,Z676⟩,⟨Z1351,Z5434,Z1351,Z1351⟩,⟨(R Z2141 u44 44),Z6512,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3184 u54 54) u64 64),Z7477,(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z825 u112 112),(R Z4754 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1513,Z6007,Z1513,Z1513⟩,⟨(R (R u111 (R Z2430 u103 103) 111) u112 112),Z6819,(R (R u111 (R Z2430 u103 103) 111) u112 112),(R (R u111 (R Z2430 u103 103) 111) u112 112)⟩⟩,⟨⟨Z405,Z3661,Z405,Z405⟩,⟨(R Z1014 u52 52),Z4921,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1641 128),Z6209,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z6992,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,⟨Z1206,Z5137,Z1206,Z1206⟩,⟨(R u101 Z1892 101),Z6366,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2949 57),Z7318,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z698,Z4260,Z698,Z698⟩,⟨(R u27 Z1377 27),(R Z5539 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2162,Z6577,Z2162,Z2162⟩,⟨(R (R Z3234 u47 47) u64 64),Z7531,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z186,Z3521,Z186,Z186⟩,⟨Z887,(R (R Z4789 u8 8) u36 36),Z887,Z887⟩,⟨Z1536,Z6045,Z1536,Z1536⟩,⟨Z2541,Z6854,Z2541,Z2541⟩⟩,⟨⟨Z460,Z3716,Z460,Z460⟩,⟨Z1036,(R Z4975 u120 120),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6250,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2806,Z7182,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z604 108),(R Z3980 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1235,(R Z5215 u112 112),Z1235,Z1235⟩,⟨(R u37 Z1961 37),Z6453,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7364,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z714,(R Z4408 u120 120),Z714,Z714⟩,⟨(R u27 Z1395 27),(R (R Z5690 u112 112) u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6666,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,Z7757,(R u65 Z31 65)⟩,⟨(R u111 (R u71 Z759 71) 111),(R Z4556 u36 36),(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨Z1451,Z5956,Z1451,Z1451⟩,⟨(R u101 Z2322 101),Z6756,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3577,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z930,(R (R Z4831 u8 8) u112 112),Z930,Z930⟩,⟨(R u27 Z1564 27),Z6072,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6924,Z2594,Z2594⟩⟩,⟨⟨Z499,Z3778,Z499,Z499⟩,⟨Z1132,Z5079,Z1132,Z1132⟩,⟨Z1801,Z6305,Z1801,Z1801⟩,⟨(R (R Z2884 u52 52) u64 64),Z7232,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z647,Z4064,Z647,Z647⟩,⟨Z1318,Z5352,Z1318,Z1318⟩,⟨(R u121 Z2100 121),Z6494,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3138 121),Z7436,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z799 u8 8),Z4708,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1501,Z5986,Z1501,Z1501⟩,⟨Z2373,Z6784,Z2373,Z2373⟩⟩,⟨⟨(R u71 Z384 71),Z3632,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u91 Z980 91),(R (R (R Z4864 u8 8) u36 36) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,Z6186,Z1606,Z1606⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6957,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z541 91),Z3837,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1163 21),Z5115,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6341,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2934 121),Z7293,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z680,Z4148,Z680,Z680⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R u108 Z2147 108),Z6536,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u118 Z3192 118),Z7504,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3488,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z829 u112 112),(R (R Z4758 u8 8) u36 36),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1519,Z6023,Z1519,Z1519⟩,⟨Z2450,Z6827,Z2450,Z2450⟩⟩,⟨⟨(R u1 Z415 1),Z3668,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u116 Z1022 116),Z4931,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1645 128),Z6227,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u118 Z2784 118),Z7001,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R Z587 u44 44),Z3874,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1216,Z5159,Z1216,Z1216⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6371,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u57 Z2953 57),Z7335,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z702,Z4280,Z702,Z702⟩,⟨(R u91 Z1381 91),(R Z5582 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6594,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7544,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨Z191,Z3538,Z191,Z191⟩,⟨Z896,(R Z4797 u8 8),Z896,Z896⟩,⟨Z1540,Z6053,Z1540,Z1540⟩,⟨(R (R Z2563 u52 52) u54 54),Z6901,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4995 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,Z6257,Z1712,Z1712⟩,⟨Z2813,Z7192,Z2813,Z2813⟩⟩,⟨⟨Z608,(R Z3996 u8 8),Z608,Z608⟩,⟨Z1244,(R Z5255 u124 124),Z1244,Z1244⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6457,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7386,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z718,(R Z4432 u36 36),Z718,Z718⟩,⟨(R u27 Z1399 27),(R Z5737 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6716,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨Z3325,Z7676,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7697,(R u1 Z15 1)⟩,⟨Z723,(R Z4456 u120 120),Z723,Z723⟩,⟨(R u27 Z1404 27),Z5894,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),Z6722,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3547,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z908 u2 2),(R Z4804 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1546,Z6058,Z1546,Z1546⟩,⟨(R u118 Z2573 118),Z6907,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z478,Z3745,Z478,Z478⟩,⟨Z1095,(R Z5025 u120 120),Z1095,Z1095⟩,⟨Z1759,Z6269,Z1759,Z1759⟩,⟨Z2831,Z7203,Z2831,Z2831⟩⟩,⟨⟨Z618,(R Z4016 u8 8),Z618,Z618⟩,⟨(R Z1253 u120 120),Z5313,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R (R Z2061 u103 103) u112 112) u120 120),Z6462,(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R (R Z2061 u103 103) u112 112) u120 120)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7403,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3408,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u111 Z766 111),(R (R Z4580 u36 36) u124 124),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1463,Z5965,Z1463,Z1463⟩,⟨Z2336,Z6767,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z334 71),Z3598,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z935,(R Z4843 u8 8),Z935,Z935⟩,⟨(R u27 Z1572 27),Z6093,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2623 116),Z6936,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z507,Z3786,Z507,Z507⟩,⟨(R u118 Z1137 118),Z5089,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1817 u103 103),Z6313,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2918 57),Z7242,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4096 u112 112),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1330,(R (R Z5400 u112 112) u124 124),Z1330,Z1330⟩,⟨Z2124,Z6500,Z2124,Z2124⟩,⟨(R u121 Z3150 121),Z7447,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3446,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z809,(R Z4739 u8 8),Z809,Z809⟩,⟨Z1506,Z5996,Z1506,Z1506⟩,⟨(R Z2379 u112 112),Z6795,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R u71 Z389 71),Z3641,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z992,(R (R (R Z4886 u8 8) u112 112) u124 124),Z992,Z992⟩,⟨(R Z1630 u64 64),Z6194,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2700,Z6976,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1183,(R Z5123 u120 120),Z1183,Z1183⟩,⟨(R u37 Z1880 37),Z6354,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2942 121),Z7299,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z685,Z4172,Z685,Z685⟩,⟨(R u27 Z1365 27),(R (R Z5469 u36 36) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2155 108),Z6548,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u128 (R u118 Z3199 118) 128),Z7514,(R u128 (R u118 Z3199 118) 128),(R u128 (R u118 Z3199 118) 128)⟩⟩⟩,⟨⟨⟨Z172,Z3508,Z172,Z172⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4767 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1527,Z6036,Z1527,Z1527⟩,⟨(R u57 Z2493 57),Z6837,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3694,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1029,(R Z4945 u112 112),Z1029,Z1029⟩,⟨(R u128 Z1650 128),Z6236,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u118 Z2799 118),Z7025,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z592,Z3881,Z592,Z592⟩,⟨(R Z1226 u8 8),(R Z5184 u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1936 101),Z6393,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2977 121),Z7345,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4328,Z707,Z707⟩,⟨(R u91 Z1387 91),(R Z5615 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6607,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u128 Z3294 128),Z7637,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7710,(R u65 Z19 65)⟩,⟨(R (R Z749 u7 7) u47 47),Z4480,(R (R Z749 u7 7) u47 47),(R (R Z749 u7 7) u47 47)⟩,⟨(R u91 Z1425 91),Z5910,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),Z6748,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z285,Z3566,Z285,Z285⟩,⟨Z918,(R Z4811 u8 8),Z918,Z918⟩,⟨Z1550,Z6064,Z1550,Z1550⟩,⟨(R u118 (R u116 Z2580 116) 118),Z6915,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨(R Z485 u2 2),Z3758,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1100 21),(R (R Z5051 u120 120) u124 124),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1763,Z6288,Z1763,Z1763⟩,⟨(R (R Z2853 u103 103) u120 120),Z7207,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z637,(R Z4032 u8 8),Z637,Z637⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5320 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2070 57),Z6470,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z3117 57),Z7424,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z783,(R Z4608 u120 120),Z783,Z783⟩,⟨Z1483,Z5972,Z1483,Z1483⟩,⟨Z2348,Z6771,Z2348,Z2348⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3613,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u27 Z954 27),(R Z4847 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),Z6173,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2630 116),Z6944,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z511,Z3824,Z511,Z511⟩,⟨(R u118 Z1141 118),Z5093,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6317,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2926 57),Z7255,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z673,Z4116,Z673,Z673⟩,⟨Z1347,Z5431,Z1347,Z1347⟩,⟨Z2137,Z6504,Z2137,Z2137⟩,⟨(R (R Z3179 u54 54) u64 64),Z7459,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z817,(R Z4749 u8 8),Z817,Z817⟩,⟨Z1510,Z6000,Z1510,Z1510⟩,⟨(R u111 Z2424 111),Z6800,(R u111 Z2424 111),(R u111 Z2424 111)⟩⟩,⟨⟨Z395,Z3647,Z395,Z395⟩,⟨Z1003,Z4906,Z1003,Z1003⟩,⟨Z1635,Z6202,Z1635,Z1635⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6984,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z566,Z3861,Z566,Z566⟩,⟨(R Z1196 u85 85),Z5132,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6362,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2946,Z7310,Z2946,Z2946⟩⟩,⟨⟨Z689,(R Z4240 u120 120),Z689,Z689⟩,⟨(R u27 Z1371 27),(R Z5517 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2159 108),Z6570,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u118 Z3204 118),Z7523,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨Z180,Z3515,Z180,Z180⟩,⟨(R Z878 u85 85),(R Z4786 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1533,Z6042,Z1533,Z1533⟩,⟨(R u121 Z2523 121),Z6846,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3710,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u116 Z1033 116),(R Z4959 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1659,Z6246,Z1659,Z1659⟩,⟨(R (R u118 Z2803 118) u120 120),Z7178,(R (R u118 Z2803 118) u120 120),(R (R u118 Z2803 118) u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3885,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1230,Z5193,Z1230,Z1230⟩,⟨(R u101 Z1940 101),Z6450,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2981 121),Z7356,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,(R Z4356 u120 120),Z711,Z711⟩,⟨(R u91 Z1392 91),(R Z5656 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),Z6623,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),Z7646,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7739,(R u65 Z25 65)⟩,⟨(R u71 Z755 71),(R Z4516 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1447,Z5930,Z1447,Z1447⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6753,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨Z293,Z3572,Z293,Z293⟩,⟨Z926,(R Z4827 u8 8),Z926,Z926⟩,⟨(R u27 Z1554 27),Z6069,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u118 Z2584 118),Z6921,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z496,Z3764,Z496,Z496⟩,⟨Z1107,Z5075,Z1107,Z1107⟩,⟨(R Z1788 u36 36),Z6301,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2869,Z7228,Z2869,Z2869⟩⟩,⟨⟨(R Z643 u5 5),(R Z4048 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5342 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2083 57),Z6486,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z3132 121),Z7432,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z793,(R Z4696 u120 120),Z793,Z793⟩,⟨(R Z1498 u85 85),Z5976,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2354 u38 38),Z6781,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u71 Z381 71),Z3618,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u91 Z973 91),(R (R Z4856 u8 8) u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z6178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2683 116),Z6950,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3830,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1150 21),Z5104,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6325,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2930 121),Z7266,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,Z4136,Z677,Z677⟩,⟨Z1353,(R Z5436 u112 112),Z1353,Z1353⟩,⟨(R Z2143 u44 44),Z6525,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u128 (R u118 Z3186 118) 128),Z7501,(R u128 (R u118 Z3186 118) 128),(R u128 (R u118 Z3186 118) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3471,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z826 u112 112),(R Z4755 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1514,Z6008,Z1514,Z1514⟩,⟨(R (R u111 (R Z2432 u103 103) 111) u112 112),Z6820,(R (R u111 (R Z2432 u103 103) 111) u112 112),(R (R u111 (R Z2432 u103 103) 111) u112 112)⟩⟩,⟨⟨Z406,Z3663,Z406,Z406⟩,⟨Z1018,Z4924,Z1018,Z1018⟩,⟨(R u128 Z1642 128),Z6210,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z6993,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,⟨Z1208,(R Z5141 u112 112),Z1208,Z1208⟩,⟨(R u101 Z1898 101),Z6368,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7332,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z699,Z4264,Z699,Z699⟩,⟨(R u91 Z1378 91),(R Z5555 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2163,Z6578,Z2163,Z2163⟩,⟨(R (R Z3236 u47 47) u64 64),Z7533,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z188,Z3522,Z188,Z188⟩,⟨Z890,(R Z4790 u8 8),Z890,Z890⟩,⟨Z1537,Z6046,Z1537,Z1537⟩,⟨Z2551,Z6857,Z2551,Z2551⟩⟩,⟨⟨Z462,Z3718,Z462,Z462⟩,⟨(R u21 Z1044 21),(R Z4976 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6252,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2807,Z7188,Z2807,Z2807⟩⟩,⟨⟨Z605,(R Z3984 u8 8),Z605,Z605⟩,⟨Z1238,(R Z5219 u124 124),Z1238,Z1238⟩,⟨(R u37 Z1970 37),Z6454,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7368,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨(R u27 Z1396 27),(R Z5691 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6668,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨Z3319,Z7658,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,Z7770,(R u65 Z32 65)⟩,⟨(R u111 Z760 111),(R (R Z4564 u36 36) u112 112),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u21 Z1455 21),Z5961,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2329,Z6758,Z2329,Z2329⟩⟩,⟨⟨(R Z297 u69 69),Z3579,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z931,(R (R Z4834 u8 8) u120 120),Z931,Z931⟩,⟨(R u27 Z1565 27),Z6077,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2606,Z6926,Z2606,Z2606⟩⟩,⟨⟨Z501,Z3780,Z501,Z501⟩,⟨Z1133,(R Z5081 u112 112),Z1133,Z1133⟩,⟨(R Z1812 u103 103),Z6306,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7236,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,⟨Z1321,Z5354,Z1321,Z1321⟩,⟨(R u121 Z2106 121),Z6495,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3142 121),Z7438,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z801 u8 8),(R (R Z4712 u120 120) u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1502,Z5988,Z1502,Z1502⟩,⟨Z2374,Z6785,Z2374,Z2374⟩⟩,⟨⟨(R u71 Z385 71),Z3633,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z982 91),(R (R (R Z4865 u8 8) u36 36) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1608,Z6188,Z1608,Z1608⟩,⟨(R (R u116 Z2696 116) u120 120),Z6971,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3839,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1173 u7 7),(R Z5117 u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u116 Z1863 116),Z6342,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2936 121),Z7295,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z681,(R Z4152 u36 36),Z681,Z681⟩,⟨Z1357,(R Z5447 u112 112),Z1357,Z1357⟩,⟨Z2148,Z6538,Z2148,Z2148⟩,⟨(R u118 Z3193 118),Z7506,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3489,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z830,(R Z4759 u8 8),Z830,Z830⟩,⟨Z1521,Z6024,Z1521,Z1521⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6829,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z3670,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u116 Z1025 116),(R Z4934 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1646,Z6228,Z1646,Z1646⟩,⟨(R u118 Z2786 118),Z7003,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R Z588 u44 44),Z3875,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1219,(R Z5162 u124 124),Z1219,Z1219⟩,⟨(R u101 Z1932 101),Z6372,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2954 57),Z7337,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z703,Z4284,Z703,Z703⟩,⟨(R u91 Z1382 91),Z5587,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6595,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u128 Z3246 128),Z7555,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z192,Z3539,Z192,Z192⟩,⟨Z898,(R Z4800 u8 8),Z898,Z898⟩,⟨Z1542,Z6054,Z1542,Z1542⟩,⟨(R (R Z2567 u52 52) u54 54),Z6902,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z469,Z3724,Z469,Z469⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5000,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6258,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2815,Z7193,Z2815,Z2815⟩⟩,⟨⟨(R u108 Z609 108),(R Z4000 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1249 u120 120),(R Z5265 u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6458,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7399,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z719,Z4436,Z719,Z719⟩,⟨(R u27 Z1400 27),(R (R (R Z5771 u36 36) u112 112) u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z6717,Z2276,Z2276⟩,⟨Z3326,Z7688,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3343,Z7699,(R u1 Z16 1)⟩,⟨Z724,(R Z4460 u124 124),Z724,Z724⟩,⟨(R u91 Z1421 91),Z5898,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),Z6723,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3550,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z911,(R (R Z4806 u8 8) u112 112),Z911,Z911⟩,⟨Z1547,Z6059,Z1547,Z1547⟩,⟨(R u118 Z2574 118),Z6908,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R Z480 u2 2),Z3746,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1096 21),Z5028,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1760,Z6270,Z1760,Z1760⟩,⟨Z2843,Z7204,Z2843,Z2843⟩⟩,⟨⟨Z621,(R Z4020 u8 8),Z621,Z621⟩,⟨Z1254,Z5315,Z1254,Z1254⟩,⟨(R (R (R Z2062 u103 103) u112 112) u120 120),Z6463,(R (R (R Z2062 u103 103) u112 112) u120 120),(R (R (R Z2062 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3106 57),Z7405,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u111 (R u71 Z768 71) 111),(R Z4584 u36 36),(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨(R u21 Z1467 21),Z5966,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2341,Z6768,Z2341,Z2341⟩⟩,⟨⟨(R u71 Z343 71),Z3599,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u27 Z938 27),(R Z4844 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1580 91),Z6094,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2624 116),Z6937,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z508,Z3787,Z508,Z508⟩,⟨Z1138,Z5090,Z1138,Z1138⟩,⟨(R u108 Z1846 108),Z6314,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2923 57),Z7248,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1331,(R Z5401 u112 112),Z1331,Z1331⟩,⟨Z2126,Z6501,Z2126,Z2126⟩,⟨Z3155,Z7451,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3447,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,(R (R Z4741 u8 8) u36 36),Z811,Z811⟩,⟨Z1507,Z5997,Z1507,Z1507⟩,⟨Z2380,Z6796,Z2380,Z2380⟩⟩,⟨⟨Z390,Z3642,Z390,Z390⟩,⟨Z995,(R (R Z4887 u8 8) u112 112),Z995,Z995⟩,⟨(R Z1631 u64 64),Z6196,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u37 Z2712 37),Z6980,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u71 Z1184 71),(R Z5124 u124 124),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1882 37),Z6355,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2943 121),Z7301,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z686,(R Z4180 u124 124),Z686,Z686⟩,⟨(R u27 Z1367 27),(R Z5488 u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2156 108),Z6562,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u128 Z3200 128),Z7516,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z174,Z3509,Z174,Z174⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4768 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1528,Z6038,Z1528,Z1528⟩,⟨(R u57 Z2497 57),Z6839,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3696,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1030 116),Z4953,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1651 128),Z6237,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R u118 Z2800 118) u120 120),Z7173,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨Z593,Z3882,Z593,Z593⟩,⟨(R Z1227 u8 8),(R (R Z5187 u120 120) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6394,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2978 121),Z7347,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z708,(R Z4332 u36 36),Z708,Z708⟩,⟨(R u91 Z1388 91),(R Z5618 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2209 111),Z6608,(R u111 Z2209 111),(R u111 Z2209 111)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z7641,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7721,(R u65 Z21 65)⟩,⟨(R u71 Z752 71),(R Z4488 u112 112),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1426 91),Z5915,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z6749,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z287,Z3568,Z287,Z287⟩,⟨Z920,(R Z4815 u8 8),Z920,Z920⟩,⟨Z1551,Z6065,Z1551,Z1551⟩,⟨(R u116 Z2581 116),Z6917,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z486,Z3760,Z486,Z486⟩,⟨(R u21 Z1101 21),(R Z5070 u124 124),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1765,Z6293,Z1765,Z1765⟩,⟨(R (R Z2855 u103 103) u120 120),Z7209,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4036 u8 8) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5336 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2074 57),Z6471,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z3118 57),Z7425,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z784,(R Z4612 u124 124),Z784,Z784⟩,⟨(R Z1494 u85 85),Z5973,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2350 u38 38),Z6773,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3614,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u91 Z964 91),(R (R Z4852 u8 8) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),Z6174,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,Z6947,Z2646,Z2646⟩⟩,⟨⟨(R u27 Z515 27),Z3826,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1142 u85 85),(R Z5095 u112 112),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1853 108),Z6318,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2927 57),Z7257,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨(R Z2138 u44 44),Z6509,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7462,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3463,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z820,(R Z4752 u8 8),Z820,Z820⟩,⟨Z1511,Z6005,Z1511,Z1511⟩,⟨(R u111 Z2427 111),Z6804,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z396,Z3649,Z396,Z396⟩,⟨Z1006,Z4908,Z1006,Z1006⟩,⟨(R u128 Z1636 128),Z6203,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6986,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,⟨Z1201,(R Z5134 u120 120),Z1201,Z1201⟩,⟨(R u101 Z1890 101),Z6364,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),Z7312,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z690,Z4255,Z690,Z690⟩,⟨(R u27 Z1372 27),(R Z5528 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2160,Z6571,Z2160,Z2160⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z184,Z3517,Z184,Z184⟩,⟨Z883,(R Z4787 u8 8),Z883,Z883⟩,⟨Z1534,Z6043,Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6848,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z455,Z3712,Z455,Z455⟩,⟨(R u116 Z1034 116),Z4964,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6248,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u118 Z2804 118),Z7179,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨Z602,(R Z3976 u8 8),Z602,Z602⟩,⟨Z1232,Z5199,Z1232,Z1232⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6451,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2982 121),Z7360,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z712,(R Z4384 u36 36),Z712,Z712⟩,⟨(R u91 Z1393 91),Z5661,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2264 108),Z6624,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),Z7650,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z7742,(R u65 Z26 65)⟩,⟨(R u111 Z757 111),(R Z4528 u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u21 Z1449 21),Z5946,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6754,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R Z294 u69 69),Z3574,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z927,(R (R Z4828 u8 8) u36 36),Z927,Z927⟩,⟨(R u27 Z1558 27),Z6070,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u118 Z2585 118),Z6922,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z497,Z3775,Z497,Z497⟩,⟨Z1109,Z5076,Z1109,Z1109⟩,⟨(R Z1789 u36 36),Z6302,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z7229,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z644 u5 5),Z4052,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5343,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),Z6488,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3136 121),Z7434,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z87,Z87⟩,⟨Z796,(R Z4700 u124 124),Z796,Z796⟩,⟨(R Z1499 u85 85),Z5982,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2355 u38 38),Z6782,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u71 Z382 71),Z3619,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z977 91),(R Z4857 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z6180,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2689 116),Z6951,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3833,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1152 21),(R Z5111 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1859 108),Z6326,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2932 121),Z7270,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,⟨Z1354,(R Z5439 u120 120),Z1354,Z1354⟩,⟨(R u108 Z2144 108),Z6526,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u128 Z3187 128),Z7502,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R Z827 u112 112),(R Z4756 u8 8),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1517,Z6021,Z1517,Z1517⟩,⟨(R (R u111 (R Z2433 u103 103) 111) u112 112),Z6821,(R (R u111 (R Z2433 u103 103) 111) u112 112),(R (R u111 (R Z2433 u103 103) 111) u112 112)⟩⟩,⟨⟨(R u1 Z408 1),Z3665,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u116 Z1019 116),Z4926,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1643,Z6225,Z1643,Z1643⟩,⟨(R u101 Z2738 101),Z6995,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,⟨Z1210,(R Z5144 u120 120),Z1210,Z1210⟩,⟨(R u101 Z1899 101),Z6369,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2951 57),Z7333,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z700,Z4268,Z700,Z700⟩,⟨(R u91 Z1379 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,Z6579,Z2168,Z2168⟩,⟨(R u128 Z3239 128),Z7537,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z189,Z3524,Z189,Z189⟩,⟨Z892,(R (R Z4792 u8 8) u112 112),Z892,Z892⟩,⟨Z1538,Z6047,Z1538,Z1538⟩,⟨Z2561,Z6861,Z2561,Z2561⟩⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,⟨(R u21 Z1049 21),Z4979,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6254,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2810,Z7190,Z2810,Z2810⟩⟩,⟨⟨(R u108 Z606 108),(R Z3988 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1239,Z5235,Z1239,Z1239⟩,⟨Z2011,Z6455,Z2011,Z2011⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7371,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z716,Z4424,Z716,Z716⟩,⟨(R u27 Z1397 27),(R (R Z5735 u112 112) u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6714,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨Z3321,Z7661,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3380,Z7774,(R u65 Z33 65)⟩,⟨(R u71 Z761 71),(R Z4568 u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u21 Z1456 21),Z5962,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2330,Z6762,Z2330,Z2330⟩⟩,⟨⟨(R Z298 u69 69),Z3589,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z932,(R Z4838 u8 8),Z932,Z932⟩,⟨(R u27 Z1566 27),Z6078,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2613,Z6932,Z2613,Z2613⟩⟩,⟨⟨Z502,Z3782,Z502,Z502⟩,⟨(R u118 Z1134 118),(R Z5085 u124 124),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1813 u103 103),Z6308,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2915 57),Z7238,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4076,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1324,(R Z5370 u124 124),Z1324,Z1324⟩,⟨Z2112,Z6496,Z2112,Z2112⟩,⟨(R u121 Z3143 121),Z7442,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3441,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z803 u8 8),(R Z4720 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1503,Z5990,Z1503,Z1503⟩,⟨(R Z2376 u112 112),Z6787,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨(R u71 Z386 71),Z3635,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z985,(R (R Z4866 u8 8) u36 36),Z985,Z985⟩,⟨Z1620,Z6189,Z1620,Z1620⟩,⟨(R (R u116 Z2697 116) u124 124),Z6972,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u91 Z546 91),Z3840,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u71 Z1180 71),Z5118,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6343,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2937 121),Z7296,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2150,Z6540,Z2150,Z2150⟩,⟨(R u128 (R u118 Z3195 118) 128),Z7510,(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3491,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u1 Z833 1),(R (R Z4761 u8 8) u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1524,Z6033,Z1524,Z1524⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6830,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z424 1),Z3689,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1026,Z4935,Z1026,Z1026⟩,⟨(R u128 Z1647 128),Z6233,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u118 Z2788 118),Z7007,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z589 u44 44),Z3876,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1222 u8 8),Z5164,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1933 101),Z6377,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2955 57),Z7341,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z704,Z4292,Z704,Z704⟩,⟨(R u91 Z1383 91),(R Z5591 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),Z6596,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7633,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨Z193,Z3540,Z193,Z193⟩,⟨Z901,(R Z4801 u8 8),Z901,Z901⟩,⟨Z1543,Z6055,Z1543,Z1543⟩,⟨(R u118 (R u116 Z2568 116) 118),Z6903,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨Z471,Z3739,Z471,Z471⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5005 u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6261,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2824,Z7194,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z610 108),(R Z4004 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1250 u120 120),(R Z5282 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6459,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7400,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z720,(R Z4444 u112 112),Z720,Z720⟩,⟨(R u27 Z1401 27),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2281 37),Z6719,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3327,Z7689,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42436 ok42436)
