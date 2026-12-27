import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 1071953475719954480) (lf 57349)) (node (lf 59926672416805) (lf 126457260564582) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287651155091538) (lf 1144046257351671838) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852564565) (lf 1071977664975962163) (lf 7852564565) (lf 7852564565))) (node (node (lf 6198790635083801870468) (lf 878307490654584856) (lf 9445795936206219739228) (lf 6198790635083801870468)) (node (lf 11363716797751741530148) (lf 1144040758518464614) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 1080990366889197626) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 990866690986868744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253513) (lf 1144021518340046878) (lf 1253513) (lf 1253513)) (node (lf 12953493677) (lf 1144008873016803372) (lf 12953493677) (lf 12953493677)) (node (lf 15504007331) (lf 1062947927477813256) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 120952453726220) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552483) (lf 1135014320159031342) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 1135043455203901560) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091565) (lf 806241101328810020) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 738675005847797786) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3441023) (lf 8781650074967428808752) (lf 1204359)) (node (lf 131403519221927) (lf 1035944475614822484) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134471) (lf 9298113868637915480104) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 1062924286097981448) (lf 974951) (lf 974951))) (node (node (lf 11812348040) (lf 1134990678310223896) (lf 11812348040) (lf 11812348040)) (node (lf 1515671) (lf 810731505474502680) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344028) (lf 1144037464077221984) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824415) (lf 4563517452) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1008905282241953844) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 16576446476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162383) (lf 84666958954510) (lf 3162383) (lf 3162383))) (node (node (lf 3154452519) (lf 1116991672963498036) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 7822176177757792567324) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 1062947930162167856) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293515) (lf 1062934181703090202) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 107214061830190) (lf 1062970465587003460) (lf 4630814725)) (node (lf 1369129474381430824) (lf 1135024763170685014) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430052505) (lf 963880282963492908) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 693629114774667272) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147990681) (lf 1116978478823964700) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 1134992877669023772) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1135039061720793172) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590849) (lf 1071941381091704844) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122606218076311) (lf 878297596391964716) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1144019868133081152) (lf 12819325087) (lf 12819325087)) (node (lf 6913040425) (lf 130849266098188) (lf 6913040425) (lf 6913040425)) (node (lf 3277089) (lf 990888681219162126) (lf 3277089) (lf 3277089))) (node (node (lf 3288670245) (lf 1116994971498381370) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1080966175619760156) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 135804584968260) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391835) (lf 8117360116132747804708) (lf 3391835) (lf 3391835)))) (node (node (node (lf 891803995751907463) (lf 125357412974692) (lf 9445732873716808532038) (lf 891803995751907463)) (node (lf 132504104607889) (lf 1144037463741677664) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 9298185928430976794668) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 8191147077034557440008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671562903) (lf 109961767116830) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 783718703803252776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 1144052859924365436) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751857) (lf 1062946276330831884) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6510092313) (lf 1135014320024813612) (lf 6510092313) (lf 6510092313)) (node (lf 17248559281) (lf 1144031962760986710) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 122057803939854) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 1071965570347876366) (lf 3391797) (lf 3391797))) (node (node (lf 3959808045) (lf 131954483134528) (lf 3959808045) (lf 3959808045)) (node (lf 22549241934) (lf 1117024659453181980) (lf 22549241934) (lf 22549241934)) (node (lf 2023603) (lf 1153030368271532102) (lf 2023603) (lf 2023603)) (node (lf 3195245) (lf 999889283538616356) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 155655) (lf 3539321) (lf 8707755012281399296048) (lf 155655)) (node (lf 130304007577765) (lf 136352865214584) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 1080958479843557416) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 1153057309192093790) (lf 16712114405) (lf 16712114405))) (node (node (lf 7379454317793767399558) (lf 963853892469833752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416622757) (lf 138554572365948) (lf 12416622757) (lf 12416622757)) (node (lf 51133398294557) (lf 1080987068756918336) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 8191345235418162102280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 32437673631771) (lf 878297596123529256) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123821) (lf 109962840899630) (lf 16980123821) (lf 16980123821)) (node (lf 6778806341) (lf 3422666764) (lf 6778806341) (lf 6778806341)) (node (lf 3547567) (lf 140746078945292) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 109963243511860) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 8264843990133075312664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167116) (lf 990890335318802468) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195205) (lf 8781388854094412939290) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 107212585435160) (lf 108857020432452) (lf 1335435)) (node (lf 130853696299174) (lf 1135023663659057236) (lf 130853696299174) (lf 130853696299174)) (node (lf 14430036119) (lf 1117024660258488360) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 738665108095483912) (lf 2023655) (lf 2023655))) (node (node (lf 11812348040) (lf 878294296783290396) (lf 11812348040) (lf 11812348040)) (node (lf 1466519) (lf 711654512695427100) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 1144039663100477540) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 122052099031052) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6241361933) (lf 1026927928699289640) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 864793392700719162) (lf 8523358271) (lf 8523358271)) (node (lf 6913024071) (lf 12013142028) (lf 6913024071) (lf 6913024071)) (node (lf 3293455) (lf 792723697592205326) (lf 3293455) (lf 3293455))) (node (node (lf 11745435815) (lf 1144013270727770164) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 1080956280014962716) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 1153019922709741616) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244369) (lf 8781541976481743814682) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 107214867136570) (lf 1071978764487606340) (lf 1105927)) (node (lf 132503030849705) (lf 1026943869671735392) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239449) (lf 7896161321232462676012) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 8781343808202534502408) (lf 8523833403) (lf 8523833403))) (node (node (lf 14295670941) (lf 1144021518205829148) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 810734804009386014) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 1080990369439334496) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 891802890870751244) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 122058542669978) (lf 878307491996762156) (lf 122058542669978) (lf 122058542669978)) (node (lf 17114325151) (lf 126457260146790) (lf 17114325151) (lf 17114325151)) (node (lf 197920146898984) (lf 140754065293324) (lf 197920146898984) (lf 197920146898984)) (node (lf 3309861) (lf 1153018270220419086) (lf 3309861) (lf 3309861))) (node (node (lf 3825541129) (lf 109964048818240) (lf 3825541129) (lf 3825541129)) (node (lf 6375989319) (lf 8412670146501176623132) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541424) (lf 130849266237491) (lf 140753663541424) (lf 140753663541424)) (node (lf 3244381) (lf 90165322743844) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188972292462395396) (lf 16107724944) (lf 1062970465587003472) (lf 1188972292462395396)) (node (lf 8855301943827497320592) (lf 131956697751652) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 9298276000423524368428) (lf 6376087579) (lf 6376087579)) (node (lf 14020088513050675347548) (lf 891787497708224520) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 1008893187278503966) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 131952670801960) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838173) (lf 1112479277041090568) (lf 8657838173) (lf 8657838173)) (node (lf 141304224686273) (lf 5369266188) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1335331) (lf 109962840858670) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 1117015862554853472) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 135805658841102) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359031) (lf 129749620490254) (lf 3359031) (lf 3359031))) (node (node (lf 1342104577880981538) (lf 1135014321366990912) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107603027) (lf 7822194193255813709854) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 122057803939920) (lf 1859795) (lf 1859795)) (node (lf 3342701) (lf 8191345250811324891172) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 999895880608383024) (lf 548883)) (node (lf 1433647) (lf 139651399532611) (lf 1433647) (lf 1433647)) (node (lf 2007253) (lf 1080966176425066536) (lf 2007253) (lf 2007253)) (node (lf 16980549845) (lf 693629111150673928) (lf 16980549845) (lf 16980549845))) (node (node (lf 147337511018500) (lf 1026904287253135384) (lf 147337511018500) (lf 147337511018500)) (node (lf 2007221) (lf 139654084452478) (lf 2007221) (lf 2007221)) (node (lf 68725987057693) (lf 1117024661869101120) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 8707863076682223829000) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404369013426501156891) (lf 878304193193394216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980025501) (lf 131953073455150) (lf 16980025501) (lf 16980025501)) (node (lf 6778560549) (lf 98416625664012) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 1153042459476590604) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436549) (lf 963877534721294388) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1144024266716463128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298226494919463764140) (lf 1112518861339328548) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342661) (lf 8191147086930162090010) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 86871082819614) (lf 1071965570347876420) (lf 1597603)) (node (lf 1450033) (lf 1026938372113596502) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 7822257251347178405932) (lf 15101255893) (lf 15101255893)) (node (lf 8658034745) (lf 74772159512584) (lf 8658034745) (lf 8658034745))) (node (node (lf 1269907) (lf 109961632899100) (lf 1269907) (lf 1269907)) (node (lf 1368215) (lf 810733704497758236) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 136355549610104) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 738675003700232204) (lf 2105473) (lf 2105473))) (node (node (lf 1810589) (lf 131954482937896) (lf 1810589) (lf 1810589)) (node (lf 4228243487) (lf 1135009370343440442) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 120958292295692) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490073) (lf 990882084149297166) (lf 3490073) (lf 3490073))) (node (node (lf 15503515811) (lf 109964250529850) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 6862963500321660567580) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017742) (lf 108863664209988) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3391829) (lf 1071941381092147226) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 13423370384) (lf 990900775847329862) (lf 4764852231)) (node (lf 97318390276241) (lf 131956428857440) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950537) (lf 9298113870836938735660) (lf 16711950537) (lf 16711950537)) (node (lf 17114816747) (lf 738665111048454152) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087250788484) (lf 878296495940796446) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622745) (lf 963857191340261406) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 9298276029010826690656) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002337) (lf 1062939679260966924) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 4362330141) (lf 1026927928967725100) (lf 4362330141) (lf 4362330141)) (node (lf 8657575993) (lf 139651399680126) (lf 8657575993) (lf 8657575993)) (node (lf 893035) (lf 12013043726) (lf 893035) (lf 893035)) (node (lf 3309867) (lf 122052099473422) (lf 3309867) (lf 3309867))) (node (node (lf 97318121808009) (lf 963877535526600768) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 1080987066340999196) (lf 6375989263) (lf 6375989263)) (node (lf 111830139851395718072385586) (lf 140754065293380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3211615) (lf 1071946878650187812) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92919001325703) (lf 138551552508028) (lf 1071978764487606352) (lf 92919001325703)) (node (lf 483379) (lf 1135032463510175844) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 1144024268192858158) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 1062924286098440200) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7895918115861830975622) (lf 1035914785042776094) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 109962706681900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 135798813392904) (lf 17248821471) (lf 17248821471)) (node (lf 141303419248833) (lf 130849266237452) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1017911383462019235) (lf 1026916381881040942) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 1117018061578109028) (lf 1859779) (lf 1859779)) (node (lf 1639378441399468076) (lf 806241100657721370) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3522871) (lf 1062970465587003406) (lf 3522871) (lf 3522871))) (node (node (lf 1417261) (lf 116561655914580) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 9371720695450234617886) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 130849266335795) (lf 2007157) (lf 2007157)) (node (lf 3342703) (lf 8781650068370359042084) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 8191345257408394657840) (lf 1204357)) (node (lf 3154436111) (lf 1008922877850550356) (lf 3154436111) (lf 3154436111)) (node (lf 52232641372183) (lf 1117002670025932840) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 891787497707765768) (lf 16443416757) (lf 16443416757))) (node (node (lf 1216014782356905990) (lf 131951597019160) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93696104730989123072213014) (lf 1144050657881211000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 1135023667752697940) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358985967) (lf 9445804897225986129928) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6862900449933387776138) (lf 109964250382376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1135012671697354908) (lf 837768496401563700) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134156258156770) (lf 90167939727372) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244301) (lf 1071986461069115404) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1026927929504596020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 8264852999531353325596) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 891811144321777712) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293511) (lf 891797393312874522) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 94567664803884) (lf 129749620490308) (lf 2483101701)) (node (lf 35737416605737) (lf 131955757768790) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255881) (lf 9371783753541599313964) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 6051225685288554807304) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537345171) (lf 1008913529384468508) (lf 10537345171) (lf 10537345171)) (node (lf 1515577) (lf 1008892088102420508) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 8412724220483030745172) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 84667764260876) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 2080563215) (lf 1135014319756378152) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 1035933477075992640) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 122057803939852) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277083) (lf 1153011673150554126) (lf 3277083) (lf 3277083))) (node (node (lf 8486285992611741450374) (lf 1026922978950807610) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925259) (lf 9150359765465805717532) (lf 1925259) (lf 1925259)) (node (lf 9372026984762097385646) (lf 120952453627955) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3408215) (lf 8781650062872800903194) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208302727) (lf 117660831580246) (lf 1153030364848586822) (lf 11208302727)) (node (lf 132503030833297) (lf 1117015865977405536) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253227720) (lf 8412724198492798189612) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 792708305771692040) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080579607) (lf 837756396606275614) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 1116979578671136798) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 1117024664285020260) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358969537) (lf 891809487940616204) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6510092319) (lf 131954482970668) (lf 6510092319) (lf 6510092319)) (node (lf 17248559295) (lf 1135023663994601556) (lf 17248559295) (lf 17248559295)) (node (lf 16040960235) (lf 135802974158862) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 108857020432398) (lf 3211569) (lf 3211569))) (node (node (lf 792726454291169416) (lf 1026927930309902400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 9298185919634883772444) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1112510067527876678) (lf 2007251) (lf 2007251)) (node (lf 3342687) (lf 8707755005684329529380) (lf 3342687) (lf 3342687)))) (node (node (node (lf 92919001391241) (lf 711652313336627224) (lf 1153052355081388112) (lf 92919001391241)) (node (lf 1532083) (lf 1117019160754192486) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 1144024268595511348) (lf 14967070931) (lf 14967070931)) (node (lf 17249050869) (lf 8117459179931387346952) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 16980123835) (lf 1026915282704957484) (lf 16980123835) (lf 16980123835)) (node (lf 7181475939) (lf 74774777298952) (lf 7181475939) (lf 7181475939)) (node (lf 9482770506746634698944) (lf 999907975236206604) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 55528894308389) (lf 131954482987054) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 1144040758854008934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 990890334647713818) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 1071986461069115406) (lf 3522875) (lf 3522875))) (node (node (lf 3020201997) (lf 123158725681248) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1080987066475216926) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 140749501890640) (lf 8121131061) (lf 8121131061)) (node (lf 3506547) (lf 96762392510512) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 1153018270220582960) (lf 155653)) (node (lf 59926672416781) (lf 16107765899) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287650685304900) (lf 6862963506918730334248) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852564533) (lf 1153042462899437660) (lf 7852564533) (lf 7852564533))) (node (node (lf 7379382255801213173892) (lf 109961364463640) (lf 9445804944504986124382) (lf 7379382255801213173892)) (node (lf 1387172460663054386) (lf 1144040762276560998) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9224371956933029675162) (lf 1117024661466447930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549869) (lf 999873890375827464) (lf 16980549869) (lf 16980549869))) (node (node (lf 1515673) (lf 774711504212951080) (lf 1515673) (lf 1515673)) (node (lf 12953493661) (lf 810743600102408238) (lf 12953493661) (lf 12953493661)) (node (lf 15772442787) (lf 1071931485487259656) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 122052099571724) (lf 3318163) (lf 3318163))) (node (node (lf 99517145063587) (lf 1144021519413788718) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106338197510) (lf 1144050654458658936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057627309) (lf 135800692441124) (lf 132507057627309) (lf 132507057627309)) (node (lf 3522881) (lf 738675006653104154) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3506559) (lf 9445732861622180626480) (lf 1335431)) (node (lf 131404458762415) (lf 131955624009812) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134423) (lf 9298167911833444024360) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 1071931485486940168) (lf 974935) (lf 974935))) (node (node (lf 1187976) (lf 1135014318682636312) (lf 1187976) (lf 1187976)) (node (lf 2023609) (lf 1026904287588679704) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811278492) (lf 1035953272043389028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824383) (lf 108856348885004) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1946378253) (lf 1008898684836642856) (lf 1946378253) (lf 1946378253)) (node (lf 4362592315) (lf 131953476108340) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156708) (lf 108863664209932) (lf 134156258156708) (lf 134156258156708)) (node (lf 3211535) (lf 84667764260878) (lf 3211535) (lf 3211535))) (node (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 8264898035527627112476) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 1071953475719815216) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342667) (lf 1071941381092048922) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122437) (lf 98965711314996) (lf 1071977664975962180) (lf 1122437)) (node (lf 1369129474381414440) (lf 1135024766928781398) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868569) (lf 1026930677746794540) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 8117261021547782684680) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474329) (lf 1116999920441557020) (lf 14295474329) (lf 14295474329)) (node (lf 4362543145) (lf 756691608480841758) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 1080987070233313366) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889394241) (lf 1153006175592333324) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 104464276209814) (lf 878300894926897196) (lf 104464276209814) (lf 104464276209814)) (node (lf 17114325179) (lf 116561655496788) (lf 17114325179) (lf 17114325179)) (node (lf 8121016361) (lf 130853897093132) (lf 8121016361) (lf 8121016361)) (node (lf 3326241) (lf 999895880608120846) (lf 3326241) (lf 3326241))) (node (node (lf 2751766537) (lf 1116999922454822970) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 8265006121918684200988) (lf 6376005711) (lf 6376005711)) (node (lf 141303419347121) (lf 129749620391987) (lf 141303419347121) (lf 141303419347121)) (node (lf 3440987) (lf 8191147092427720228900) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 126456924602470) (lf 9445795924111591833670) (lf 1122313)) (node (lf 7084346957107568115856) (lf 1035953267949748324) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 1117024660526923820) (lf 6376104027) (lf 6376104027)) (node (lf 14020102025499227619436) (lf 8707655911099364409352) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893319) (lf 109964250300446) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 837761899331797032) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 98415417589768) (lf 8657838175) (lf 8657838175)) (node (lf 141304224751841) (lf 1071953475719790604) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1297089471254331416) (lf 1144008872681259052) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197695665) (lf 1026943870007279712) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 135804584968206) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 1153030364848504846) (lf 3424565) (lf 3424565))) (node (node (lf 7181033517) (lf 1116998270033264704) (lf 7181033517) (lf 7181033517)) (node (lf 184724396580942) (lf 6346436652957855711262) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 1153057307581481030) (lf 2056419) (lf 2056419)) (node (lf 3244397) (lf 1062939679261327396) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 8781541988576371720240) (lf 286727)) (node (lf 15906250925) (lf 138551888011388) (lf 15906250925) (lf 15906250925)) (node (lf 14832804051) (lf 9371720700947792756776) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 1153051258992459884) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454317793767399556) (lf 963877532842246168) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622757) (lf 138554572824700) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 9150593972437638709312) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089087) (lf 8707854069482969071624) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 810740301231980584) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980123805) (lf 1008901983707070510) (lf 16980123805) (lf 16980123805)) (node (lf 7315693637) (lf 12012601356) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 999920069864292364) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 109964250480692) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 9150395792063801491480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368016167084) (lf 1112510065246175268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3227973) (lf 792718201376342042) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 85771571781660) (lf 990900775847247940) (lf 1597579)) (node (lf 130854635831471) (lf 1135023667417153620) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609976631495) (lf 1135039058768003112) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 792708304429236232) (lf 2023639) (lf 2023639))) (node (node (lf 11812348040) (lf 878300893853155356) (lf 11812348040) (lf 11812348040)) (node (lf 1564839) (lf 756690508969213980) (lf 1564839) (lf 1564839)) (node (lf 69825498701915) (lf 131956832010342) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 129749619949580) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 1035920282600914984) (lf 1286299) (lf 1286299)) (node (lf 4228341807) (lf 1008908580776837178) (lf 4228341807) (lf 4228341807)) (node (lf 7449927751) (lf 7986610188) (lf 7449927751) (lf 7449927751)) (node (lf 3326223) (lf 90164517175310) (lf 3326223) (lf 3326223))) (node (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 9150341751067296202780) (lf 1794255) (lf 1794255)) (node (lf 140203773485231) (lf 1153018270221000752) (lf 140203773485231) (lf 140203773485231)) (node (lf 3293521) (lf 990876586591518746) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1006706695) (lf 105562781081664) (lf 1153043558988234820) (lf 1006706695)) (node (lf 106114751783057) (lf 1026943873429831776) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852233) (lf 8265096202707324796972) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 6493992579054663139336) (lf 17114833147) (lf 17114833147))) (node (node (lf 810733705035399300) (lf 756691608145297438) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639513) (lf 837756401773658142) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 1117024664016584800) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680481138641207360) (lf 90165322481676) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 122058542669974) (lf 109964250415148) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581121) (lf 16107765904) (lf 1581121) (lf 1581121)) (node (lf 197920146882600) (lf 98416625664014) (lf 197920146882600) (lf 197920146882600)) (node (lf 3326245) (lf 108856349327374) (lf 3326245) (lf 3326245))) (node (node (lf 97318121824421) (lf 109964250579008) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 8265105201110486532124) (lf 7449731143) (lf 7449731143)) (node (lf 140753663525040) (lf 130853897093188) (lf 140753663525040) (lf 140753663525040)) (node (lf 3277149) (lf 990882084149559332) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188972293469052934) (lf 136349106659448) (lf 1071977664975962192) (lf 1188972293469052934)) (node (lf 8855301943827363070096) (lf 1117018061242564708) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6107586587) (lf 9372062976718496792620) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025498824900700) (lf 74772159954952) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 783720902826508332) (lf 12819325083) (lf 12819325083)) (node (lf 8657838161) (lf 806241099449761800) (lf 8657838161) (lf 8657838161)) (node (lf 141304224555201) (lf 120952453627916) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 303139) (lf 109964250431534) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1135030261064368224) (lf 581699) (lf 581699)) (node (lf 1639370194860933164) (lf 140749501890574) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3408183) (lf 130849266335758) (lf 3408183) (lf 3408183))) (node (node (lf 1342130966160048162) (lf 1144019867797536832) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6107619411) (lf 8412490003615593103390) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 135804584968272) (lf 1859763) (lf 1859763)) (node (lf 3211631) (lf 8707854084876131860516) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 1062946276331094064) (lf 9518817198302440767492)) (node (lf 3288719375) (lf 139651400097918) (lf 3288719375) (lf 3288719375)) (node (lf 16443482325) (lf 1026930677478359080) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 738665108095467528) (lf 16980549813) (lf 16980549813))) (node (node (lf 147337511141389) (lf 1026927927625547800) (lf 147337511141389) (lf 147337511141389)) (node (lf 16443154597) (lf 1135043454868357240) (lf 16443154597) (lf 16443154597)) (node (lf 68725718556701) (lf 1135039060378615872) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 8781650052977196253192) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426366930962) (lf 864783496760524840) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16979959965) (lf 1116988374764159022) (lf 16979959965) (lf 16979959965)) (node (lf 59930162274341) (lf 135800021008396) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326217) (lf 1062971565098647564) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 1008905281906409524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512009) (lf 1080987066072563736) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 1071946878650048548) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3162439) (lf 8707655920994969059354) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 107212988088350) (lf 1153030364848504900) (lf 7158066364012550996100)) (node (lf 26941189365801) (lf 1026938375871692886) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 8412553061706957799468) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515448) (lf 990866690986328072) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1728659) (lf 109964250284060) (lf 1728659) (lf 1728659)) (node (lf 2023591) (lf 837755302262030364) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 138554572865660) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841401) (lf 792718200033984524) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302559) (lf 1116985075893731368) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 109964048859200) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 120954265763852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522841) (lf 999889283538255886) (lf 3522841) (lf 3522841))) (node (node (lf 11745419399) (lf 963877535123947578) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 7822194192156302082076) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017710) (lf 135802974158916) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3424597) (lf 1153006175592775706) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 116557897359444) (lf 999907975236288582) (lf 4764917767)) (node (lf 132503030833321) (lf 131956428505155) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101141145) (lf 9371900847131911159852) (lf 15101141145) (lf 15101141145)) (node (lf 17114816731) (lf 8117306057544056471560) (lf 17114816731) (lf 17114816731))) (node (node (lf 954862087519223940) (lf 783713205909569566) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622837) (lf 1008893187614048286) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 9372063005305799114848) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002305) (lf 1071946878649925644) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6509813789) (lf 1035922481624170540) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 1008922874427998292) (lf 8657575985) (lf 8657575985)) (node (lf 909419) (lf 7986511886) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 129749620391950) (lf 3326251) (lf 3326251))) (node (node (lf 101716168319113) (lf 1008911878976176192) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731087) (lf 9371954881531346681884) (lf 7449731087) (lf 7449731087)) (node (lf 2023669) (lf 108863664291910) (lf 2023669) (lf 2023669)) (node (lf 3244383) (lf 1153011673150816292) (lf 3244383) (lf 3244383)))) (node (node (node (lf 110512261111943) (lf 139647641542782) (lf 1153043558988234832) (lf 110512261111943)) (node (lf 417827) (lf 1144039659006836836) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 1080987067548958766) (lf 14832853203) (lf 14832853203)) (node (lf 16980599021) (lf 1071931485487398920) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253401) (lf 131951999672350) (lf 1253401) (lf 1253401)) (node (lf 12953542837) (lf 954857688666898476) (lf 12953542837) (lf 12953542837)) (node (lf 17248821469) (lf 891811141637423112) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171700960) (lf 140746078846988) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1351717) (lf 1026927929101942830) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139394) (lf 1135032460087623780) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104396091627) (lf 98416626008090) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 1071977664975962126) (lf 3359035) (lf 3359035))) (node (node (lf 3288703013) (lf 117661167083606) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 8264925058224903012382) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 130853897093200) (lf 8389599349) (lf 8389599349)) (node (lf 3359091) (lf 8781713118765142343716) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 8707854091473201627184) (lf 1335429)) (node (lf 4228243471) (lf 1026937272601968724) (lf 4228243471) (lf 4228243471)) (node (lf 12618104422856248672278) (lf 1144024267790204968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 74772159496200) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1216014783430647814) (lf 131954482806808) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515699) (lf 1144052853146370172) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 1144030867007455316) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 84664140283916) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8043492070650799079562) (lf 954855489308098600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135012671697289372) (lf 864790094165835828) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1099008066820260004) (lf 135800692178956) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 1153051255569743884) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113556504708) (lf 1035926879670681652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 1080950782456741916) (lf 876635) (lf 876635)) (node (lf 13503584176538450182222) (lf 98418102501424) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3162443) (lf 84667764604954) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 107213927612460) (lf 130849266335812) (lf 4630585349)) (node (lf 11215908654132681343016) (lf 131955758227542) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950551) (lf 9150449846254446313516) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 6493947543058389352456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147957907) (lf 1026906486276390940) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 1026906486611935260) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 1080987070099095636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808577) (lf 990876586591076364) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4228112399) (lf 1144006673658003496) (lf 4228112399) (lf 4228112399)) (node (lf 12953575583) (lf 131954281414720) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720617126) (lf 135804584968204) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326235) (lf 96761587040270) (lf 3326235) (lf 3326235))) (node (node (lf 1384489) (lf 1035930178205564986) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226382986) (lf 9297933718055750565916) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372022478413690945710) (lf 120958292295748) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3424599) (lf 792723698934480932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355786375) (lf 123154967126112) (lf 8191345269503022563398) (lf 13355786375)) (node (lf 106114751733905) (lf 1135030260728823904) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008923978503880856) (lf 1080987067414741036) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 7305703361494888349704) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 878304192522305566) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 1134993977180651550) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 1117024664419237990) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358904033) (lf 96762392346636) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4362313753) (lf 1116987274916986924) (lf 4362313753) (lf 4362313753)) (node (lf 141300197744817) (lf 1008923973939626070) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906726115) (lf 12013142030) (lf 15906726115) (lf 15906726115)) (node (lf 3244337) (lf 990900775847247886) (lf 3244337) (lf 3244337))) (node (node (lf 828755251310133384) (lf 1035933476740448320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130856783569094) (lf 1080990364875931676) (lf 130856783569094) (lf 130856783569094)) (node (lf 2007219) (lf 1112511167039520838) (lf 2007219) (lf 2007219)) (node (lf 3514795) (lf 8781541981979301953572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 756688309610414104) (lf 8707863122861712195676) (lf 110511187435657)) (node (lf 1466531) (lf 1117019164512288870) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 1144024268998164538) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 8707754990291166740488) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253527) (lf 1134993976845107230) (lf 1253527) (lf 1253527)) (node (lf 12550840477) (lf 131952939237420) (lf 12550840477) (lf 12550840477)) (node (lf 15504023779) (lf 135798813491208) (lf 15504023779) (lf 15504023779)) (node (lf 9482770504547611443392) (lf 1062958370958917644) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 55528894341157) (lf 1116988374428614702) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 136355549151352) (lf 1630279) (lf 1630279)) (node (lf 132507057823949) (lf 1112510064575086618) (lf 132507057823949) (lf 132507057823949)) (node (lf 3350935) (lf 1153051255569743886) (lf 3350935) (lf 3350935))) (node (node (lf 7315234853) (lf 125357748478052) (lf 7315234853) (lf 7315234853)) (node (lf 51132995625029) (lf 1080989265498505246) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 140754065293392) (lf 8389566565) (lf 8389566565)) (node (lf 3539315) (lf 990888681219326000) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 891809488611885104) (lf 286725)) (node (lf 59926403915789) (lf 16107765955) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531287651155091524) (lf 7822194198753371848744) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 7852433461) (lf 1153057309057876060) (lf 7852433461) (lf 7852433461))) (node (node (lf 7379454313395251101828) (lf 109964250251288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363716797751741530148) (lf 136355549110392) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810525) (lf 1135039059975962682) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 1062924286098538504) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416393353) (lf 878296496611885096) (lf 12416393353) (lf 12416393353)) (node (lf 16980123829) (lf 837765197866680366) (lf 16980123829) (lf 16980123829)) (node (lf 8634112179769926238370) (lf 1153019920025387016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 129749620490252) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130211) (lf 864790093830291508) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 1144052853481914492) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 98417297195044) (lf 139104127590605) (lf 139104127590605)) (node (lf 3547567) (lf 8117306067439661121562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3309953) (lf 8781713125362212110384) (lf 1597575)) (node (lf 104465417232550) (lf 1117009265149542484) (lf 104465417232550) (lf 104465417232550)) (node (lf 14967038151) (lf 1080989266169593896) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 1152996279987568648) (lf 2040055) (lf 2040055))) (node (node (lf 11812348040) (lf 1144021517937393688) (lf 11812348040) (lf 11812348040)) (node (lf 1564851) (lf 1035911486843437080) (lf 1564851) (lf 1564851)) (node (lf 9298154428528259072156) (lf 131956697792612) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140203773386943) (lf 5368823820) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6241361947) (lf 1008913530189774888) (lf 6241361947) (lf 6241361947)) (node (lf 4362592303) (lf 1116991673299042356) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 135802974158860) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 1062934181702746126) (lf 3244303) (lf 3244303))) (node (node (lf 6912598055) (lf 1135006071473012788) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 8412471988117571960860) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 1112519961656279088) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178833) (lf 1153006175592677402) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 107214464483380) (lf 1153042459476590660) (lf 11074084997)) (node (lf 106114751783081) (lf 1144031962425442390) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239497) (lf 1135017068803883052) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 8191047997842755108872) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147957893) (lf 1134992877333479452) (lf 12147957893) (lf 12147957893)) (node (lf 4362543129) (lf 774706006990356510) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862863) (lf 9150621006130030886998) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926620958785) (lf 792723697592205324) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122056462254230) (lf 878304193461829676) (lf 122056462254230) (lf 122056462254230)) (node (lf 12819226783) (lf 123158725263456) (lf 12819226783) (lf 12819226783)) (node (lf 8120999977) (lf 135805658841100) (lf 8120999977) (lf 8120999977)) (node (lf 3178789) (lf 1062946276330831886) (lf 3178789) (lf 3178789))) (node (node (lf 3825606697) (lf 1135009370007896122) (lf 3825606697) (lf 3825606697)) (node (lf 7449747535) (lf 131954818383900) (lf 7449747535) (lf 7449747535)) (node (lf 140753663541484) (lf 129754385449028) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178845) (lf 8707655926492527198244) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740061028098481635332) (lf 16107307147) (lf 9445804931310846591046) (lf 9740061028098481635332)) (node (lf 8855301943827497320616) (lf 1035953271707844708) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255152219) (lf 1135039059036438572) (lf 8255152219) (lf 8255152219)) (node (lf 14020102025499227619420) (lf 8781442887394336833544) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429659287) (lf 963857191004717086) (lf 14429659287) (lf 14429659287)) (node (lf 4228341787) (lf 109962438246440) (lf 4228341787) (lf 4228341787)) (node (lf 70925010313297) (lf 98415417606152) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 1153018270220419084) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1297089473536049180) (lf 1144021519279570988) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231119024) (lf 1035951069262037088) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68726792478765) (lf 129754385448974) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506485) (lf 120952453726222) (lf 3506485) (lf 3506485))) (node (node (lf 7181131821) (lf 1116999922857476160) (lf 7181131821) (lf 7181131821)) (node (lf 22549364817) (lf 1080956280149180446) (lf 22549364817) (lf 22549364817)) (node (lf 2056403) (lf 120958292295760) (lf 2056403) (lf 2056403)) (node (lf 3260781) (lf 1071946878650286116) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 9445624775231123537968) (lf 548871)) (node (lf 15906218149) (lf 138551888470140) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 8264925063722461151272) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 1153052355081388083) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269899) (lf 1008889888743620632) (lf 1269899) (lf 1269899)) (node (lf 1482917) (lf 139654083993726) (lf 1482917) (lf 1482917)) (node (lf 68725987057749) (lf 9298167925027583557696) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023726687) (lf 8781641045777941495816) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10404224882845128286226) (lf 878300894658461736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148121757) (lf 1026916382216585262) (lf 12148121757) (lf 12148121757)) (node (lf 7315693605) (lf 7986069516) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1062970465587003404) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130181) (lf 954862086377865268) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 8265006119719660945432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855504637150434525356) (lf 1112511164757819428) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260741) (lf 792718202181648410) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 107212853870620) (lf 999907975236206660) (lf 1335443)) (node (lf 1071961176731410598) (lf 1008923973604081750) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211661586583) (lf 1144046258022760488) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 74771354206216) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 864776899690758172) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 774704907478728732) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 1117019164847833190) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 130849265795084) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14832345243) (lf 1035935127954047016) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 131953878761530) (lf 4228341791) (lf 4228341791)) (node (lf 7449927719) (lf 16576544780) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 891802890870751246) (lf 3375385) (lf 3375385))) (node (node (lf 15503532199) (lf 864793392365174842) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 9297915703657241051164) (lf 1925327) (lf 1925327)) (node (lf 140203773452463) (lf 1153057306105086000) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342673) (lf 999883785980477466) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 107215269789760) (lf 1071986461069115460) (lf 4764803079)) (node (lf 132504104607919) (lf 1035951068926492768) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295834777) (lf 8412670155297269645356) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 738665110243147784) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848893111255172) (lf 878294296917508126) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526453) (lf 109961767157790) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 1135039062526099552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002361) (lf 990882084149297164) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999903581552459926) (lf 1008900883859898412) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575999) (lf 136352864796792) (lf 8657575999) (lf 8657575999)) (node (lf 1925227) (lf 98417296834574) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 5369266190) (lf 3162411) (lf 3162411))) (node (node (lf 92919941079177) (lf 954870336271843392) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 9371909845535072895004) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 135805658841156) (lf 1007733) (lf 1007733)) (node (lf 3342685) (lf 999889283538518052) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1188972293469052932) (lf 136352529252472) (lf 1153042459476590672) (lf 1188972293469052932)) (node (lf 1466419) (lf 1117018065000661092) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 9372080991117006307372) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768237) (lf 990866690986770440) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14429708439) (lf 1026907585788018718) (lf 14429708439) (lf 14429708439)) (node (lf 16845889723) (lf 837764098355052588) (lf 16845889723) (lf 16845889723)) (node (lf 15101321437) (lf 1112485874110955528) (lf 15101321437) (lf 15101321437)) (node (lf 141303956250849) (lf 122052099473420) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11208532131) (lf 1008901983371526190) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 1144037460319125600) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517228) (lf 140754065293326) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3424567) (lf 140746078945294) (lf 3424567) (lf 3424567))) (node (node (lf 1342130966965354530) (lf 1144021520621748288) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150867) (lf 1080958479172468766) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 129754385449040) (lf 1728691) (lf 1728691)) (node (lf 3285391) (lf 8781641061171104284708) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1071953475720052784) (lf 1106053)) (node (lf 7449485359) (lf 963886881576763476) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 1035937876733116456) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 792708304429219848) (lf 16443547861) (lf 16443547861))) (node (node (lf 1206988891270258692) (lf 1035911486507892760) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 466967) (lf 1135043458626453624) (lf 466967) (lf 466967)) (node (lf 12839366271999406669852) (lf 1144046259633373248) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711701987074490430) (lf 8781713103371979554824) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404369013426501148690) (lf 878307491728326696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 864793395117523100) (lf 1135002773273673774) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 130307497681061) (lf 90163376324620) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178765) (lf 1071978764487606284) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490503816) (lf 6346391615862070296604) (lf 13490503816) (lf 13490503816)) (node (lf 1957999) (lf 1153057305299779620) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 8781442897289941483546) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 92368641548328) (lf 120952453726276) (lf 1089541)) (node (lf 35737416622125) (lf 1035945571368353878) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 1080966176693501996) (lf 16711868629) (lf 16711868629)) (node (lf 17249018101) (lf 1062924286097997832) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 14161207443) (lf 14161207443)) (node (lf 2023575) (lf 109961632940060) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 139654084493438) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 84666958954508) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2080595983) (lf 1116999921246863400) (lf 2080595983) (lf 2080595983)) (node (lf 8523341855) (lf 1008911879311720512) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 135804450734092) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162395) (lf 1062939679260966926) (lf 3162395) (lf 3162395))) (node (node (lf 15503581351) (lf 1008908580441292858) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 8264916049926136627228) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 12013142084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490133) (lf 8191345245313766752282) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4765048839) (lf 116561319952468) (lf 1062958370958999622) (lf 4765048839)) (node (lf 106114751766673) (lf 131956429316192) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950489) (lf 8412679162496524402732) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 8707601867903835865096) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087519273092) (lf 878297595452440606) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953526441) (lf 1026907586123563038) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 9372081019704308629600) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969585) (lf 1153011673150554124) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 4362330137) (lf 1035935128222482476) (lf 4362330137) (lf 4362330137)) (node (lf 11806492703664705568816) (lf 1026937272937513044) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876643) (lf 16576446478) (lf 876643) (lf 876643)) (node (lf 3440943) (lf 130849266237454) (lf 3440943) (lf 3440943))) (node (node (lf 6789194545579406164104) (lf 1008913531800387648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966972615) (lf 8486529180390187106332) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 135802974240838) (lf 2056437) (lf 2056437)) (node (lf 3277151) (lf 891802891542118436) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110510650499205) (lf 139651064135806) (lf 1071986461069115472) (lf 110510650499205)) (node (lf 417811) (lf 1144039662764933220) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 1080989266572247086) (lf 16846135515) (lf 16846135515)) (node (lf 16980599005) (lf 1152996279988027400) (lf 16980599005) (lf 16980599005))) (node (node (lf 3825410057) (lf 131954482855966) (lf 3825410057) (lf 3825410057)) (node (lf 12953542829) (lf 963864887921655852) (lf 12953542829) (lf 12953542829)) (node (lf 140752589668572) (lf 74772159815688) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482770506747171700928) (lf 108857020432396) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 29140078370853) (lf 1035923581135798318) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 1144039659342381156) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507057873069) (lf 1112497969947000858) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391803) (lf 1062971565098647566) (lf 3391803) (lf 3391803))) (node (node (lf 3288702989) (lf 117661167542358) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1026930676807270430) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 130849870561360) (lf 8121131109) (lf 8121131109)) (node (lf 3391859) (lf 9445795905419894161444) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 9445723854422925869104) (lf 1597573)) (node (lf 7449468943) (lf 1026937276360065108) (lf 7449468943) (lf 7449468943)) (node (lf 12618104419007622332438) (lf 8265096200508301541416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 990866690986311688) (lf 991351) (lf 991351))) (node (node (lf 1216014783430770703) (lf 1116976279800709144) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564857) (lf 1144052856904466556) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 1144031966519083094) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358887647) (lf 90162369511436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8043618171440365453450) (lf 954870334661230632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135009372759752860) (lf 109963243552820) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 129757741858980) (lf 98418102239244) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293453) (lf 738675003700232206) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855876) (lf 131953476067380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1486246157188972610) (lf 9371657643955939688476) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503516619794991923246) (lf 990890336124108848) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195211) (lf 990876586591420442) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 95667176431662) (lf 140746078945348) (lf 2483134469)) (node (lf 1369121227842879528) (lf 1117010364661170262) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255833) (lf 9298023798844391161900) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 693629113969360904) (lf 2056315) (lf 2056315))) (node (node (lf 12147990675) (lf 1026927927893983260) (lf 12147990675) (lf 12147990675)) (node (lf 3825639465) (lf 131951865495580) (lf 3825639465) (lf 3825639465)) (node (lf 105785658223678075989245982) (lf 9298185950421209350228) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023611969) (lf 999883785980035084) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6375596047) (lf 1144021519011135528) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 1116998270368809024) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 129754385448972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 891809487940616206) (lf 3178785) (lf 3178785))) (node (node (lf 2751782921) (lf 131953878720570) (lf 2751782921) (lf 2751782921)) (node (lf 15906611405) (lf 9371720694350722990108) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363565) (lf 135804450734148) (lf 141303419363565) (lf 141303419363565)) (node (lf 3490135) (lf 7305703376888051138596) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 123158389719136) (lf 8781641079862801956934) (lf 13355901063)) (node (lf 132504104607913) (lf 1135030264486920288) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867253227672) (lf 9298167914032467279916) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607261) (lf 792708306576998408) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 5838725143) (lf 864777999202385950) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 1144001176435408926) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 1135043461646352504) (lf 6510338141) (lf 6510338141)) (node (lf 141304358904001) (lf 990888681219162124) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6509797401) (lf 1116999921515298860) (lf 6509797401) (lf 6509797401)) (node (lf 12953526449) (lf 131955757809750) (lf 12953526449) (lf 12953526449)) (node (lf 16846266603) (lf 16576544782) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 999907975236206606) (lf 3309873) (lf 3309873))) (node (node (lf 828759099802173576) (lf 1035935129564659776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580942) (lf 9150620974244193681436) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 1062958375723958342) (lf 2056439) (lf 2056439)) (node (lf 3309929) (lf 9445624768634053771300) (lf 3309929) (lf 3309929)))) (node (node (node (lf 110512261177481) (lf 878294296514854936) (lf 8781650099156684619868) (lf 110512261177481)) (node (lf 1466515) (lf 1135033559263707238) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 1080980471284400186) (lf 14967070875) (lf 14967070875)) (node (lf 17249050861) (lf 8781541966586139164680) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 16980074677) (lf 1116987275252531244) (lf 16980074677) (lf 16980074677)) (node (lf 15772459235) (lf 990890333439754248) (lf 15772459235) (lf 15772459235)) (node (lf 9482761497348356702400) (lf 1071965570347876364) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88255274378863047984037892) (lf 1116999921649516590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883271) (lf 138554572406908) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057823917) (lf 1062947928685772826) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375425) (lf 1153052355081388046) (lf 3375425) (lf 3375425))) (node (node (lf 7315234829) (lf 125357748936804) (lf 7315234829) (lf 7315234829)) (node (lf 64327672045637) (lf 1117024659587399710) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 999920075568562268) (lf 8389566549) (lf 8389566549)) (node (lf 3252619) (lf 999895880608284720) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 8117459201921619902512) (lf 548869)) (node (lf 11879686309) (lf 136352864755832) (lf 11879686309) (lf 11879686309)) (node (lf 14832804051) (lf 7895981175048344272936) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 1112519964743286878) (lf 16980582645) (lf 16980582645))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1387172460461703204) (lf 136355549569144) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 68725718605909) (lf 1144024269400817728) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980484317) (lf 1071931485487497224) (lf 16980484317) (lf 16980484317))) (node (node (lf 1269787) (lf 783718703467708456) (lf 1269787) (lf 1269787)) (node (lf 12953428125) (lf 864786795630952494) (lf 12953428125) (lf 12953428125)) (node (lf 1876069) (lf 1153057303420731400) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 130849266335756) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 878307492533633076) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044231) (lf 7084252369413516525592) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 135800692539428) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178821) (lf 8707601877799440515098) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 83572548526104) (lf 9445795912016963928112) (lf 1204363)) (node (lf 1071961176731410598) (lf 1117009268907638868) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038103) (lf 1080990365681238056) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 693629111150690312) (lf 2089207) (lf 2089207))) (node (node (lf 1441937) (lf 878288799225069596) (lf 1441937) (lf 1441937)) (node (lf 1466535) (lf 1116976280136253464) (lf 1466535) (lf 1466535)) (node (lf 9298167940976408625308) (lf 1117018065336205412) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106334) (lf 120952453185548) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069837) (lf 1026913083346157608) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 1144013271063314484) (lf 4362592287) (lf 4362592287)) (node (lf 7449927779) (lf 5369126924) (lf 7449927779) (lf 7449927779)) (node (lf 3260687) (lf 1071941381091704846) (lf 3260687) (lf 3260687))) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 11342766243) (lf 11342766243)) (node (lf 1679499) (lf 8486258964412544385052) (lf 1679499) (lf 1679499)) (node (lf 140203907735759) (lf 1153018270220443696) (lf 140203907735759) (lf 140203907735759)) (node (lf 3211601) (lf 891797393983979546) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1351813) (lf 102264246198330) (lf 1062971565098647620) (lf 1351813)) (node (lf 97318524493969) (lf 1144031966183538774) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950549) (lf 1144024268058640428) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 8707556831907562078216) (lf 8523833435) (lf 8523833435))) (node (node (lf 14295670937) (lf 1135014318951071772) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 783713206245113886) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 9298185957018279116896) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680482238421467232) (lf 90164517175308) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 999903581552459926) (lf 864785695783780396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 125357748519012) (lf 17114325167) (lf 17114325167)) (node (lf 197918938923048) (lf 140749501890572) (lf 197918938923048) (lf 197918938923048)) (node (lf 3227941) (lf 1071953475719790606) (lf 3227941) (lf 3227941))) (node (node (lf 3288670217) (lf 1144021520219095098) (lf 3288670217) (lf 3288670217)) (node (lf 5436465167) (lf 1144024266984898588) (lf 5436465167) (lf 5436465167)) (node (lf 132507124990128) (lf 129750358917188) (lf 132507124990128) (lf 132507124990128)) (node (lf 3195229) (lf 891802890871013412) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1188963496369373188) (lf 16107307075) (lf 999920069864292432) (lf 1188963496369373188)) (node (lf 8855234388183685070992) (lf 131956697292900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869851) (lf 1144046258291195948) (lf 6241869851) (lf 6241869851)) (node (lf 14020102025499227553884) (lf 9445525674049088651272) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10671546515) (lf 963877533244899358) (lf 10671546515) (lf 10671546515)) (node (lf 8254873627) (lf 1008898685172187176) (lf 8254873627) (lf 8254873627)) (node (lf 6510321745) (lf 806229004821676040) (lf 6510321745) (lf 6510321745)) (node (lf 141304224686305) (lf 108856349327372) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1297089473536032792) (lf 878307492130979886) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1597507) (lf 131956428898400) (lf 1597507) (lf 1597507)) (node (lf 68726792429613) (lf 130853897093134) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 122052099571726) (lf 3522869) (lf 3522869))) (node (node (lf 7181131823) (lf 1135012668542779456) (lf 7181131823) (lf 7181131823)) (node (lf 5839167571) (lf 900814494077648926) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 135804450734160) (lf 2056371) (lf 2056371)) (node (lf 3309933) (lf 1153011673150914596) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 990888681219424304) (lf 286739)) (node (lf 129754184655012) (lf 139651399639166) (lf 129754184655012) (lf 129754184655012)) (node (lf 1810645) (lf 7084360464600666636328) (lf 1810645) (lf 1810645)) (node (lf 16980549861) (lf 74767730311176) (lf 16980549861) (lf 16980549861))) (node (node (lf 147336437276676) (lf 1008913529116033048) (lf 147336437276676) (lf 147336437276676)) (node (lf 16443154597) (lf 139654083887171) (lf 16443154597) (lf 16443154597)) (node (lf 53332555767837) (lf 9371954901322555981888) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634747998) (lf 9445723832432693313544) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10404368998033204142098) (lf 837761898996252712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16980025517) (lf 1035923581471342638) (lf 16980025517) (lf 16980025517)) (node (lf 7852564549) (lf 16576004108) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1071977664975962124) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 131954818351128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368015970476) (lf 1062947929356861476) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293509) (lf 8117360110635189665818) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 86871083409438) (lf 1062958370958917700) (lf 1597587)) (node (lf 130854635823270) (lf 1008923977362178134) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 1080962878158569516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034805) (lf 891787497707782152) (lf 8658034805) (lf 8658034805))) (node (node (lf 1237139) (lf 878307490923020316) (lf 1237139) (lf 1237139)) (node (lf 2023615) (lf 783712106733486108) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 1144040762612105318) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 140746078404620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832345243) (lf 131952670761000) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 1116994971833925690) (lf 8523341883) (lf 8523341883)) (node (lf 6912794663) (lf 120952453488652) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 90165322481678) (lf 3408153) (lf 3408153))) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 1695883) (lf 6420241642551826022428) (lf 1695883) (lf 1695883)) (node (lf 140203773255855) (lf 108856349327411) (lf 140203773255855) (lf 140203773255855)) (node (lf 3375445) (lf 1062934181703188506) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1543626759) (lf 13422952587) (lf 1153051255569743940) (lf 1543626759)) (node (lf 132503030849681) (lf 1035951072684589152) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852185) (lf 9150539918246993887276) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 7305649318299359805448) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087519273106) (lf 774706006654812190) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622761) (lf 954849992085504030) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 1144046261780856928) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002353) (lf 999889283538255884) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2080612377) (lf 1026915282369413164) (lf 2080612377) (lf 2080612377)) (node (lf 4362543153) (lf 138551888052348) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 98418102239246) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 120952453627918) (lf 3195179) (lf 3195179))) (node (node (lf 101716705222821) (lf 963875882702389312) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 8412724189696705167388) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 140749501890628) (lf 1007699) (lf 1007699)) (node (lf 3162463) (lf 1062939679261229092) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110510650499207) (lf 138548129915004) (lf 1062971565098647632) (lf 110510650499207)) (node (lf 434227) (lf 1135032459752079460) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 9150422825756193669166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050875) (lf 999873890375729160) (lf 17249050875) (lf 17249050875))) (node (node (lf 14429642887) (lf 1026927928028200990) (lf 14429642887) (lf 14429642887)) (node (lf 16845856923) (lf 864785696119324716) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 98415418048520) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 129749620391948) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15235063971) (lf 1008913530592428078) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 131956697333860) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 806234503587856410) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 999920069864292366) (lf 3506487) (lf 3506487))) (node (node (lf 1342130966965370914) (lf 116561655455828) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698586323) (lf 9150359766565317345310) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 135805524607056) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3309935) (lf 9445723847825856102436) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1153018270220681264) (lf 1138821)) (node (lf 61026184060943) (lf 1008922874092453972) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641470535) (lf 131954818482216) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 74771354189832) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215997190170861574) (lf 1035935126880305176) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516119) (lf 1144050654123114616) (lf 516119) (lf 516119)) (node (lf 12839492374438441861148) (lf 131955624050772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457101795695841518534718) (lf 9445795890026731372552) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102815008792731) (lf 109962438205480) (lf 102815008792731) (lf 102815008792731)) (node (lf 1135012671697354924) (lf 1144009972528431150) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134706081079461) (lf 98417296834572) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195149) (lf 1153043558988234764) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 1026919680415924276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 7895918118056491204636) (lf 745551) (lf 745551)) (node (lf 69826438324271) (lf 98418102403120) (lf 69826438324271) (lf 69826438324271)) (node (lf 3227975) (lf 9445525683944693301274) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 107213659177000) (lf 122052099571780) (lf 872488965)) (node (lf 35737416622121) (lf 1035945575126450262) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 9150422824656682041388) (lf 14430150809) (lf 14430150809)) (node (lf 16712114361) (lf 1071931485486956552) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 954848892573876252) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 1144052857240010876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841345) (lf 891797393312530444) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6375596059) (lf 1134999474403246120) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 1026926277821235264) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 122052099334156) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195163) (lf 1071946878649925646) (lf 3195163) (lf 3195163))) (node (node (lf 15503515783) (lf 1008913531397734458) (lf 15503515783) (lf 15503515783)) (node (lf 1794187) (lf 1080958479038251036) (lf 1794187) (lf 1794187)) (node (lf 9372026984762365821102) (lf 16576544836) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3359063) (lf 9445723842328297963546) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 117657408987222) (lf 1071965570347958342) (lf 10134560903)) (node (lf 132504104607917) (lf 1117015862219309152) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711753881) (lf 9150548925446248644652) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 9445471630853560107016) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 837756401438113822) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 131951999713310) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1080990369707769956) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 96761587040268) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6509813785) (lf 131952939196460) (lf 6509813785) (lf 6509813785)) (node (lf 12953575601) (lf 1035944472192270420) (lf 12953575601) (lf 12953575601)) (node (lf 1007723) (lf 108863664209934) (lf 1007723) (lf 1007723)) (node (lf 3178801) (lf 140746078846990) (lf 3178801) (lf 3178801))) (node (node (lf 828759099802173604) (lf 1026926277485690944) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714439) (lf 9150611967044938924060) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 990900781685899334) (lf 2007267) (lf 2007267)) (node (lf 3318163) (lf 8117459195324550135844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325701) (lf 878287699444989976) (lf 1153051255569743952) (lf 92919001325701)) (node (lf 1482931) (lf 131956831969382) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 1135039059170656302) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 891787498379329544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261038683667218440) (lf 1116979578335592478) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953542813) (lf 1008900884195442732) (lf 12953542813) (lf 12953542813)) (node (lf 6913040483) (lf 98415418146824) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171569856) (lf 990900775847247884) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 55528357437477) (lf 131953073414190) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 1117019161089736806) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639781) (lf 98416626106394) (lf 139104127639781) (lf 139104127639781)) (node (lf 3440955) (lf 1071978764487606286) (lf 3440955) (lf 3440955))) (node (node (lf 7315267629) (lf 123158725222496) (lf 7315267629) (lf 7315267629)) (node (lf 8043744303020015894674) (lf 1144024267119116318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 135805658841168) (lf 8121131093) (lf 8121131093)) (node (lf 3424627) (lf 891809487940780080) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 8707863098672456384560) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 1035944471856726100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967038163) (lf 1080980470076440616) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 999873890375270408) (lf 1040503) (lf 1040503))) (node (node (lf 9961593105864873598982) (lf 1116999920173121560) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515687) (lf 774702708455473176) (lf 1515687) (lf 1515687)) (node (lf 8265136760400524181660) (lf 131956429357152) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358887615) (lf 96760244584460) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8043618172539877081226) (lf 963862688562855976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671294636188) (lf 954862086713409588) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134155788370084) (lf 12013043724) (lf 134155788370084) (lf 134155788370084)) (node (lf 3326221) (lf 792718200033984526) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 131954483036212) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 6346436651858344083484) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 999897535378866224) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260747) (lf 999883785980379162) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 95667175841838) (lf 999920069864292420) (lf 4630618117)) (node (lf 1369129474381430828) (lf 1117010368419266646) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868617) (lf 9371810775139363586092) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 7305604282303086018568) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295474323) (lf 131954482839580) (lf 14295474323) (lf 14295474323)) (node (lf 3825639449) (lf 1116978479159509020) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 1117024663211278420) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889590881) (lf 1062934181702746124) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 52228882915343) (lf 783720902490964012) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 1135012668878323776) (lf 12819325103) (lf 12819325103)) (node (lf 8121016421) (lf 135805524606988) (lf 8121016421) (lf 8121016421)) (node (lf 3211553) (lf 96762392346638) (lf 3211553) (lf 3211553))) (node (node (lf 26940786647049) (lf 131954483085370) (lf 26940786647049) (lf 26940786647049)) (node (lf 15839494349) (lf 1080959578549895196) (lf 15839494349) (lf 15839494349)) (node (lf 132507192107185) (lf 122057803939908) (lf 132507192107185) (lf 132507192107185)) (node (lf 3539287) (lf 792723699739787300) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 125353990381668) (lf 9445723866517553774662) (lf 13356032135)) (node (lf 132503030800529) (lf 1144037459983581280) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867118911640) (lf 9150611975841031946284) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889492573) (lf 8117360100739585015816) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 774711504548495400) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 1144050660901109880) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358772929) (lf 999895880608120844) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092317) (lf 1135001673426501676) (lf 6510092317) (lf 6510092317)) (node (lf 17248559289) (lf 1117010364996714582) (lf 17248559289) (lf 17248559289)) (node (lf 16040943843) (lf 120958292295694) (lf 16040943843) (lf 16040943843)) (node (lf 3375413) (lf 1062958370958917646) (lf 3375413) (lf 3375413))) (node (node (lf 828759099802157192) (lf 131954281373760) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 184724396580942) (lf 9371981903129110954012) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023651) (lf 1071965570347876403) (lf 2023651) (lf 2023651)) (node (lf 3178861) (lf 990882084149657636) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110512261243017) (lf 864774700667502616) (lf 9445732885811436437596) (lf 110512261243017)) (node (lf 1482805) (lf 1135033563021803622) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 1080987068354265146) (lf 14698569883) (lf 14698569883)) (node (lf 17249050845) (lf 9445624753240890982408) (lf 17249050845) (lf 17249050845))) (node (node (lf 12416393353) (lf 1144001176099864606) (lf 12416393353) (lf 12416393353)) (node (lf 16980074653) (lf 1135001673762045996) (lf 16980074653) (lf 16980074653)) (node (lf 15369789603) (lf 999897532694511624) (lf 15369789603) (lf 15369789603)) (node (lf 3162371) (lf 1153030364848504844) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1135002772938129454) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 139654084034686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091597) (lf 1071941381091909658) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408193) (lf 6493992588950267789338) (lf 3408193) (lf 3408193))) (node (node (lf 26941055082509) (lf 126457260105830) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879364) (lf 1135039058096914462) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566517) (lf 1112511168515915868) (lf 8389566517) (lf 8389566517)) (node (lf 3375481) (lf 1062946276330995760) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p33784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa044448a97150a268415e8027002e034c5128a9306160c4c4ad82ff13820344220845321fa437c2d490f783c225ea512c9a1144a18141378027002e034422984410506295c51e8765091a0f9c38387b508012a5e1408a06923700a400b891a94f31c5c406873e939f183c2bc8519123f178c34448f794ae278c86f90fd0d862a142d18a9314f2192c30886890af2150453548c18692247a444c28111122304098828111122304060889d06220c0c54989e30d6e1b0c54b8a5709ea131c0aa88f693531c243c148898502281c4448a2501ae0edc1d3808d004e005c09080cd0202114c2208a57093e123c4d48e4309c6057c0e38fb513c63e3c1ab91109353048c70e81c3051a3b324cec261014d22261408889088a281a48fc08d01da43fa444c281150a295c4448627152e267486f48898502295c444891f152e267635a83051525247e19e899d0d5219544e0891f12f60934114499d8b5225ec18082f312b607844e0498584c202041ca491f860207844ad488993c6222444e844d140d22260b08a5685030a04169888908962622444c2d30502222420a862501ae0edc1d7808d123e264c4ce86090c760a7415082d9130a273c35e9107135126761698993082a00ac01383b707ee18941dc8029132e43dc31d829b053a0b644c289cf0d7a26744d4864b0bde1aa42d18504a1ef18942ea8607139e269435a899d13520cf435485a30a82266a48fc2d308a22622441c6250c1244a414f863a85a7189430682d30c750a063128027002e09fc441863b0c16247c06b88890c4a220c31d85f10c12181c30590f70502175420a862521f2115c50586b5141e0cf488b50f984fe28e287bc01704fe009c89389f685030af41378623225644bc524817905021d84382872f13ee115c87b80db01ee0d3487c512fa2561b0c0b090f708ae282a896c8130e5d44ae00b827f004e2724893c45701a1220e13f8027002e0b7c441912588960342172c2e521f11fce38587f30ba1441e32591070d55220e16f82d9224a111c8938882a25313ec29c453b8b4614ea893c9c902c227da892c01705be09fc01380d0a2471dfc890c8130ec14476150829d011a050a881c6550d5543e615e826f038606f48538284a1571c2c3b482989257111c06848898c4a24ac444863a9473009c00b80d0939f269436189849257183400b860b004e24ac22180d0926700a400f86a90d5616a42d18427220524ae30486070baa189406b8a31148224ac51686c30d6a273c51c8a45067a150435485a3146924ae305860d002e009c48fc45501a1222616c82df123e10d422389cf11120584516491f804e005c16982df01a1246e28f85190afa064a06bc9330c4a447449180d7122643e4303863b05be058443d40d7a23a248c4978625011a00a400f82d90c7617542ed85f10c12181c305860d124e24dc48d890b0d6a09bc49d833d0d561aa417884a90b52168c487892b0372191431084f7056e035c213891f07ce42ac848511d803e005c88e511f836a169429d511d88aa114441a80870145446e303863aa2330cf43259117a2221aaa88ac5e7056d444e32585eea2230edc1d7808d005600a400f8017099a43740a1510f814621aa886c027002e442e18180d0a2131154435510782861332882c0f1056d440e0dc82b6a203009c00b80d1019a0c3418182648e631c1c39850ff8992053287eca57076e0ebc4f190df0d86189c87e508b84f2422a87eca930c961a9c3548349099943ee13c86270caa17ba87cc93712261b0c49150f7911a2284361887ea1eb3ffc32f8ffaa1e7040404350f183f207ec77050ef95262a5c35b89e2a117195484550ed9f8a07f476250eb8d862a4a874c81d0f6d439e32586a8845707f472a422984520aac11550e588ee046a607c2c70582303a291c6290362140429b451d8a3a175c29150e3853a0aac0ed4c919922337435b8cdea1c3185428c47e38dbe0cf4355436385b607721adc36306b60ada3eec4250715151e3c785470e071c0c3ee478b8fc61d563fe878a843f087c14c8755100a1db21c6c36d0719437e54b8a570d7a278a0efc1ad0a7507660ec829f03bd437607080df099a0edc01950db836a13ec29b49ff922e150c4ff495392a6150c48150d9807a07fc86bc09121ab08f4869c717101a1d62868c4c3028d433e405874ca19b0da4285803b06ed1c0604887190e021e2c1bb50cb8a1615aa864c71b218f1fb43e550c586d2144c1bb50c386d2144c0208376a18306c40d785b4a17f00e40e180688ea31c0c3a8417f80820da41bb817f217b1e3c3a4c7d70e9142ee23c85ee8e9f20343a750b9842e026a84cd0990e9d42de23e83ba8e8f00f43a38090a16b013403450b38aa608540f550b180820704288817ca15f0b5c1b250ad883642ae2e887b90feb204c3fa479390161e4a854c5510ad5429e14c875f103a1da2852c1d10109428e3a6880b0e294286028809a8da30d2432586d0a13f0e640f5509d8e2a426e40587208e6b202c39a5099901a1c8a84bc7e70fae1c723a3c17d0e321ff43a350958a1a15aa849c48d0bfa1992848c3e708351b4631384c70da21aaa847c3d90b71423631481ad056d422e1a182f0a11306140c6803299b706d429e4c2999b615046145087835a14da662c6210c463312637c323064a31ba842c2bb06a92e2e15d82c51715) (ReplayFast.packedGroup 6 0xcf413182d7222e2684046830301f6050c140870b8c4e0edc1d785d50bb61aac49984cc84db098c06b870b04d91d861a1895e8e1702343db8145087a114c22480c10e1617dc2fc898c8e171c2c48b428384de1d84141470b920e26241d7801f00560e2c30e826f05061d7c38587690a8a280c4ff89f311c227ec314912901ba447c0cf8299066225a23dbc43d08a6112406080fb13de17dc478875f0e161edc44a89f28ecf09bc3df82830e131c243b3490785920b0448548f1922e262416488ad84de0a0a44ac4a90c3a023484880dd11c2131c0a18a0f067622b2136c26308a622c4131826d020223c444a49038c4e192c35348f18146232e0a8884a912b098c06b845302022254051882f098e283c456c6bb13912256046814511c109b61368027002e098c224887b860a034a136c0d704c6114c1368a0b0d822722136c0d704c60404229826d141e1acc544886f0edf0984050472d9002126e40987b084db098c0818453067a0d944c9884e84c7035c131826d0e5a009c00b876f15361b044f5887b09361f8a398c73101ed21ee0138017093603423b7c0d704da1cb401380170d761acc4f3887b0ede034243dc027002e1dbc3f1c30301991dbe2228a0a84db441c13647078c5244a224dc445141d09b6131872d01ae0cac222826d0d76283a195c027002e033418880d084db11144e442638e5a035c31389370c96098c13684ed093625b43f188f3065622b40a7887e8a770c14065426d81ae1cb449b826304da131c29d8263003e005c4ef833d10ca27dc05380a3010e1114880453b91e60cae0aa889884db192c31386ab06860d1c497826d0c1e1a242c389bd140e25da136c54514cd098e136896d0c96189c13184ed09361a9c2d1832b112a23c40aa814f1159098e136896d04c60cae383887a84c70cac29d826d04c514ee35284f484c70d1c15586270a8615142e485c50b0215e413189fb14c6028c1c9853a865709b44b6864b0c4e257c35486ab0b4616a425484c1147a0b2c4a38707065609c44d6815511ad1c1e4898155119509b64b6864b0cb60cf4549895f04da240c483890e84db189c3f184c115260cf44af84a90d52168c51e894705960cac136826f12c60b344cd432b8c3a150c4ba89bb146a068419582990ede1c1c3de9091143e11144ff493792a624da51ec87b112b150c44a48f18a8623c2512c3e70801281e0f08956926f035c49b8a890d82277a49bc72d126e281c45089e702aa25b447d4a0781ae1b044898627221e150c2a285e31392276c4eb85a321b6172429a82630726028a49bc0d7126e25fe43786c1109524de06b82590b9617242be85a312fe24dc2a18a7c92ff1b0451e891292a7254c4bf8957133a20e24bfc33d12fe281c432833d12fe281c549883c940f27dc4ce897693ef092c4e2c365134b0a7c112497f8e5a25fc10889a5088a029c1309100934b007c00b80870142264e1308a0292ff0cf44af81e1108d25b604684c70289258e3138027003e1aa435589332232131c882495f811a09e432a82f092a7009c00b894d86020c1c065494781b60364472472d81ae27dc3968923111a253416489472262254c44e9117152625b40d08a5b0be6227430e830105ea264c4da826f0656429c1414953804e005c50389a50195251e8978a5f06122a5a396c9f701ae1afc35c894712061cb4895830912c5240e49b830912051cb64a380d70d7e27dc30e82c912a6257c88b88a104ae2a4c4bf81a1144a290487e80f70e5a1c2c3b4829906560bd44e250fd84de0c044c94a4180c602944374a2581b6036452088c111f5254e4a389f712a60c244ab4953928e0cf4313864b0d5227dc06b85a30612254a4a3c0d70d8a27dc44e8947062628924fbc0d713ee2a5c87e913593d61b1452f50fd81ae27dc44e90fd226a248c5288545139e292289bc78110072014401513581ae227432586c513be44ce489910f8c4e150c2a289db13ae43e62d184fb0a6e0aac35449f781ae441c89789f70d7e43e488b912f152625fc88788c505ee07844e249f781ae441c8979117134218b4899854513ee292422e8615050144ce89790f985e60b3487c49f78c4e150c2a289f7149a29242d184fb070a14d2898c0db01b228b446088e8a25f44ac52f86b314b544ae35f86b9153543e688b90f90d7e271454981e112fd2a4e1268a92a1f30cf487c51198052007c2d185a9037143e687c8364a22f294435f8a88a21f048487f510786160c1487fc017004e032a4cdc543133543f61db83a7081e04c424f50f984c2216a4d2c30b06262692403c15711b91cc63988806952f1ae435d89d2952716a4114490783c2241a51ec54513ad28e62be8198944b21fc0ae88ac940f0c1418789a5928e1b144a649a192461afc49b499393261afc4d2489d913a296c36089d2913b1afc36289e69113253435f895e8503150c2a282810d7e2924528889d14990a065448a6f113a29f206bc88901ae0a042078a3885030a04080910e923703841a4814282930cec0a14145828a0ab40a448f784b2172a44ec4fb1235035e14080d7140d0b96313911881af289406b82811112268415e826f011a00a40138017088a11342198a57113a032c51e862301b623dc185830705ee2a4c4ad8193138217fc0ba82830ec21c1439780f709d20b947c248f7888a10cc47b4a2581ae)) (q (ReplayFast.packedGroup 6 0x448c456476993ee0864046888d0d9e1b6c4f38a5b02b21da448d88fa911b086c10c80a7050221ba43fc28113cd21e603d80a0900f201c4e988a11119201e403887910fd201e0b0880682930edc04683af09a2132c213814892c70cf436e8364843325b404680a710b608644b18a0f104e055c4de833b02860c1c17b82b11072211c11281e11079283e4c4821912da029c4f789ff8882213a4f7c3b7075e444419e84ca931302340a2898892c7029c4b6865b076e0e9c415895f8946207210cc96d014e216c32d83b7011a0ebc42586c312c6257c0b082190dee05144138443099525b64b689df141e215c4ff89ef076e0ebc50f8365067a13545208a4d014e20ac218910c949b053c0538826948327bc1db8a0f10ae0ebc4ff8a1f06ca0cf451ec43d09a928d643586b310e5287e4ff821b05aa035a507c9ef1379271619c89c494170a7c1b249ff92da27fc4ef481d811a20747598a0782523e3a4ffc6f113ef029c43242e984e2042417449f384e20ba24f7c08d028a13c44b689bb13bf029c42549c985420a740a149bb811a26ea4b6c9df04361adc4e4896d014e21ca4e4c9c91379278e03c80a091af0c8c19488d70ec223fa4efc9c9011a26f42788144903b048c0928edc9037207440d49c9869604cc19389c90d62029c4a988cb0182030c4218853057618144edc8ad22460d524e4c21b0d8204cc053910912a526264de8857811a215c7c881351e85215e0468137027a3c7a34ac89d13c5130e234813f021d0ab6156836485cf266c048421b814e08667a48dab1b4e02344c4882f05ce272441e821b043208744ed882b12da051443984a909861a5442b881b10422074402877d0eda277c41380db05320b2c15f886b05a6210a4efc08d01c203040a188430676421442549db811a3e5c0918ee48f1320343c449c9931220bc4c9c08d132527063c58376931302344c449bd814e20ba173c08d014e0b9c42589bb867626b61b282a102850b9e05389ad1e9220ac0468145095236ac7cb83b7075e258c43984cb065203b40a18341068a211c41e82e7043a0784347883910360c3440e88430efa42124dac7350e2926864d0808e935b02347cb8ee5076e0e9c0908127203a103c24f49a186ea266e38f877b0f21264e1a282250562050a4c6c7970ffa1c924c4cf97026a3d224bdc7cf10161e924bac3cd00a2024c4b4d09d01311e0e3c187851031243e053896312da243c4a94963811a00ac0148017003e0ebc4af814509920d240a190dd10b60584413495f905e056442d4953905e055441349478202020a3b1c8050ec51dce40e877290f3056443c48a182aa0584474476994b60584450463b8352089414e81d686570d1411242818c76035c3b4828111e20cac487c453109d232e41588cb105d23c612f80a6913308d441e463b8502126427a828108620ebc00f802b088a0e2c24c84490c22035c3b483b90c762264478890f014e213a487c6270b02005c014801f04be16fc04190e71226438a478c0d70ed20a0421883af112a0edc26a911d11e2097412f884b10d61aec43948f1814e21ac43986bb121e212a44cc02b075e0ee400f838b0d1217742f1864b0b96171412485bb10f706b429c463b8af21a242e585c50bba192c124863b0b751da6140876913be21ec2238449150a226435d8a8d0da20554479487b85020cac2298a028ed31da41858027002e21ea3b4c30b004e005c224853a8e0b0ce44a3463b835a44a2141c70505050b9606e83e708390a0606b863b050222543b442818c76035c16a88f10c1e098c5428281060a0c2c1dc83af004e005c313864b067a1aac87389470b6a06b4894842505ca032a4a3c1a9048a0892478c63b01ae0c2400b83050052066c16a88f103ae096c43249378c4a446a478c3b9075e0aac15981a9035a16d4873828122362a1231dc63b060a0c2406b825d05aa00a400b88f10af2066c499c1d705560d92478c0d70c7609742e5463b81ae23c449b82ab053a18ec499493b884a133249bc93b01ae225428d864b0c4e1aa406b88950a36168c47889370af2172a49dc0d711e218ee12f863a926f24dc36289d70a7e276a49bca490a7e2932499c0d7126600a400b81d70b9615e4489c28d033523c606b88951226146c483897b0ec223c40f0895b12671604491c2530b95245e20385ee9227035c44a82d504ba0be418489c112b60d9419c90f6921f0cec1b2490b83520892483c3470b5206a411748f1938226b436289b4912b189416e911a8f6f0d1c2da476994a22a1436289de8e170aac14e81dc8c77216c362884a8a371da486f428194a21ae4546426d8c4a0b7431d42638c4a18ea06bc0d70a361b1435c828104da098c3db88950e1624ec2a18545150229cc27d88e18c1e23062bc85188e170c2c3854895951a280c22082e48e170b5c1db83a70c4e0b9419e864b086e230435483650e16127c2df86888f6f1edc3b4451b850209b406b8029002e248c44a8a5111c2150c2a28a4d149213ec30785790a360c240c948e185020c1444ac0d704da248c14087690c96294431385430a8a293487c8a488f6f277c32591328ed32a5c89a428184c6035c136828101f6227488b912f067a257c549862705ae0edc1d7808d0052007c1b2814304ae0c7413b82b70372446435686a9099a178c21285348503035c136889d225e) (ReplayFast.packedGroup 6 0x132a075c0e701d600ca8b6d09b013145ae39c8727013142de1ec90b6a2d3016c01951678cbe15b28b2c5510f35458e89e8376a2c31dac3ef515f80b202028aec04b2171456e10e81eaa2b3118c3d1515782da00ca008c73508ce043c008876aa2ab14ac1c147998fde1e628a9c04503a202028a8c0b10235453e01b808ea29b012c04c514b84062a328a4c3d70715451e025821d01354516025809a8f071e0c332514381620332897c091221b000404d50f78426027286fc2172141130e09f84c32123002404c5085805a032a54dc54f042e167a412c04b0e2a426c04d48138136002c0f54811a136203610990a09017084c04d454786d2151a402c5dd22191ff61e0912e8ff70f041f047f986d243da380c3690e011fde1ec90de85cb188c17247dd87aa1f721bac36906e90de61b4837886e70da41b9437786d20dda20dc62308351f6e31190908c671874319441d8c461072349c61f0d251a3e30f868e8d2f187c34b46918c3e1a421bfc36b06fd0e0e1b583828faf14fc658428784de0a1a142c26f05090e061b583808f670c8c842478587b22a6a3bcc7850ef11cce3c287328f3f20143cf4299900a0a623bdc8050f651d4e3bd87528e971dec3a5473b8ef61cea395c77b0e551e6e406879a8f7b1f6c3de47b58fb61ed23cec8130f391f3e40988108eeb204c3ba47c38fae20923cbc7fd0f2d1dae405876a8027202c00947c190161f3a2e8c7fb0ba11e863fc85d08f3f1fdc2e8446f8f8611ba3cec7c108dd0e763cf839c8f371e741ce476d8f420e723b5c79b07390a663b682988dff1dac14c40138dfe004a898c08d0289439e1b4850b007644c2850c3cd214121ee314887aa10f189c8734c0f8592303a0efc62903bd04660468118823b023408e411f811a047a1c8c36d07210e261b683888d4f189c3534b8b858e2e2a178c27905e11abe31386ae8d53189c354411b811a046a1fbc36f07ed1ab631386ac8a7318a429c4cdb8c52336a29ec6290a7914d6314853494c718a484345378c5214da1c7c36d071d0e2e1b6838a8a0b0dc4282417184f605c2217c62b085d17862f08a62a2831b8444a48d7864e235a06bc6b101ad331630e8cc48fdb0fe424f47d58fda1f5289fc533037144f63c4870ea2770f5c1dd512388ea448a89ac369226924ee1ea893a8fdf1f5c3f751398d1a167a89ac1fd21ed1c0601f82050a261c0202cc05700b144ce0fe809080b3016415b513186ee1e2e3c5856aa25b00fc896512f806e44b2389c77b0e2544b61f0912b8f4e022e38b808e8113022400a808a8feb0134526419d853217443fa876a832b067400d8194a2530b5c065512388e617ba3b8c2990f0a1dc239bc80d0e6d447e01680d0a23b1c3c38bc80d0e2d446e0c481d8a2330dbc1dd51178e2e20343879111806e440a3e5c9d513da1ae44f2478d8f961fb43c6510f8ca61aaa869c037038e02448698242928324144a48237128144362f185610a7216ea885cb41166a1ae459e510989d2125a883c6a1099544161f685eea207071c85a510181c20d140a150fd8046065a87cc5070ad543de01f850b0e0143be24a87e18f8e1e9a036c7e1101a1e9a035c06d000201aa875c48d16cd2706865850b1381439638d874102cd1eee40287baa0a713cc25147438ef61d0a2afc5610abe17ba7aecf5d20a60f447ac4f5d878e0f0c7ae47b1a25a1ec2871c02f0775437e35284d0a1bb1a742db50db8776435e1b885ee9f23136c24b4f8f851603426d5d0cf0fbd1c7e3bd871e8e831fb43a04da78eb208fa3a6c74d10161d5a3e3c80d0f8d2a6e238869d09de134254bc08d01624392549c353047d2a3601b809095131d743d54a858c56189c26a4a8187460e7c53ec62b0c4e132a531c2a70bd614da2a3c54706ed295e275907e949b00dc0344a4183fa024a51ad10b01991ce63f68738943f103c09884a0941f109426549ff8cde19e42f749eb844a16ea4f3c1c121b1274e4e9809093bf0e841d389db84fa09ec01949d3a12e15b24dec34b0ded26ee01b81c721ad26861e38f508ebb1f5c3ae47e7807e26822d3c4e707c9134e3eb87e6899f134c1d584ce8b43169c2d083ba9313189c1a191028d57189c355496d85ba07724afd0ef12be279c35989ea92bf1aec3608a9a913b05ac3a347218e42202c38646958d2a22748758a5692a70edc1d388fb881e129246ec97f10d51e8e3d1839c91971e243d348a1807e215e048885387be209e38f877b0f59207603487118ffa1c423b4c86b0d7e216a375c28d03b11b8e11281b50b61086651a886e82930864053886f02920c2c37141498ed2029c3718827103a1bac37186d302922622413c6eb04320edc1d3895f11891bae053821910de1da405386e30dd620764dd882e8ed3029c42b88270ed2054c40e84ed10b5209e05386e304320c2c4374769814e20aa371c9df014e02343718145076e1da41d78853099622844ff88269143058442d487f901a1f82140c6b10501214e053808d0dc6051410c886f09e20a0410d46e38ed20864371821b10a621fc10d8219076e0ebc450885709aa029c21e895291430a0447d48538dc6086c3b483b7075e134442b88e911ba1af447f46e38ed20edc1d786e309a22622371c9df0dc6029c4a946e38d62086405389bd119621bc19386e301860304435885310860b1c2fb89da911b))) (q (q (ReplayFast.packedGroup 6 0x1e941f044c38e6a426c1e884c2a62b1c5c3d383e0a627142c1bb53118b7a4aca8ebc03f23ad03a60748032a61f14c41c8530d8c52189c2dd530b8096025a984c63f25361994983c7cf103d4c1638485d0a60712b43ed5301878e027278fd1cb1e3d4bfe1e383e0a5fb232c1f052fb8e1220625edc54317b532062a18c80a5f31dcc40752f7807e0b9c1ba52f5878e3cf2979c6290c4e16c2978c04b00d14bbe02592b4a5db011c06552eb9aca42846ee5255808e033c066827724a94ba602c8086a5cf305c652854519614b962a783c50ed525a60258968a5c704cc26650c9a1921252970c4f125b14b7e2338496a5bb118c1e1879aa5b710d41c544a780a20e0a250c4a10746129a96cc42522d94b5e091820301254b2e38b909b2596023a96ac03f25214b4e34684b8a5a301441c052cf8e3a1ca4966c0912597000404c41ed8aa207b2964c8cb06e94b1e01f808ea58b07f455652c38726021c221838a8b270b4c0c9458b8b160e942c945378b4a06d429b52c18352075a0d7c03313b606bc15b52bf86661a4295ec0150046066a84bc03d0a1a425a95dc64913e54ae62fe84930cc94a6e31f8690995b17f416288ac994f168c3564ca38b421aa260cc5f70d76305694d86329827328c60c8c150a7e304a651cca70a8a150c6514ca7995a150465350e7a19a439c3aa8399256f1ea41f052b5878e0f84942809aa56715642c752b18c961aaa7c8c4631f214abe23883d907754ab601e820501214aae000808ea5530f141f052a7a50a4282847c69d211d4a9602692a3a2aa49c43fd52a182524a7e895927ca4e713cc939529d87ee470a915d22b22a14a6e89b8354a53313bc8b65297880e10348e15295a526209c93e5293806e4a46094808ea2df49ec1ef516d87b245ba386d16d0e194a3e2338494a3831d3c38b855103fa1e6c0498091021600140f6464d8b26163432691c0a51b42748a3528ba2da1e92944c4e7026a4a1e1e3928107bd4a1639587aca5071dac3d252818f4a426c8a6527f826a026293ec4e707bd1d2e3a587e8a4f71c4c3d650b5a16a0e0a93cc03d03f249b293bc71724eb1e9c3fd489d83f222723a3c1c303f21d1a939c67b093949c63cb87a8a12f15ac84b8090a4df00dc936c7fb24d7209c048526988ce1e6a85ac5412169499e8e785eea4cb426c3ab526387a204f404e5261801648ea85ec16b0082144485890bd06ed27061b489c0a4bf11f40a5525d8ab216da92dc3d108d247b492cc72b0f45495e0b5817ca45b426c9165255815e0ada929c3770f1e1e443a4871302fa002c03452518aa2439a927c0f301a1493685e817ca42f07dc90b524b8e2601a2924c78906ed491e27d85eea2c315440fb91610ad542a60fb90a8a48b01441e68098a4871c8c3c490cca48310a41c5523f896e10541c5523d842e02720f4c21303d148ee2a881f703d548e610992378aa207aa91ac05b06da0e4c3ee50b987a642e23c6c78d22f548ce10e90a0a463109429b8390a45f19541a186a8a45b04cc8a6522b86820472914c7cf0cc5489e8bd91ed0e561f32912c59d0fde1ca2911c135229948860d8850102e1487e276849ca43b04cc8a8521b8a9e15aa8f8c10523e1436e33891c321b5479e058812d23cd48661e7876aa42f1544865521587ee17ba909d1c70129484648c85451411483e20591c2a2f713748bd520d825a02c408e520b8e1e1c5c8a752098e321d548665207830e00ca7c7c13708d2043a081c1031f1d48160cb8523072111b62a981ea88d711ac23684010f431ed43d0520387ce106c200849b0f7145ae233813522d6043a900c0ff00b147fe01181988abf157c85b51fd820603ec15b51fb8ee21efa8fcd0990139474e1b691d2a3ef426c8f650f3808643ca8a1c12d228547d60228083010e47ce0e880a6a3e303e415b51ef80be0ada8f6c3d1027a02628f5c0b123d3010c8f3c40f0202033220fc41f07ed479602883cd026a048c8f1c099213a023a8f0c21d0139477e1de8681082612928eec559216f023485b51db8096019a8ecc03f0a16475e8e3808ea3ab46cc39151d38ab244ea8e8c1ff012147168e290a0a39f032c30c80cca39b0f2c295837ea39700fc0ff91c98a2202448e3c99b06ed471639187170121470e2ae91c18ab617ba8dfc03f0426467c85051bd8706084429285b4a37707e48adc55302d6456a8dcc023010146de0fa8553151a1c7c3d151b58f361f428d9c5530f3545c61e59170a3631c1c2da51af88420fda8d6c1bb00d1463e1e8918ea35710848d4c0b307ed469e0168196a34b204438651a3879a14ac10e80d58706263485040cf81aa006406751a1a23a29328cfc723233b1c5c8cdc1f5012144f601b81c322e644f4526519988fe17ba8c9c70f0e2e464a88cc6810ce2448c88c85eea32f011c0cb802d019946568c89110a32707d4546517d8ab208248be5191a23a2a328c7c13f013146364088714a31719ec2c448138e3a1c543a8909b10254626005809aa14700f40b58095214642ca8c3c80d230b1c8c38b80928d5f0d0c32a86aea307427c8a2514787a6451a8aac3cb22a946061cf83ad0b1945fe85181eaa2fb16fc2c6515d87a64572089c467022545ee2318494a2f31e448bbc71f011d45c62889170a2eb10a407851738a220dda8b8c3770a561e1c3c983828117022c3ca516f8d3a) (ReplayFast.packedGroup 6 0xb4c495c4551255243e19080d7121e0b5419e83650642035c487825b10bd243e3b08321050229bc06b89d70d82299c535890f05a6094c18b53ad82a223b2190c321273b029c42f4f1b889e032a190c321129e217c12c8a66864307c41dc83a7011a3c6c2c893ad275e4ec44b881e113720bf432782f1132e0be414e832113ae24dc15d8a6b06aa17e49ce53b19e360e9c1dc81f10b1a4eb49d7821b049e217a9d7c1f503e63b529d6c1f107720e9c78d85910b1a00a400b819b032e0b3c17e89b903c225c412481a903ba217c03e89fa9e3707c401480171e36244c9d64f1b83f207ec78d53ad9fea07f476a4993932623b29d5c33f04494ea62fc8284a203023488051ef8bf247ba9d3c1d1032d4e9678d81fb1da94e8e1a386aca7431adc9cfc63f0d254e7689b91eea73717fc4565391878e25a64b4914ea717053447648d3827e234a8fcc7cf1001456e1e991f922b51fc61e987f091130c041828888a70b1294993c50707f20de2966c2b1045d482e3248692a30f00dc025920b00d1460e2df932694b7141c8eb4397872e043a4adc71521361c743a89182900f44c440341ed879a07b2444c88912b50e5e1cb8098942f22d452d8493142d43f6343858e9453003404d48c583ea461a45ac8b5091e124451448b5916a123446248e5895a12c4472485b90ba216c01949478086251a553c60904d9152e55384b683bf1cac3ec4055a0723bbc7a9939103be015482384e1027a4b3202ad0fd270a40e47778f5303be01549c8938b1ce20f64238878509de04cc9cc902f0a964b361f187a70f4a1c5c84d92cca7331fec86287a480ab0154820539584264a9a02ad03900aa3ffc93e87a521364e5487b8f52a72f04a40495395a07249f49c58e711ea604f482387a5213601547ff9235101a40ba9c8d3911ddd4e4e022828903a6064a9c8c05503ea3ffa953d2a70ff54e3e0b590b2a3a300f48e8519da33a1e9a2a4c3c70096071c2a446858d0a17ba9c6c4290a660ada9c5c0551ffe3d4c0259039078e202c7a99039078e4c5a99cc3d126714e2610993879016499411e538580aa172a98bd09b262d4e0e1098096a6ab0ecc2dd4703809a1c0c3fd5283842608f287ec0550b8d1fc63f8809a9b8f10949aa4b7580a245523f0c7e1092d015602a8eee86fb129422284a280ab40e47a983c707c21e9c3d28717213640e41e3805516ea0df47e780470002024404781f10242048c7d0828d0162034c0c9819502de43826e1c12b02352de61d9803296ef4a0c1ee404f809e04e404c470d8e1a019a5bac09923da04cc09a90471f422d7e23e8b578256454224cc49901a5005600a90fc8fe31ca43f7859e8ea71d4c3f84b3980b60e3256ac4fb0a692a9e3ec872b01312a9638e875123752a8e1f087a70e2e087a526c3c700960f84381d27b00d101567779039037601547388f53078e012c2a4c3e124f6293202ac1d1207201540ef85490a97138491a90468a933f3c1f187a70e2e0df4777411188ce04d4088437d807a087e0fc809083bf0f1c7a9405583a214747e7903904ba094c124825f0462371c6e1902f0782077c2ca85c1209e13ac1f287ab0f4a1c0c84d879300aa14941c180511ea5015602a8b4915e22d1c0bd853f163a0b4c5a64055837601fc02a85490a9614bc10f82d308a22c840bd8af6843f2da45898b3d154e10e4192835102aa2d7c06d837d0132087a02ac63100aa14fc5b18b3715461b0435d815516e62dd43688ad480ab0dfc1c18b0f16722a9406d805100aa0c9410f41dfa05e41342e281df0a562c3c59c8b49064a01fc5528161058a2d9422886db088a2ddc5bc8c1916ad1cfe0fa8eee812f04d40b2873f0e7a1cdc84d809d012e0e5c004810ea7030a340c9537f839a05b40c953598aa64d629bec5170a2a17ba9bdc4d907860f8a97ec13d26494b4609d914ca16b00ec3d387a50f521e243c98711216a0dda8dec3c507c5438e046848105de438a862c3cd25a115be97e931283db014484d8793237a026a0bfc041218a1e3c3a884d30a2605ac0fd855102fe07b42b7827f05c6196c18e537988ce04940875377807e0dd291fc4630f82426c26e91ed027a012491f52d18f26426c02892d1013210549715375809644f22b9c3bd076a15cc2525373809a0e0a9b8c21313754dbe1018090a6db0e64102856a8fdb04843f6536ba14e32b29b4c12922ef125c8bb87cca6cf11f421580b707ed26d64da808e8fbb0db43ee53658cfa162a864d0c901254d8e2389273877a49ca9b0c0dd0fb5101624685fd08094d7e31f868ea3df0b04319405d80ba47ba9aec2b103b94d6e2618714a6b31a342cd535789d60f929aac47107aa132a8b7c04b078e45bc0335353805a006c068511f808e447c0cd53518f4e0f7a89dc36d22754d3e13092e6a69b13dc0ce534b82464b1a9a4d27b00d5438e871811ca3ff00548ff410d826a04329a3c7190eaa4d160209172a687011c0689341805a066299fc3c122594cf61e692d0a6770f1c1ef5339827e453299bc53f16914cd634386850a314cce09880cea66317dc319532f89321844344532d898e4cae1a486aca6534ca4795850b1e694ca6288850d1ea54c9e10492b2a64b012c386806881c712bc90140df81c6037c019532386ee4c8646583dea63f00ec033531d807e024298dc3c701354c6633f84a0a62f)) (q (ReplayFast.packedGroup 6 0xef420791f6a7bf0e8c9eec3b50b214f6e3d3937aa7b3214c04753d7884217ba9eac01d0062064a9e9c28903290eb61cf83ad0b214f462ea85e30a3d4f3e20384a4a79b18ac07682b6a7970c5c08b831ea79319f495853c78a22364a0edc26704d20b540ed5139879e44e29e2c60f0a3d4d662959358a7874aa49e0c7a70e2e4b529dfc9930f494ef61bb93bb91964dea4bdc12923ad0e661cc897a91db01044764c19858e30628b5c12522d519be302866e886b17ec21a512f878e44ba8adc21d22b54bf61e892fca6b30f3c9ac53b9878249f2961c05b2585425e1029096a2e301048b850a383ea428a918c3d5246104460928110942f048450b525183ee49429dbc34502954ea616093a8a6ff01149bf53a186524e82253c3cd094d482e197920aa61f0f5c98752bb865e4aea20fc479083d1e2e3c58376a76b0eb42c753b391964bfa9d8c28d03294ebe26b84a2a74f141c6c952cd97062d043608b84a3cf42c41f050fd877a43f2858c8cb06ed383610e813d22b5380609691ea9be307c428385909bbf1d248584da38d0e47da6c9c37711964aa26bfc463096d340e2a98d029a831f0425c4d0389b20da496e935092f7118c26c859726f625ec25c4a738c2e1462531c129258e1ede38b8a7284eb04048fa411384ea09c408942738f6e16c20f4c045274d043627d8a62802737c40f48e011a820f1c00987150f4a04346bf8123258e3722086c12d07be135c2758e0d081e4c62009cdc903d238046a0827504e60da401f80130096340c0868d93024635fa6c9c12123d504366a0803f04ea09cc1b480130096340c02181e91c0204348f38d7e821b1cd413a8271021907a69668d411b2635046e4803f06d207a46d1827504e6377c00993ad8e2a4b526efc04900a2012c6ef8d0303a243ce1c990f2a73b011c9c0538b89ca0f8a6c9c1f91b254b366a0931f0e2e4b3298fc7a725fd07a66a0931f0e3a1d440fa81e8a63f35040fa8d41259b024401f8dc88fdb4ddc3f692c6a5030da43f35261981e49f2926c7a524f92a5e0968a9683d309c413981e8a497013498f521f87824dca904c471243d47de23b812f0949429602290a4a2af47c404350d7a4fa209c9cb509f807e466a408c8110f4930561ea83ba981f1e9484d87a70e9e084c930880a94e70f1c3d3927c94df45943d34a6b817600ca533c04b23d91d1e0b585110e8d29263f9880f0cc91fe610187f894630dbc86b4a1b807607f4904809093f715049b949d7838e16e486649b9812247dc38a4997806e444488e936e93270dac23183c90ed525c626386aa929f13841f2492787a248fa48dc1c300722932487c3c7250249f2476d24d06ed152e09e83d109ba118c2a548bb8162047a448c3c724f9217e1e88098900f084c84f880a8b73492c3c845b38b720eb42d94781816204622d7c36d00be455a2d5c5ab0b5e0eea3bec6450cc91b8e30188ac8daf12bc9b0466f891e289221ac5670cc50c8621a8a6f064219bc4038a728cdf0c8421a8a6f0cde1b8c4eb808d0dae26e417f82f111760d049d646d78dc6275c19483210d62023436b86490efa1dcc40d92bb24161a4425485950f0225c409b88ed068a4b340a6478186421ac437189d70dae1e04401939d086a29bc0f08a67129e1b84129830f14d6265c60785f90c65201e3678a668dc70c841b0939c8daf0c8c42f8a490dae10d4537815f0dc622ec4b88313046a253a36bc43514de0c8435883230f66217c4cb8a490622057c45d4435864210d436b89d70dba299a36bc6d71492201c0b08890900f1b5c5248435011a056448d88ec8dc705840ac8891220223b236bc4350ec226e419183210d621b5c403885f14d61e042f9868f900618ca21ac6e312e21a3c4eb865b064227ec37c86f70c7210d416182c5124e22440d48249121d10d64fd8a490dc625c434789d7086a08c40ac899293f71b8c4b88a730d1e275c194863f06421ac42788807226223b442f877d10361a449d08595096a08a45188231086210ec50d8c1914d5217e19088070d6227ea371ca730d1e275c19483210d621b8c403885f13f70d54118939c90bf0c8435887811006299c3768a6b0be618ca403c2c7058a29ac22a88908dc70c84347865b0dee29244eb8a730c7e1ac43718295058a22442278443143628c484993030eff43a440746e394921b8c34789d7086a08c442f8161014201e4448443586421a3c32d86f7149229cc4eb83290d6210d450d835514e618fc19086b10efe1f3c8494435876e0ebc21a844f100d1b8e34783b7075e1b8c2f985fd14d6286c21a844f088e201e26588068dc7249c34789d7046e0b0c3718a6b14e60ca419086b1011a0d543be881b2742299c25486ed028a292425888ec8dc729cc34789d706520c843588c148d1f1a3c4fd89708d1f29cc31f83210d6202343828339124e1b8c377824d14d608a411285f30592165415886330ffe206c348868f066a12a49c546e386721b8c125885e8dc70ee41d786e3045127ee5398a67066618fc19086b1011a1bc43778a4914d617cc4fd8927059218cc3ff881b0d2612a425884ad11da28c419d80ed029927ee19086ef14d61bc452486b104ba052410a92bf1042200c3dd8633052a0b2c44889fb089a110450d93031461243e0ee807910bd0c8600b802706420a04537890f14e61acc35a8a6b1492) (q (ReplayFast.packedGroup 6 0x48ca438e469f0f3c94a7993450f221c7c28891d7226a535c7c392d52a013e1e09081231f0d4c662079318a9e744d4792803f06d253cc04787e70e2e0fe43d38fe314c64cec7f584d709d64c647fa54f3a26a3c94a6b81210252048c7c38feaa9af07e472a94fb27f700fca6b4f25a26a3c947b894f30252475c28393fb1c6a53860e894baa7f744d47928f7106d204a43f383f923ae141c96a87190e2253cc0f893faa6530744a6c4f25a26a0da479291d70fce0fe49944f25881e048ca7993ed1e494ca628394e1265115ce28383f90ae5545e1e083deaa2b016c1c9808704da117aa89c2e3117554466ab8d590bdd543e1059364aa1b0ed4252550b878a3ddaa55c5532955542601f911c94b7048452d5507a5e2141c8b15505826a4de2a81c1f91f0954060fc8feaa3d70404a0e4f87a3d63e1a7ecc1f91fb13e1e0fc8f86a9ff0a349ce802d0202032a9f1d3e306ed53f61e3803f299a53e41ef54fb83f23f8aa7cc15302ba1c32a6fc03f29be06ec97853af8d0e0ef4a7b94f1076a0fe49d793e4a9ef1a1c1de8590a9eb4dec79954f383f23cd2969c3d308d204fc96954f18d0e15caa77c13d248953b60e890f380b643ca900c08524020222a30c52528c153ae19e85b6a9cb0884a72549d840e00fca6c94bb02425272a55c03f295553a61b0826aa9cf09dc13d8192a9cb088c15b54e386ee0dd428383f929c3011c103828d02625132a44c2772911537e01f94bb051a4e74283802d06ee4bb43c880f30e26476aa6ec20727f5536e278916ca23b024438b87a70e2a426c1e3911d229a055c99d54d9808e0a34a5d939d005a05bc87080d2a9af533497f54d58f261c52a69c81b0d2553462838014a99f0d8413254cd878e1e9c3d287a90e2e426c388914f229a053c8ed54cb8d16442c35d86bd16d1532632d8316a7f3081c9fc54c7843a44e2a23d4470e395316011801b0105530e02d838ea983153c2b4470d80961c325b8c6c516e151b6146946ca97f00b400d80d2a97b0f1c97f9285013951b6a36939ca23b2a3488e91daa977081c9d854b98c4a189c37d54b7878e49aa9c6c1fd15191a7e1eb86fd0df218e434f805d07164e341c654b580ba1f72a59c03f29630f1c2b754af8f221c7c98e54ad83fa4c72a55c3d329530874409c8130121529e8cc811ea313024438e87150ea2426c8c49236a5934b241f047ed8e2e1e243f64917881a245aa10c1291f1d4426091813728413e3e32f9108815b3e3c09b80ac933700fc24e84a307f204844cd54a58c3e18842cd54a388ee04bc251541d851a5072a50c1232255527e1e2926aa93b025428391c6a93706a44b654998262128298cc1312631525e01f9312833b0c8c0ce446b890e11aa081c0470205445e01f9117233526d609189b51f1d52561a98166a9270dc40b78032a92311dc08f4f8f82463e3a170c28905c1435686a936ea91f0404a3350e783fa439aa46c50727f5522e2d684caa9130b3415b5487881e4fb2a42c03f0add493e01f924ea90707d45785481807e51fe98a919aa7fb0f3c9fe429388220a4c068547d8516033aa3dc51d16dd4d46a38935094df0f0c5375479878a3a4aa3bd2190f49133e3158627099d51d6a3187a6a8e71e6c3f54a6f94de4deaa38c36922c951be3699086a8db00b497650ad87fa0fec856546b96762dfca34c33d0d594d0e033806901e606ec9a1545988125162a33c40f285151963d385a6a8c7118c8b25461842216caa2fc03b0add517609b84690971516e2998390a8b302cc20f5451a8a21c3aa2bc16f0a09151e1c885250a8d51560f18240a8a710941c847a187ce1e8451254518f124d12a27c6a10cb15136069944b805a066a927c3c10add42d61f3819c82c742d43fd40ad82c602b492752178202020207fc0ff242d12de23491b5096d51261868198a17b07cc85e544789a615c2a22c74f246d510e13b827b0331510613e827701a150fe2a28b7aa87b09dc13d85db0bd614640cc40f9808603e405780cca8771feca1cc8cb268950de295941aa86b074c0e682b6a8670b8c0f7543182560472606c239046a303291dc0e1056d485e14592ec9b5721fc90b478b8a1615440fb8dab000a1e2a6d5d2171b5648eaa17c06d242d0cfe19f8226a837154ca0d542d89921bdaa15c02d032550a61469332a847119ca115427842a167aa12c28d062d508e0928494a8430d4c2718164a83f02c409580cc896f04dc23484b68eeb1dd437f541d816204ac97648bb88fa22eaa0dc2150b39483623b920c86fb0eac1cf837ca40f064490351a78032469aa0cc27704f6066a8d6c049235a0052a0bc467024e125aa0ac36d072a2142a09c3a3076a163a2b9c3bd0b1615cc2c8499b812a266c1ba5411878a0f0473e540f84161a1c2c5540d807e49ae93583e0a817131c264845ca81318a41c85407841643f2236c16b08d95016094917aa8070ef42c483b509394ed61cf93b4a803013485a53ffa162253a9fec4690ed54fee146911f032a03cc0dd806aa433118c2a9921893f71c6438887150f260f244fd87f4a7f3073c9e953f788ce118c7d653f584ee09e418e53f384fa09e408e53f181ce03849764a5789c2295a9f7c4df07bd4876095921ca7db02c40958047051a034a8ccc48123314fae01f93e986ee266c8cd53e7878a49f29f2c37527c7232c1f253e18d0e) (ReplayFast.packedGroup 6 0x139c2338d7107f2082c0b38ab119c9059e273812304f209dc94987190e361d543a090c7282e196c18b834b02ce03cca2080471aa24d146a64d71892a43243e681f103f21c7c6a6929319d633922f3c5e70069353e099827904fa342c688813d023e11f469c4d1f854a0aa413c827d0232497c9f945ed841233aa2f3c2790bce48346b98279241a352c15282a705520a6c6898b1927f6339a2f3cd4f0bce17b46728d4b1abe342c0468b1b1aae0f0493e87a70e2e4e5c0f881f919d635322f6cd1f1b760f1c44881290f4e1e9438b909b011e000455080988bcf09e42f383c70bda338c6888d31011a224458d87a51a46426c02891ed013234e409988ba8bdb00fc5318cfd0bda33ac6c481f9296d17b60f894b68bcf17ac2f385db0bda33946a58d5f1a16010c04693c10e7654426a7cd79007635c40f882091a9e342c3a38d4c9a9f353c88e8d309af335446dd8d4f878e09e448792951a9d35c613d82771ae2357c68581290e8e475c6a685072aa535c601d8d711a6253f498f808e9ae309e4531890f1a9f3444099813d117634e2550c27904fa04cc09a813d1ae62a846df4d1d84f209f46bc8aa11bf933ae0e8951a964f1a1c9fa4b258bd60a9c26b84eb1b9e10948b69230963f0ef48e94a1fa5aa223638b94648f071a7427886f88e7709ec13e836d22d100d639d8d9f078622343c184d70292287c1b68b1f13b600d40238d1d1b02365c450817b27fd2c7e39d8d9f0f06135c0248d4f23da426c3d2933a96370db413d827d008645a250fcd990e76367c13b827d143e33ac0218b191b3a4dec55881010f4e0fe406587c7024245ea58cc40f1561287e13c8b191b3a48346b88d1d02461ff239dc73b19d6287c6ce8b199a9e0f1c94a8d1c8e7755441e08a1f1b3a353c93e87ad04f209f4395873b212249146b88133154311f408f4a1f89da1e0a446ca1f054a0a6c1b2878304f209dc6d08b1916362c741918453088a11445508b1f164a22340aa8c1909ea2b24a058b269b433684054488d89da553c4464da184ee36840538b1caa9f04bcaa74da18f061114558c0430202510250fc0a7143d01d6037807513b5287e3c184f309e2367413b888d1a3a04a40958ab0911b367c15282a904ee35c40a3813715911e0e152829b014e1e0c1b2888d09ce138450f8d9c965317fc3be488d854a0a6c1b286b11a3a09e413b8b2b164222345b586450bfe36841838af71652158c33188150ec607e41434da1957204a40918d9d2a9e35c2594cda103fa2bda446c67f061636740948ab88f0734740538b290f0636742738129157222345b5831315ee5554aab8da90cfa07f46d055578bce176c35886890af22d9aaaac7831b3a139c0538d1d02522ae4594888d16d60c4c57b8277164209ec5b1817b1b02554e023819a911b09dc59082bb04f22cac2ed829b111a55543d9488d8bfe22325a0c76311591e0e0538b2904f209dc2428b4116562c84aa986450bfe555c3c187b2aaaf176c14d95558d621b041318b68aaa72dac33f86870b962d9a5a0c4eb09c236a450fcd9f0cfe11c450f4b2984f209dc5948b1b166a13ac27384e11b52367433f8b3f0c8a17fc3328815101e200c40d91ef24162cf45a086d51675554691a8d98aa9f11dc9f9543188e25232972c00d25c90bbe05882ef286155361fc93eca84b081ca12554b8fe61ebc201506da0da13748395549878a517a994c4212651551e01b949ea647141c991554582463e72aa1c415235155061d584a4a10b00dc1468047009a1fd403381bb01e642149ce553f8f2a54e2a9ec471077a436e207945924121a0486d5329816e4ca2a6ad53929aa4a4aa9dc5c32a75500e2e184f30cf60ef4a0192970b111a161de8684aa7719ec2c55539809a4552a9bd209083e19d2a9ac0b1286154ce23381251f1d54c65bf932d15ad54be32f94c0aa5b001491b543da9ce0824a1e4bdf8d1a2f7aa93c1f92a4d5286a50894eaa5713ac1f155298f4e4aa2a93c3c524d6549600092a2aa4707ec0fe8ec6aa43250c0bc8950aa3f07ec92b551d890e0dca689cd131a220ada9e2c37107420ecc2c793c50b19546e02294e6a78f01049e35519873612e2a81c5df02e153ee2c7858b0ab6147aa79c13123d1537e0fc8d8ea947048c0949502a93b1a1c1de949c8ae700fc38b8789011e0ddc1ba81210ae552768fb84450d094f069e093b8a91b103c939544d867603840a353798a3e185c30a93528d0b1a1ca5146758cea1a127ecc1fd1fb1295e2738a56a22b13a483345dd8bba4452792c28d1e49472609481231c8532c60948d88982f32c46558543182d3c96023944c8fcf3c948e4948d26f2472410387e6a6f347247929379291b0744a4e5379a392081c7929135007e38d404892f70e320fe43888755291a0dda8e4cf2523924de2a6ed25f0239472689a91c8a9af0c3406851c9807e472401f94b71fc54c7e38b931ea6f33c9489a803f23923cd2994c40707ed24ee238893a9f0f073c0e582b69e4b3e1c79281d12652475c28394baa65307c409093289e4b3e1c79281f10fcd424609a909126f11f9e89a803f06d2535ca6f91d7011e1f9c283871907f21c44a6e8e8b14c63a12a6fc28d008e44d401f812129e6537c3878789289b0ddc1ba850707f25132a79c1291d15535e89a803f0262538ca6c879103761c7c38992f1011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc1314b9b857e0a12489c04712252e563598b3e971b532c5b64b878ab61412596c44b25b52c96a22872282c701341e08162898b131425f83ba96470ef433d93109637049c0474b1987824a5258bc4e92929217e025885e961f07d49cb4b0d806a36d2583c03d296d2c1638b9133000e4702581c21313cd2b2e95487a724d61d3c4edc0052165233e1e391448ec70f6486e4759a5524a148ae474d83ea52aa381c559077a4aba2f0c2a7053609ec3814319a166085404bc74d047900d601a83191636025c01a85e11aca080c3ac87a70e2e024c96b81211a3e352a3acc7590bc2253c6b087630ff6355a3b1c3e50b4e1d8c2388d5e8ec7135c27592d91ad51d6601a89db0631178601a82130631171e3d387a50e2e426c8974319812e00d418c81f703ea34f218cc0350462025c05382a7054a0894575820f02e609dc5818b110632171c35885e116161bb43738b13162a17cc3abc2c12752448440086328bc300d411880a715d609e4582827716060a6c27384e10bc22c1c1848963162a2c5c5949307241517863ab909b0eb21c5c0af815901264c0468545c786321d6438b803504620a9c1528225014e0a6c1b28b070b8e00d41a9815f0126351a18cc0350462029c15382a5044a2c4418c80350462025c2e545c7806a0d4c04b80351c1635ac24ac3c7181e0f8a18cc0350462025c05382a7054a089413b8b0315d6083c0b98b11047e171c2ca8279160a0c8c358831916161b6c37686e7162e2c4c58a863f0d224ea43b1882086331ac42ca80350462029c13c8b05047e0c8c575827716060a94154815f09ce1254557814b06261a7458a8b170bfe4c2204bc0350462233c5658319012e1c743ae80a713b608f45888aeb0afa17845868541161d276e10a89da892b08fc0ac8ac6862b083418b4097812e233c01a82310126474424a81210246553c18a820d1add0c6601a856315960c64358867d0b7a2c642ca8097119e08c413c8277014e2bec5968b2316222df410686450bfe353433191d1101e1c5c40d87a7257e253c5bf869d1ac12c6611880a704262c4218ccb19006a08c4152829b06312c6624a87170f4e2c641e38d6b0e2e1e9c9ab4b1987c649f42758e029513048c4624495812e233c58c803488db2a245494097806a2b2c152829b046211b41b28d4706a608c405380971a150c661b2827904ee1a1c098831888db11b456580350462125458dc2131a1512560538b1088db233c01a85bd1a860f1410a8b1b1a6249f43d3874f08da345c1068494963700d42de8d43042a2b2c118954f16361384a188d3896372c6c27780a716152c6e68882a5055234e40a3813709e62fca58cc231012647440908cb1041a0c52565c2a7006a08c415282248477499411d49db8426359a479c03f24d9233e0f8803511e607cc68b8495806a08c418a8495026234c224ac03504620c5409082a7054a0a6c13d82a909ce4e740958d1308ce07741f287a70f8e233c24a48f383ea00d2467c3f915611ce60df81f315bd0c56152829b04f209dc18a831d0cfa0d92381c27703ba064a0b3c1c70e05043e10992ee812f084c583407580ea055c0a78bc280eb2e340a98b86806b00d403a80971aa21f9c685410b806e49aa04bc097021604d4091939102ce1ce408792c719dd1ce60f88ceb0e7207f46c74739840a537a2f3c7a725961e920b3c0970216048c049810f078e04d438a909b0132012415282a9020e050c021827b04fa059c2f3825911e623d401945e7906620bc4ed416791a2233c4ed410f821604d404b81230e2a1cd41e3909b0132002408784610092491438b87a709864e446798cff078e0f7c3f38b248217025c08580511596179c39c816719cd179e565810b00a2025c1e385e70e2a426c58c80988bcf179c04981211a3d2c6604b87e71541059e1e38d1f0242024c38a871721361e9c04c91ed0266059c93e8d1c9597025c0f8883103fa340467594de90630f1c01b94cd263e0f7ca7c914e8217025c08588311afa339c46cc1fd0e7120c60958d1e8e7300dc88e45e79afa4ab46b7839d840e33aa0b3c27904fa5242085c0970216059c1ce8d7c82cf059c6b9839d811a2c6a0b3c27b04ee059c1ce85131636005c0468d6f03a206621cec3211635059e2f585db0a31042e6ee91351b61025e04b82791a22353c906808d078e34c408583c7248a45346918b1b19c5025e1e380971a6204466bc83c72499042e84d924c812f34f415282a9020e050c09a83c704f2025c58c80a319c620c4565914d02164594391409782620a941548107028604d455480a3012e09645cd409799d62e540fd8d1680eb00d415282a90bce041c0a181671a1633f458c8135078e34c427384671ae2025c10588cf11a201d45f3409788ce04d413c80970222236439c8727073a078c04e409783e2119c092813504f209dc0f281e10022025c3e2834b2992125a6b8c279106220bc5658b1b0416348c562924503ca496267ec1671a1604d41e382a505520a9c083814304f2028c671883115964534395820b158a07940f08ac7045e15642df90fd1a62119c3d1416782ce082c593c131164d33960988aa882cf048c0b383c7026a4e446b8808f19ca1c5467e8d79a1361cd48484d718002000c01f916b1b7533961e3812323ca023c38a909b0e6a130c8488dfd246a375a0b3c1231abe) (ReplayFast.packedGroup 6 0xbcc1ab826104ba52248bc862b0c52304c2298ba493c70c0418283ad0b1645e44f18fb517ae04045ce8c13072a110402f839096630f0c6b54adb9c2a070c7624ad396a62ed255ccad315b6042455c86bf15812b6e59886bf16552b4e56986bf15b52b6655f8b2f02122b62914cab90d7e2afa5e9cedd03e63b325d2cbdd17a62f2456e8ba516a62f627dac3a7077216425eccf0b02463ed25ebc3a1076616425e4c3ad16b64f7426849e3860a0c042c5825d13c606b45e4807f22f22f565a69337168d2f3e378836497930c04182858b0dd709743754bab97b22f242468bce974f0e9c1d081a6917b0ee41d981a685d30cb4174468f8d1e205203bc4b1066a4e7a038c2d103ae0d8c03b807100fe060c4584321917a0c8401948b1916222cc0194ba5974a2eac5eb4ba597aa2e9429f8ba697ab150c2a28bd4a38f0ea49aa4cc7956e17dc55f4cbd9036482a65cc2c92661329629c8c128faf1f5c6524c1d873e55025accb59091e124465e4b599972124c6634b5382422d4c5ac4b61983a124c6114b5b873e0e8c2684add96b62d8456e84ad15a12d8625784b116c1470619d814683670ce40d99488a313017c1eb945aa2f705b40cb51798dde0b4a6a5c3d30a9e352a8b4cbdd0f010e961d2950ca2cf12d49b04b5b96da2d6c25a8ad2a2ab530c1c583d70a4544be31286270de533661dd837119b144762748e66a1ef040405150f197c22f6c5d450ed8b1e504c94e4bdd86762f726b1c38900c133661fb86590bdd32ae313833d291130a619c8629036a52225eecbd302851f5e3eb8caa979b2f345434bab97ba15045d54bd3a9ba04625cec1b117392f362a28930979730946148cd8973b06dc0d54b53892612445a94b999a7637fc6b18deb14c637025cbcb9717322f2c25a8bd2973312c42578bcc972f2e645cb84ad17392ed65ac8ab9091a2ada5accac116b2123c5b54bb3976a2eec2468bb294d711041c6842e8357031453541a78356069a872c645065e4a6c40f81f7245108b60d4822ca167192440d8215257d414e3fd92712679409e01b94cca04716a4113501d88922ae280bc0011bd94036091912c9b330f446cc5003a1361dac04c846125c5297e0288a5f22a93e5e02891a2937300fc4dc49fb93f6475a7a4c13715993b9601d91c71519399e949812921c92dde09e8d4c8edb1db45bb876b09a61e1c2b4848d06e5069e0d380328ca319443534e0b826253c2701c3bd08e219ec9b184a307f204849404dad86d2486266bc989069205140a5910f01ce0472613cc271f82071c7294c278382070c72f43cb843a0f2a2f1c5d50bc61482612ccd7184a14fc6134cd78a8a150c66b4da985560a740ea4b1b827e4c92522c04b13af00ec4eb474baa3e1d2c8544111878e044210dcee52006405c10d901d14c63d2210dd01720063b9410d83bd1489086e58d821b201929167a483c714892c6e80b8ee5081e400c01f8f4923ca3e5c54b849f0266135c92292852a2d086e7a4821b1636408c1ea8da91b5a54f480b83c71dca2914801408b806e022c2534b1b9e922c6c80e901709b212a427a8e031f2e3b94053812902562ae2701c13d0952041c0a280a715a537f61e881291b3134c638a9292948b00fc52244c38246130a64acded000215ba58dd01709c232547cb8b1b1a62399a58dcc95163534c654b8133202e4a1c7a44d23a3661e9a64ad01720063b9401f94a08987130c38a934a992701446f64b1b9c023e5a52fd27125fd019e03387ed0e1d29162b79026945b103490449779636049c9ad48ffa8a24bc2335c1a91a45199e33385cd0cd523a619d814a91cb239452f8a2d096a23a2472c8e5148a12bc47f4957a1e243b2497c957125e08cc4bb4c91992632446988c949bdb47b4942894e99271a2c6494c8d8d763232149c04705252a6e1e98a9a9bbb07cc9c74b878a2a2e1a5e1c2d91785375e058922a973718145cd4dbf88fe4ca26d0c5c32a1d367e07093b69b3b00d46f64d99a47e152c38a92aa9b2f012c6c7c21d2635362601f91e49b0311f4099811a9afb253c3d2909b1af30f1c09e90f6928f0e4c4a340d580a21a741ec85b70b62084429280d4801b0f4484d876b001a47b2008c12707a604d4008871525220004001916a9ae30004002880699e71e9c67987a49adf0f1c6b5d43907c1359e020851127c52e1e0b78531170d35961f0927b23b535861e3945e9abf063c0684d5784e608926a8c5b104e6443a6a7c21713cd35361e9923c9a9707f4a544d438a16153c1b4887f0f121e6ca8e94c08f33263499e43cb96ea1e64295854f0796167269ed449032d0d1e2d483470d51247e307891f0a41006e011801b010934e60ff82031fd5324e6488d31192508b61a2822c9a631aec6984c938d66324a698c6c119c1348e1a293cc991b1acc35c8c8c98330ca460c4d1f9dce01447504d1d807e45e41bc4d178a1a3b1a689c50b0a223b42124c249258108ee109823b10153446271868d15a64cac5b6449f88ee04b424f47cda80a04a491387cd00021c7c94842ef89020bba685c67b20a53406891927299ff080c1099188982b11f4046836d182933f684c81ee99e71cdc84d909099cf11e423d83b507b21a742de93110b1a16c433b9246996319f49884bf384064e5c38e871b09a6431c8b3839b284114060d885010a712f9e09a92449787)) (q (ReplayFast.packedGroup 6 0x1bc46704649860a192417492bb2416041c25491c117fd27be34781a70de21ac40d783050ffe32e466e48e5859218ca347c6f108920c1466086f108920bcc63e81a70de211240d78cbf0d620b242f9868f0ef9069e3c086f10892069c60f478180f20d84030818b09e61dea0d3c2f3060a069a0ead2bb2416041c25491c0834f1b7c37886b109e230440d38107021247045f241a7985a4aec324877910324ae4615407989e60a3405d80c506c20c04168878100f204040ea88391076069a3c0c28d06c20c0408080ab184e2b7a0d7c455035d1dee5e981f503f23f020d7c0c706060c1408081af0ef62e820d7c0bb06060bcc5ee81ae8edf551477541af835e1dbc13b83050602018430b86251786031c05d828d0886292408083030942031417982d10f0223941cf83a7074613345ec80a315ba32ac32981a704cd2396182861717861894180827721da14722f1c33d0d5506be3b78277060a0c0403086170c4a2f0c06380bb051a110c5248303094203141688339035e02341d389ef142e44045ec90ed11ca178c36c86aa835f0ce40d981ae94930dc41d090ed0a411dbe18180610c2e115c3b7477f9fca07e4783476f97862f12329c33d0db20d922f4c6532175018606380608bbf01142ef448f8d7e2bda115c33b067a0d641c3417f87460e7c19d833d09a901862f4848f02fe0a340308303060a0b4403c822b15b211549a7876e84570a3411580610efe0184115828d1a2517a6247817f017608ac030830106060bcc18285e922d229245a78ab50ace049475f45e98606123c1828abb16aa124c5b9448f845617a40308f0d020229ac146817f0bd20c04079848f03f6310a535c28d045617a40308a6a911322248204a6b9e1a3bac2898ecc911314347e5422b84560a34444807980f2096c0ec488982fe08ac444934f014e08aa3b7d2e70de21dba115c303045605fc0948ab494932bfc556849315e508ae0bf822a916b191417492f90ef92226182830302fe11544448ad304570c04578828d0bd20184a808205045522263bd8817820202aa3bdc36105a505fe22b8303060a114c0bf8ad30ef51dfe68b8eee8ef705fc220845304560a3405d8301060617a403082f3060a2f743bf8b7903f63c32115c28d01760c0418185e900c20bcc7f58ecd22d23e1409192c482ff05fc1ab83610882114c2f4806106020bcc182807b04b60984146822b0ef6522445a8817149222247f74a49860a0bcc18084530882205c2868453210222264448bcb179a2e7245ac5e9051a03cc24781fb051a17a40308b591e191dee3148bca891f394c7e58fdf1e6200ec5cb422b84c2096c1ab8361060a0c0c56c83011572123c0bb828d00c20d2c079877b291208ac45a8a4909d23fd2524c567151633745ce8c2484572924733822a94934e94768865f19991dee6ca8ce9223a346a0bfc879060a0bcc180845308820c0c569877b195629240bf85e900c20a345a94a4995ea2bfc5768af716c229ac580880f095a32f23bdc3050606114c569817f088217a4030830105e60b4415583650d620a345a98af915ea2bfc5768af314d6188c1f385fb04e2191440a8a490ef614241ff477f95ea2bfc5768afd155a2bcc57b8ac50c8a1afc95c877f0dad255e401877b197228940ec8c06902f31846268c3318be316462a86450bee289435f86650f6a205a0bfc30508a617a4030830106060a345d18957203605fc7fd495792ae2ae25d1c4531f822e8c7e08e4b00f62b4a5d1c063174302a45694b97878e35925accb5916f30814a804b5983fa3faa56ccb5917552ae65d98ad91572317256cc4930922312a247c48f15b212442468ba0891f3084611848f17592d8635f86b518d52d4e69c8f0d04023b3256ccb6117452ae62478c5094d72bfc5768afd0be61df251ec1350bcd24be14880bb018a0c04179830504ee18a461494890362254c4f1865914622e74497814893c70ee45bc4953876e0ec4019476f86ca172c15581d725cd17a608085e88e73069ca44835703ad17a6375806105a209dc229828d08aa13cc39c85e9060a0c0c3758449183a0b4422982f308aa13b413b80bb051a10f427989530e720d5c14883a50ede0acc60992e7173a329c1d083b119b11dbea44862918251ce639c835704ba42343eb47399b520d92375c303060a031c25045e98b964b9a2efc1cd22f506ae14681710355018608080608a07011400a808481432ae456c4061860a0c042c58303018e0a3470580610142140c3b78ad28a07278c65583050602140ca8194888a07162c37893df075a177a050c0a1018e0c0470589e319560c149ef83ad0b161bc428185df86760e1a281c43d00c2008c1828301075a114c1c5845513c6162ca4486eb0bbe3292050c06105e60c1418093df2a6a031c705828d13c632ac1d68303014252243158d7b1a6a29f409191c1172e37fa050c023075a0cec19c83571b522f240b89221014217a4281873914d616ec56e907d1fd22f6485190188e73387476e87391d990e1e51e84f480c3278c5a9830506023ed45eb81ab05e6031c14880bb195609dc5d293df075a162c1578359067217242ac80610b7619641c3853124292e9618283010b1645e44f182d1051a075406382f31c1602ec655830329122f3c315862908b221e45d24b53818e0c0470580bb13c632ac182858b0606) (q (ReplayFast.packedGroup 6 0x47e152811f0b2a0a9c1178b0d091e17ac2ed851f006a356c6c2821d0a2231d22f6c21d007a07e4409411f961a24fc2f2811f006a36746f985ed0ab234a46c2816b03f248d46c283d9091e17ac2ed82a70536147c29c85110b6223b434e81bb04c62f2a08fc93f006a34a401a8d5b04f209f401f91330e2a426c499847d023e04cc92292351ba524ce01a8d5b054a0aa40a18d77026a24ca49fc0351bd20aa4152814b006a2c346ad813d126724cc1cec39d0bc924ce24785eb0bb6361428f851117f524be84e885e91cb1a7445ec4f1141d22d60918135155120ae02581f9232242fa412c44b088a1bf240ac7110a0e0fe49a142e780960b9a247c48f0e7207d42f2848f102a00d46c281f91a51205640a88251b3a123c0f88ceb19de44d46714825806a36d46ce8817943634a240ac48f03e233ac2df803519ee36d46f985531ab60f4c10e9147244a1de601d91470e461c943c487110ef20dda3c0d1bb2132451a3bec8251519123e24780351ab634a4a558db4891f123c01a8df28ef713746bf47798a824bc2375c21707a64e1a347c0351ba5123e2478649806a356a247c6490dd61ce410980350d1e374c02883cd101a4e1c391848f0e2e1d3c6ce952d26dd1a3e32486eb0e7200d415382a5046208943474775a1324c6a347c21313ce3614022873b127e08346ce868f0a1636d2375c7390c9200d411589bb19ed192637586490e72367401a8cf7143636d2375c6490bca1bac39cc0351a511bae6ce85511b3a00d484b839d1b091a3e85487df0fd2426c867871f1ae24dba324c5bf0bcb00d46cd448f806a09ec13b81bb038236140228a3903250ee6854806d0ff50e9643083798a7e21b21acc03519ed0b9e84d931a8457084c6ad41af89920d2407686ab0bca10ba0d5c33101b242aa030c10101460182062c1251d8502ee2da86a8814333343598cce80c306ac03081af06060bcc18280c701760b9c1b08ad3045645a40628bdd1d760284788422b8c4e38146f384eb034f2da45b586b316d90316168830505e60c0c18081af00c206ac06280bb05ce0d840638ad304560a348b494a306060bcc18281a7105620b439c422b955a08ac8b481231f6d0b9e180830302020a3406381ab00c206bc179830515a61dec5798aff15da2bf411585f70efa20544ab844115e108ae57f848f15f9069e0d39229158106ae03086ea834f2b4c55b8aab1582331c55f8ab30efa47e465c419183ee07f476b418798fe0784639410d807e0b9c1bc40798322061c30b8277240e278c4a980718cb228c2030c07100c201e40c5851c80e30b44030807100f2062c0d3830105e60c14a099535060a0c0c180844905a2018403880790316069c1969413276a02ec062810d174e08ac27a8cab087a050c26a410d860a0c04168806100e201e40c581a7276a02ec06284530b1e4acc1dc83b309fa22f4086843d0202358c0d541a784ba24ca03cc45306b20184324828d00f2069c30b851f09f6150c5a4438788fa54d203cc07906b3114c179830301762f7414680610c2e0c04182851d29f60c041829413276a0c0c0308449051a0e9403883a707420e1c6558b9d06b10e961d290fd0a3901e603c807105e60b440ea864915c6078457041a780c2185c0d384fb051a147a14cc3a10b1e14820d3c453034e01e40d782f3182e0a64324c261102d124e130836486b306bc60b432d874a43f214ccb1303c22cba0d3c2d100e209340ea81af16f501e60388449035e0c0418182f3060a0b4403c8aad034e09845db41a7849a2ebc5cf8bb117762ee41b2833d177a1acc10d90b30ffe069a126c33904960d920eac339049a0d9203cc301060a01e42298c4480f306bc180807903aa318c14c843d18ad0a660d7830105a201c41798c370c8a0cb41ac833b05320d921accc6b17de0ba43bb87bb22cd0cb64b1829984c22bf20eac07906020bcc16881d5186a300c14c8c3912c60984576429988920c14359863f0d1d075603c85fd09260c0417982d10c8a0a64604832d18161acc32492b9101e1dcc40d81d4865b258c1308ade85331914138861d0bfa124c18082c906b20cb417487770ef220643be86b30eea32ac21e819f053203742298c408eeb0c042298c4686b301c42248301060a0b441ac87750f010d66038830105a20cf41ac836517da0984562478198ce2fc419d836504c22c023bac6450d661a3e3c092b880f311240d7830105e60c146028c4f18620b24322877518a61acc45a80790d1e1dda3bac44905e60c046188271035e313c30e8071195610f41ac819f18922fa419682e901ba1dd245ac44905e60c0461881af189e17cc182877d0f032054347c803034d192660188b517c50d6619e84c70d560bbc8e04079824a4aea038c07100f21bc4224830506b2124c2298c9686b31bc42298cb2834f0b2422986330bee17cc64c40718de20c0418182f317822edc03881e1177d01c618183610de206bc5f08c2917b62ea40d480bb00e101e6378830305e6069c5e081a70f0201e437881af060607845df8c2921e1069e35881a70d1e19242fe83590c8a1df440a880f10061dcc40d82e90dbe1bc435881af11ca2ff40ea8cde91cb1ac44724359834e1e0436f86f106b20d840d782f313de18a4a4481b7125d27be6408c828c931bc41798305190a1bc435889ef0ee6206c32483050dbe) (ReplayFast.packedGroup 6 0x58446f44139de637446e783a10252048c60890451f4a28c45ff841323ed304677983b307420ea4090812321c63e92607c87b1229302e2a08a009813055c0aa89d4980f0ecc1d489eb8c520abc159862713d530160f687a48117461c045854123ad300e1e6912c8b8f084c2e387fa965f0ecc1d0820b165d1c860e3872097ff0dc41b78dcf1ba219d21cbcd071d2e2bd472b400f801e002c39a909b072d23fe0e188fe8e63036c16587310c650ab615082ac97fb1e9484d8bfb843a4c025fbc08d08ee2c7a5f8c7550f52545a5edcaa70b250e5e09a8396816f09f405b937c978f0f0c9f74b9197a61c1c2d848198c522062594c47b26f928469be841f922e107a411d00104263d523fecef31cea1ff481948198c4a305a3d8c1c725f91e8e21f83f68e130aac29c82728dd707d477240c5818a3c42371c2030dd6085c00090d48cdf384c89a8e548ccf0da43d142db85b6208a14bc4ad103643a49cf82972605199616a825d12c51736359863f25710b46304851881ff2604360897c81134e4c01680fe8037074c022808900360b440c944f981c20d2426381471312483427a440387ce23b43d8840288b717cc35f8632883b038c5fe893e86830ce460242bf8dca24fa0dac66725f60a120cfc11705e1038e3058c9b0c0e18d407181b5033e321a0dac60d18f2038c5c882bf0c16326c13786091952181c65b8155195a1d7c3b2870921d21ed420e843b19421234361866481c7182c64d81b517ee181c65b8455194212342218c9d0be2301c07141b58c6a18dc3068c790c16326c2f881b50682321c19d8365115a0af45f843418c16326c0da860d18f2182465482bb0dc506d60708443193a0f9c3038cb708aa328424686370c1232a43068c790be2176c31287650e121ed440c866f07fe2f1c1a0845b18e206d44118caf0a82306a1a0c6350c1a31e43038cb706760d046438c7b17fe2ca222dc6350c1232a43038cb708b6321c5ff850b0ccd116e18382f717f6311a0cfcc0318e2183463c826f0c1232a465b85fd17220afc456875f0eca1c2487487b51032067c20e843b1942123420285cd0a1619a220ecb910bfa0fe45088c9d08b6188c1f380db0fb6107451284d709f20f2423184b9a36a12e20cfd0e90c1a31e415f826f0bae2f6c0ab8caf194210ec64e862305ca06ac1bd819f0a71301e06c80dd1722110c64e4c0386720b6449f85d70c12300c60d8c05848a0d92601cca90a8232d429b8cae97ff0b7c22a893719421b0c65b4283850620025fec6ef19692fee0f08c7a97e3306c12d8b5097df2a9c2c54bc38c122f0a5f6c47109452fa698a809297cb01741c84be3857e4e6a5f0d0a727352f6e31081a5035506d631481b5056d2f4e2d881b50b6d2f2634e85c122da10fc37d4bc58a0214e41b880329783457410b83d324492efe33d83bd0b860824a01858f2826145c8e1840724e52706020855103f627020f5c203042633fc2a88005000207ac84c880a96c31c643aa949696b32d845ac48238352208a5decbbd1c810cb6343832c977b04848e48bbd1c7a391ca598e26977b028c3438bbd081e0ef471384a508e20514722813d15990cb687e8aa906592ef63438e3d007e2ef42078e3b0942472c22994291c712ef634383bd04162e5c9d793a71c912eee2b99274977311d42524bb7851a52fc5794bb5807a07e45d84bb38a0e36825d8c3c710ad2ebe6658ccd0d8232225d6c3930a622ce25d5cb6b16d21b0459a4ba9878e51fa429c85323a12e9e8ce83e28bcb0fe42f24ba5842643625d1c62b0c520e225d0c20326e12e7e3d381f10ae52e766698cd50d82323a5cbc5bf25652de6150829d02952dce35f848d165115de2bb858507752d865b08c3d0d6630ea5b0c6bb0d6e31a25accc6d187e1b046354b558d0e0cb25a9d4d701992d260fd8950965f2b8c2c7456b8aa207ec2b54b13aa4a364a57cc39512952bd6571820d17ad2bce106891295db115404346778cda19dc5184ae38ce61a0c5184ae18076494a56fc1f922b52b6627192d28c83144492b44f98bf6190427c85d095a72e1c8d585ee95830f1c04c928511211db61b4876c957f11f408d47758a9e0f1c0fe821d102600140008775246d2aee2a790969573080c90d87df0fd2426c38f90b900024dba3bcd1470e521fbc2a9821d07a61de42ce4ab7825a11dc54b8dd702952ad625c82110d1616da559d245250a1fea556c1c714992aae0e38ae095530ed48ef920e94d715cc3d344ef89de380a1c6c03b07191e2e109878a871b458c978405f80be14cc1c64a49a1de0f7251cc3c7181e0f8204bc0971bb91c8602592f10e4242e250bc05b07264292507c5590b7e501a4c6d147131a54e24f7c4e507c9276e0fa89db2335279e33985ee93c70f642de90dc93774c84866432784de0c9c85387bc92af1244332493f85b2098a499c33d221d208e1a2923a8f7b17fc14245cf87ce100a2e6c5cd0b9e1002077c4b5066a459c9cf87bd104503a607780e891db036c07b46658bfa22b43b287090f6a206420085cf0cc9194632889030b1d205e14680d08bd70f1c1e28eac84f30e7413c8129024636ec9068d728bcb141c086439d806a34a401a8d5b0bd60e7401a85e51b3a4dd46c28209008e00ec2f2943d283206eca8345eb823e0d621cec11f006a205c67b411f873a047a117c1f92955)))) (q (q (ReplayFast.packedGroup 6 0x16ea61dcc3b13f930960dc8c070c760ecc1d091410b220b740eb82ab049209b430585d52282149406283a10b92471c3559209184a3164442845511f627e262cc01d005e03cc5a94c2584da182c0ec801d005e01fc5a94c078c760db46038581184a15042a18a7114da27f4169844b1332287415e85ff072a10fc22b80631466100c4494c25925214fc48c893508960074017845716a5301e31d848f037200c400e8bd7032e301c61289290a7e24d43128ae2984b15042a18a6d05a624dc4cc82d902ea276411c8fba980f25442a089048c7715f431d8c43181215f431d8c430af206e41b8801d005e0db42e48c070a3e4f442f886170c2a30946288c57872a315603d80d0984b1494062836d127224d448a891d0d661afc318893d124a309419e86ab09820e5403d892100c6100c43e4c518a862822603c5170afa149431d8c43186615e4062837106de301c8e390fb18a22454623854318a707844e14c51a7aa06e41668962989f3fdc618c1f51dcd301e31d857d27aa310c2bc81b9018a16a461882f3180d30c648a8543152a30c454c4c07805600940178c0700f118ee31d8aa70af203146278c5110ea21c4359886c98a303146258c4c989f062c28b85790afa0dc41b790fb0cca0c5a625c36d00fa0e5231dc1b903b2312c55385790a4a031431d8c4f00fa282450686c10cca272a627c0c510e221b43608665109918ee1d983a90c7616ea626ca09141a1acc5094c4b83721722624c36d1b6614ac6e64c4781fe259a622c36d200214ac7fb4915922a24e2604cc09106d310e1b88031003a164c620c6090a3d30fe1ca8c3d88ae020261dc53f141130e61b683710a6a36cc6e6852b14ed30de018801d17b530d60f0897c984f2a1c53b8bdd8a8624c2326c3a106e20dbc9ea851f0c992be61d983a1126e098c30485888bb70a6c2ed8262837303141d983a903722be46e685bf25e52be61b68db30c4e189415a862907620ea4017852b14f62a0c35986bb0d1a29fc4ee8dc105f20c2c5ee8a848373082c06283b307420dc41b68af9091e16fc57185350b2206e428f8609186a0974616836d184e30dc2958fc720522c1c7a54c37a0763d547e88b0783f22c1a616cc2d14fd30d610583b307422be42478ae30b220dc428f860906da16fc29a8c27186607e47e48fc71fa2297c7954c3392ba25542a18904984f0db47508ee71de2347c8d141b984160ecc1d08af9091e2b8c2c885bf0062007460f859303260a241b683710a6a06e46134c318d6e279248ac9150d8224d2616ca7b0d8227720dcc36d06e214d40dc8a7f18572a542a1893883730db41b88535018a30ac50481b913ca1b0c35b8a5915324cb422988f902aa227a615c0c50d8206e44ee8543122906e62478031004a07541308357037230a68f89152984f0db41ca8c259232308e5048c218a86280260fc0c506da0744553825d183b0e5460dc9cb14121b045064af9961a2cba47dc4e909d640d23feca8b150e1b044f046eb94aa2a2c35f8a868827192c54886bb150d0e5e54886b71515031606288fb06da104c3fe903c818b23ec0628e250dd6058c78440c59836086c60f85cb11f6472c247803f15f21bac0628c1d17ae0e5c57181671bf5307601f8c1c983f23ec60d821b007e1bac06283b30742307c2c6858f0a0e0ddc3c887132206341c6828ae2983f23ec60d821b15f21bac88b8e969837307c60d8a04983f306c1b688fb15f21bac1b88c1f0b7e14d4500852b20f2058c74c4c1fa0ee058c74b4af9818a2be460d894a95f307f457c4c1b86da23ec1ca4c11827a478a57ccef30a163bcc47d8e25007603141b683770f221c4c57c86eb11f638940268ef30076158c0628031274a01a4524c1bb27391bae1b68eff20661bac89a90628dd70db447d90331dfe39fc6f18de1018a0ecc1d08a4904362b8c2c885070dd529261b68a4891f70db447d8eff2066304410d8c1b23963f7260dc36d11f63bfc608821b206600fc6f18de11836418c57a8c1d8a0e4fa260dc36d11f63bfc608821b0ff240ca608c36d11f63bfc8198f631822418ca59905898230db447d8a499dfe40cc1d483a11bc20dc41d98de30056292488c905f1ec6298c82c4a4986da3bfc819803f018a0ecc1d08591172e141c8328d9320b1266e1e681ea91f7266c1e08035149235246088f1127721e9c3d288fb0e6e426c76190911d5d304601794f2949300bca79899b14924f041e080351c0a23ec8068fb69493266c1e08035003a00bc6e88413020223ec7d294f3208a139c233929f007a3f4c40b83f91491266e784903d007e3db48f28fb31bf237ec47dc01d005e040409582ef239e28c21a0c2d5068103164cd88fb1e220db477f8c11003a00bc0628f0927722d4c3d480f302021c449258e24818b0fe44cd88fb1e220db477f8d491a8e3c2427393b908221e9c51887c705de3b0c062928e91f704c41b8836f133635246a3867507620e8447d499b982207c41d883a106e20dbc1b68c1b1bc2378c7b19059078e307482f86751142135c4cd4c1d86da306c7b1905903e230443db931c9837304460d820b0fcd306e10d81f118224c7438c87551836307410693451e71307610d8c1b03e2304498e87190eaa525c7bd4c1b83e230448c6931c9823104c77981f101260db481987170f4e1fec81e4c098a8621b25ffcc0911d6) (ReplayFast.packedGroup 6 0x112c50648c7803a00bc5a9460386e2180a455c0bb06e20b44018801d05a60664545825384a631b23f2c031003a1f9461b88a785a6066a3f2c56d12c202ec62f46038c1214822b6c877017600c400e86070d12193c1888313114e22cc0cd88ab0ada317c4a8456d86220c4c018801d0c0e22cc0cd856d18be250a2b6c311062600c400e86071166066c15d8603118e317c4ac8945228224145ac8fcb050a15443af856d0ee61f9495d90c725bd231e02a8fcf02f62562459c3710a3122ae30380bb0d12192c43b831312ca00c400e8a9100aa45042c99522914f23ec0624877849a02ec06288af190e21dc46188a70d861af446388c90c0e192c34448a790ee230c45382d31155229e45c801d005e09fc065887708aa230a43bc24d115e031436086c50d76231c45c88c90da2229c0aa887708a622ca643c24d115e03141b8836f190e325c46186bb119222fc3138c8e992f09344578c8706e20dbc31288bf191f123c33a4c87818a0ec41d084a3118e12943608447118532065438a910d662a2a39fc6b9150d06460c8873f1ffd317ea918c5e98730ecc1d48909867253aa184c3390449093605d890900aa0934184830719020c1c181805504ba4f54a91883a861302ec4848055187200c400e830904ae097463a81972a4632164ae8c83920a15144a843098176242402a8c39049a03141848c81832220ea184c30106120074017886d10e21acc43a8c7d81960b5c4b14c7b898e262263cc01d005e032c22480d2987330e4183893f0c1600bc00e82d301a530e649f860905b224dc16980bb006200740cd8c3918f2548c02a4c79951629a4018801d0336159c62fceef03f23f3a61cc24d107514de1b8836d0a6d244660488629213093443446378c1224fa126c0bb18720c1c18582f70606242448882d506ca09342e58636922302ec63a93d51222172c62f491180aa3ffc7e781c112612426130825b049631d49ea8c5f1f9e2d64482891103c2242262fc95914d2159c5454c39817600740178c3918be098412d8c75179a0b4c49f860b01a52f365e68a6898eb0dc4018801d0a3a1464147819298bf30e462f8c6d18e20d9412686378c6e0e944bc4c7186e20db414f82d50a72309a636c0bb0b95317e16982d9126e0c7419b8364987302ec12a802f06120c0400e8c3911ee2a2c06580c508aa42bc543833d0d662a4261cc02f0612095418080c5003a032c069844f215e0cf4612cc25187229843598a5c98731ae435f8a9c984b2a5454c86b514b1303e00e802f01a1301e1b8836d0b4a336a5acd52102ea05dc4cc4af995f22a7435e8a5c95f31b0c35b8a6095eb1b0c3628a94837306e454a86c514b9282e1d983a106e2163c2c4820d188124b654c86b71529208e1a49086880703140dc86c10d6e4cb454c43a59046087410a8f3a84931afc4ea41b98d821b0c52c40e38cb24df457a40bb837202ec1d280e3080616042bc82490c5d24ae500887b123118be1b88031003a0db453d8a6d12ba14d443d85a5126a065c4be817704663eea124c3a50806123c05d81b90c5e1514124862715c514de2d18534849315e42c0848f018a24ac35d863b0a6e24b412491c70b91092616a8031003a0c140cd824892570dc41b68a8310f624f231dc37106da303c4ee462f8af2123c53285378c522b8a201c0e3074a02ec0dc80c506e20db429b84030a6a14e42d1862f0c76151453886b314e918ee155829f018a2a5454c86b706ca2792317c3a506da0dc40dc80bb01c6100c29a85a30a72031431d8a9515321adc31789e48c770db41b881b901760e940718537080614d42d2857d0a72168c062862f188e2d641198ff90c76135c1b68ff707ca1c263d28793094e3cea31dcc8d173a2a7436189ec8c5f0aac5054403818a0db453d8a7f0c6218bc35f8a01149e114c1ca84450872225c0318a21080628da29bc0e3074a02ec0dc80c50a6e29ec6168a7f125a1acc16a8963150514de1b8836d0a6a0dc41b6887b0b4624d449c86b31279038e1d281b9018a0dc41b6863b0a6a21ec29c85370b46220c14f82ab126e098c07183650c9b27a44f686b5139611444ea40e385a600740188199018a19340718a71130208dc7dd8179134d038e06286c30d6e298422880e28c9b24e435b893c8c7718941d2848f15c602ec53f83a50c7627744ce88628c770b4c062801d005e1b0c4958a4e8c6f0ecc1b883a906da1c221d2c0bb03720dc41b68a7710f614e414f82ab15f22f3431d836513c102ee1d286370c9a30941d28c070c6e19345ee8525037229a454389e105aa02ec5868ae2817703141d983a10752163c54581890d664f440eb8a91055606a405d4c0787660ea49798c3897bb2f74543464d95f20b644f04637874a031462f862505a6176c57c8c070c6e19346308a690b0e2a2c50286c308a22952630c5411261317e1d2863b184b14fc543463b8c762a1a603c2dd15f118ee1a580c506de18b435d87fd14d22a442c386270c964f14586937c874b0314018801d091e18ec60383a518be2f5c0cd88950c2631846348c250a7e1aec53a8c6b8c4e192c5184c258c76301c62f8bd7112a3092634c9e50a7e2762630c63b18be2f5c1d28031003a0c140cd4c5f841a0e92612cc3b189621b23dec2bb0f790e960dc8c0703b218ec6128c3b00fa0e9262ec3b30752316633282d503aa)) (q (ReplayFast.packedGroup 6 0x2a9c304888308aa13e41cb8a231262226c53b843b21f617f41618621034628ec4df80db04e20c8c855875f115a06be169899e834b094c0dc8327034a06bc192845114250c961d983a906da4cb42288325110613e42da4325940a24644fe85a3181506be2288a130892175413641a5818a1b0c1b8836d15f225bc0d78325145e188c1a182d304da21ec4ca860b149e09bc15d8a19034a27e422b888f01b64daa1a1c0c502f2100c57c432784a606e406286c3064e2be40bc896f11d60d0c201c403149613e616884f88807249429b8541149d0d0e19280c50d860dc41b682d304da21ec4ca860b149e09bc15d8a190c4206944fc84570c06223a193c25303720dc41b6840308a20d0c0f884f9088e176c169887b08aa19d44b588e31402262c4428621034a0aec0bd80d9064d19d650e897311de29944cc8893064a18840d2826f0576180e65680d9214d176e1298403068607c40dc84f908a211542ed8a13123214dc60545db91de055444944f9954e310a201c1b911ea11540aa889a8687094c0dc84511296126442842d18afa0b42187c37106da24aa0dcc0c50d820d2c46187fd037222ac18788f9080613e44e1865513120d0c1a384c10d52311c51f85a301ba30b40d285db12ba126443645db86961ff436082fb13460aec193886d02ea23c448a44f9818a1b0406285db09f203141a587fd10da093c2e444f9869613e43fe45db91560d2c3fe85a909f3311c436849903c2257224cc259014d100e06287fd06e20db43108623185a28fc2d1853d09820aac356430f818a22ac0dc834b0ffa0d2420184c7194e16a46168c47034a0d2426380c50d8231ec4e18271080616a4637836d035e329c6628a3f061e13e406286c1144e17f40d28271113e0b1406d86ff0936289424284f4861f030c064889f1716268c06d8be084a7048400e802f061e094c1698f1a84a7094c1874449869225c2187c121018a0d2c00e802f01a6033416981b908a6306a129c0c50d8206e4224815b113d093657c89ed13d21ad44ea40ff84a6278205dc0bb05a602ec07f8121003a00bc78d80d28493176c635417995161b0c52a40bb81fe093405d80c509320c3c0bc87fd152a0154124888914da159c4ae88f710d909263e581b882f3126407f8249061e270c0bc802f02420ec408e80c50c061b4447c81091ae631ac30987ca861f0c3c24c80c50d8205e407f8121049a02ec3fe81b90a6e30b429f8a71111231e224cc179005e03fc09083b10492047412680bb018a0dc44f284990ffa27a402a85370cbe1afc61689d51102237c1a484c70d56175428c8c68893309344f2830f81fe048400e802f061e229a0bcc24d018a19d44f289ed0d6627a443b8179049a19d443b89e5018a27b435989e90a4203fc090801d005e126243bc0c5049a19d44f289ed0d660c3c4f44675818a22ac43b86bb1522123c47e837106de19d499a862914ea14fc54148fd861e05e243bc0c51156093429080ff017621dc3e5c12118f1092607f8121049a02ec062801d005e092429088fd0f9622aa47ec0c5049a092429080ff024202ec00e802f13ca27b435989e90f97193c17e932f01a5148629087ca84930934062837106de43ec47e89070372279412489e8920f03fc090801d005e0bf430880d291fb03fc090811b211522064d7812107620e840848f9d094a053c2248880918f1544028925a82370ec4017811d18f6046a455c92d0d821aec54e430f81760934062830f051a22ac62f86bb129122ae13b861318d60c3c1468c5f12c9229e069840f02f11a26313864b091e28c20bcc0ff0242007401780d30c22093405d80c50d1231e4325852102f2275243bc30f051a21da301c121003a00bc2908a590c4e192c301848f1462184430980d291130dc453942d186e20b4243bcc5f12b91f9652a86038d8a2a1a2b6c545124914862908a610d762962290c6c50d7a2a62129ca910d7a29520bcc6b913d903fe07f813110ed03fe43b824d0062007407f817913d20c4418982530336273c4f04253849a05e44f480bb0626317c4a44179849a02ec06281790a3a2764444865f00aa27820bcc179018a02ec32d824d0ffa279435989ed0a6e27742a189150ada172a0bcc0bb06e20b4405d817905a600c400e8d3d1246066a0bcc24d13c103fe43b80bb018a05e407f852104a6081c1a990f48a4303fc06280bb0d82196c12687fd0a4243d412c886c8a430d4c0624253818a1b0c1298a550827114450242538176180c06286c300aa197c7e582531112292c49480bb003a009447b84550386020473640ff818a02ec07f84130c06148402a865f1f9614345a4452198be2562209c0c50d82196c12680bb0ffa257402a865f03f63f2a07fc0bb0062007407f8c751a7903fe018801d01fe2a9c45340ff818a1b0432d824d01761ff44ae892d00aa241c2b380ff14da08d460f90f482f321dc05d80c5006200740bc852106220c4c3f288ab0336183c4e784130d1122ae05d831318be2564478883a8fcb148443b80bb062600c41888179003a064c48f8c5f190914860bc85208adb0db40e88c1c8a43031454a86bb153a093457a8a5d09ea131c47e81551836114c451430d8c2e14820bcc8770ada1f9418688ab02f209b430588c708ae28320bcc9a70176180c538893902f23f2c4a180c508aa13a452e4943918e) (q (ReplayFast.packedGroup 6 0x12b4905815d10920bdc41643478b324afa193c0dd064e037443a86db065e21441a1c36d06850cbe018801d004a00bc197434380fe0e52197c84d10b6058441443278dba21d2192c17906de0db4076842f09e250b20bcc17901ba27a2179d415003a009461e808485d312bc52342d986460d5216bc3711881003e091800e852f1ad414b42c185ae2f3a15fc26110f10af631385e88573016c8aa4285807e0dda03bc6b500ed09fe1eb8bac84df13b449d422d848e08b212bc39d1619094e30382be80bf0f5c02f4227867a51ba06ec65b01b902b609180ac83af52e434f40d5879a03520dcc5fd08d506be23993ce82ef0e8c673414f878a54aa08dc4ff26f104261b8836d10f5038e43880dd81ba031408480e30dd6046c130814e823700c408d801d01ba031408480e30dd630943328963059a064c14f833d204606bc2d18177126a25744be89a314b208cc0ba84eb1f7d06be062810901c6309437580dd067a258c14f9023023619941b8836d245e14f40eb81778d7e24942a18a4e829f00c400e8025005e21b435f885a82370374062810901c63094375801d005e095c183830118f9038e0bb845301ba038c08d81af114a06e417b814e8373038c06e811b035e22940dc826f044e271c1298339134a0752129c96503c2260a113c307029f053c46441d7938630d44ae41af81ba05dc0dc81d712c60b340d5c445181d046e0bb81b901ba0074012836d044e09fc3328985023606ac18382f7025e06bc129427f83720374071826f01c6029c43a422783720374071822712020cec4d6826f84c221d2129c8d111aa078446d422781ba06e40bb81d712c626744e4883283af199400e802506da26120dcc17701ba038c54881b9133e0c0c45f84531136053c47a84c719ad06e60bb81b908a6226a0dcc1d702ee03140718a91087228ec1138627017608c41ce80dd165e17cc30e837101b62f8c3af876521d21ed42228a2307ce1f6c20084a90cba178c0dc85d50a3229a2113c0dd01c60424548833d18e20d920ebc109150d05de502810901ba03140bb8665189905de0848177123214dc61141af898e13d20d5c963053e0cf48114177821231340624109821211440bb417b96b224a4486817b120905de06e80e3083a037408482d90ca605dc0d580a310a106ae00e802515d905de12d8850821304245028457089604240d7827f181d042606e80e3003a00bc084827f02ee10740d0c457224905de16c89630cca09844288261003a00941b68c3e8213037416c84f901c606ac0bb810901c606820d5c66503430b4c4d5417785a62432038c2f300e104260dd80dd018a0ec41d08031003a0094017896304ae09845eb819710b62114430883b060605dc2b384a309d23faa06ec17901ba04240d0801d005e44944e540dd82f2279406281a1130e17fc16086bf13aa037460d843909ea27442428445139a22b40d2ca250f6a1d9206ec179018a279435f89d50342261c2ff80e313da12a426084c713a2237c06e8c1b03561f6c0d241ab82f227941608766834b11144e641a185a605e406287fd01c627b40d086170a6e31a461641a18c4e09dc51887fd13ca14dc6168c6927a2062c2a189148213115c4e540e382f2031434581a5184a320407186b313ca094c06286b303ae042419b801d005e0d9417b91288213031435989a30c7e187c1d88371005e0db44e1832f03ae089c18388c3023a068449a82d510f631740ea836514f625f419d859911f204247ca82131e4d068615685ff057a0ae44be81a103560d9419d88f905d22d043bb41ab84de0a7416b889f27361d7c0d5828521550ae615e826f0672301c0ea8a7b05ae068c44f939b0ebe1dcc85582e9050b036c47c90d1147d089e06286b31386075c15689a3065e17fc137863f0c3e0dbc1b6895d064a25f419c8c0703aa29ec14f82b905aa0b5c1428227126a227c3af85950346206c34b90ab0952036c2178a3e864b03143598c5312b90a1615c82d5050a05d449a4253834a05e406280e30d6627943458c8106060b3406286b31186075c1b282ad0676018447c814f113d075e130886c80f30bcc03c40e382f227a406281a50d1632040eb825301c5075e1928a7f034a30aa071c17913d203140d2868b1902123c1d983b106de0b5412e81d70b960d94157833701c50c960d2817913d203143458c8106e20db429c825390e20aac14f8492849b151453841a5818a06942098a8b0d6a29520d2c01d005e069422b844b05a603420d2ca0d09f2069406286b5049a292c223832508aa111c607424d8c7e031435a861f017617ec129845708a2112c447843f05a62864517824d1329094e06286b504a627e422389f084a718fc06286b50c3e094c4fc4325803a00bc22a87e284a702ec2fd845505a610ec442898b13ea09361f381b984de144428493051735069634581790c9a03120bcc0c5069605e434586b7049a06e44554179834a03141a58c1b02f2069454a80c506961ff454e8537185a150c48a8c4b10e106960bc81a514ba06e62288a0c834b05e4506845702c2228a0bcc0c50d86094c0dc81a5064a2be40bc83470baa09b42014325834a094c0dc8447064a104c2288c07142610ec1a385d50c7a195422a826d123227c44fe888513ea26c450082c3034617f406d862307ce09c4191934c864b03141b8836f06da) (ReplayFast.packedGroup 6 0xd920cfc4411521031e14186fb0189030e0618a6105d22402061c0c311d612b447340c3896212d451740c186e20dbc2e64077844e27e406389cb140a030c03b8a090d8a031406086cf141a272c50482c70d8a00c400e8025005e057c0ac88b111c60d2422d880913520b644d88655033d03064e589f900ee282436280c5058e00c400e8025005e1bdc0af81611162221406082ff13160cbc4d891370f6501de4e580ed00ee284a076c48f0459030e502848f018e089c07680c3045b1b541a181788187089c0638a0501da272c4fc8a090d8a0314367822d059200c400e8025005e030a164c9cb13f20564471832508b108b64fc822d139503b64e589f914261af4062807714121bdc076822d82c22212076c9f9142600c400e8025005e03b44f880c38186057c45840ed858e1af4018801d004a00bc998815f0ffe22c440d815911c60bfc4d890b3241625ac2548d9e80ef1af406286e1141a01dc40f87cf0c7e424c4f88161089e221203bd3a100ee12a425688e301da27d2063c227018e08b4164833d0da642bc502848f18d61844303845e8593031c11389f91426281437480c50d72094c5044295814e038a116c0c701c6092c12a896b12960be40f089b0818f283406e80c70dba2812063ca0d01ba089c0638919052a08b45004295852a283406e830f142627e44fa84ad141a18fc06e86b114121bcc1648c0708b625ac3ff833329a50a565068a130c7e037435889f9052a28041878a090de60b24603845b12d61ffc199881b0d2601dc25480ed11c50c3e377825c852b283406e822d98a21bbc50240c7941a284c31f80dd0d62089c4fc81bb05aa281424786ef061e28242f980c7045a1ffc40d834700ee25ac33588e2845b47bc201898b110a039403040c7941217cc06e86b113ea12b4116882110061eec22d91ef08060a544c588852606031c4f8422d8c7e037435880e3068e0cd49af896b11c616541164227844e281219ac335096a4e7a113c43d1232176c50482c9044e1ac437886e70db6272c5068a13065217cc3198809135248444fe837906a9089e21e89190bb6282406e8a0d044e15144fe45db81c6123c1b8836f0c4a1bb406e8a0d0c0e17bc32789b10bb6093c12c896b03c2252a2edc0dd141a18942478ae30b9510f621e8a090dda450406e8a0c887b06ec187862d087a03745068227187510f60dd830f01c61ac437886e70db6272c5068a13058e17cc31f83290c661ffc40d93a10d220d1c2ca896b045a238c25a89f5087a05544424379844e283406e86f1139608dc4b58c071841089e071848f0dce183c0628c6b14261aec4ce89ca81c72144113845108a6038c1bc85db0c1e21822edc60910d2176c06280e306e217dc35d88c114d917de434848f01c631ac2fb8a7486f30dc400e802506da0e54040887b06f2218a301c9e518d227642a2863a8bef21a407185f586e223022edc22701c61b9c43445cd84ee184c2f7432f818647bc31985f7131d0a0e3f289e0844f182c11385cd10b9089e062822701c621a4370886c844f182c11382830189089e316822701c614843018c6b0d8a17d2141c5db044e0cbc06180c1109a1ac41638855108a4cc42fb82828c17038c303860b10da217406282270d8a2132305c67901c51826113884c8c07089c071852118d6123c52a45f5891e27822edc22700620074012802f109a20b40af885a8b9b089c42680e30d7a21a434488748893274425689ec85670acc49e44418e7e29521a1c60718d50c9e3088c6a84bb0dc41b684af0a69089e12e80e3064e089c43480e30c96189c0dd837106de123c2d185ef10c6181c604432790ea21a4071837111c20c9c1a1885d088221b412e854510c1110622888508687031407186b904a621b2193c0e30dd221a212ec837064e21a4071825d0dd21722193c83701c60dc41b6832710f61ba462e4327906e12bc61c832705aa038c3698364864f0ecc1b883a906da0974122844885e72a442cc8a768567176c25888cc81fb0acc153867681df17d43ab40e3864e20dc4348327282a00740128081010a114c22b80e301de1bdc29b891081df0c9c00e8025282a0204042844101fa115c229887101c61ac443486dd00c20d0c30182f307620ea426582c90c661ffc40087730f9e03bc3048991052e26aa077c3b10752132c5178a6101de23aca268107257617344db8117117118264ab8b730c1226cc17b88b68c1343a436b82971202271c46481172899180e193801d004a50540408085089a21522fcca6d0a8629922f4c9250a82292a2edc4a9095a03b4490453d9302301c53f430d926a14fc494418f831e0c3228cc03f242513fe2fc875689f30c1c26042f385e621b2260c3b30742163c63a44af876600740158025075200bc1b68bd3178a16c2179c32705e50c361b8830c8927189431386f488d72a1c51d8731113511565438a770a7e29a2193c32710d1112643d85b4864f0c9c438441d85424d72076c36f06da03b4217441386e217c42f985fb0a3229b2201c2cb0c65100616582c513c90d0e2ff85f313450c9e4288343064e0cbc428834310520db41ca806301ba1ac4376843910da21641cbc5f30e610c9e42880dd0de21bbc16a83270c7e1ac41b8836d10f6123c018801d004a00bc1a1886310da216c41482cb08b61ffc40d8077068e20cc420866b10b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c197830c80f307c401280bb07660ec41d08371049e06ec14c82f30592163c9888259188a0c9c3788a5900f2147c30a861724e603744d181751f9501e61d983a103e2163c01280bb0dba4c4462480788593093c0dd82c917b90bce2a1824e8597009433e80ba849f07c403b802501761ac4071837106da0a6415f848f065e0b242de8395127224d4624807b0be621f420182cb100244843e7824f0a3e185c9cd890c849f158c012824f01750afe01280bb07660e8433e858e853307c414bc07701c6312c63a424f8d620dbc9be863d0cc5093649a897d046e2792124c03702f304a4608415f85e625e20aec01d005e253208bc02501761a6425740ed961a0096071802501da01f403b40ed864a01da061c247293500ae9388382804b030c0768077004a11445e64025805600940bc80ed0926030c1b8836d0dfa1be431a80ff0a7214d41538699146103fe5348c6114ed03b6012815f01da03fc0ae8161115d03fe015802502f203fc37680ed02be03cc19940ed80560ecc1d8802501fe03b4247862502f201dc31a8a310cb21bb41d4843f0996057c5ff81170289057e015802502f203fc37680ed01861ac403b8457087e112c451888f114a224c44588870bfa123414b863f101e142c33040ff8186038c1b68077065e0e5403d815f004a030c3018077065e03fc012802b02f21bdc29b80c302c217a452740ff80ee038c1b6839500f60cbc06180ff02bf227c449854510f903fe03b802b065e030c07f8939049a2a5207fc077088a0cbc06180ff143a289c2a2891c81ff0094200807706da0e54031802b02f21b6c21c80c30d6203fc5368a99147e23b431f80e30e5e1f3c21a849912b903fe03b832f0872030c07f89210a8a28ca07fc07706da0e542fe802b004a05e403186b10e61030e061807706e2147c30b861501c6007401780c986da315a061c0ff019201dc015802502f2030c071801d005e1bf42298c4b1abe130207fc0e3005600940bc8259014d0376513848d1529032603b80c3003a00bc22b80cd00560ecc1d88025019203b431281790c6a123c518865900ee00c400e80e318960b4417d8192819300ac01281790c6a282c45940c386e2438430a802b004a05e40718031003a0dbc03b8c4b088a112c37b86fd21f615f40c980c900560c6c012c371006203fc14c8077065e0c3c14c824901ba01dc36e82bf01fe0fe41d883a90866132c01281212502030c78180c301fe0c1c207815e81870a6412480dd0dde01dc19780ff08661b7415f80c2804b092406e82990dde01dc07f8433057e0cbc36e80250187030c12782bf0762092406e82990dba0ea403b80ff06da10cc26583710a720ac44744025857e0ec401583a1094600940afc36d0492037414c807701c60afc1d886dd075203fc21984cb04c2416c8338f6f272a4062012c2bf0492037414c86ef00ee0cbc018801d004a00bc0af849111860c842a288a8860f0db412480dd05321bbc03b839500c603fc219844d0d620afc2738a59145e0e5c447429980ee0c4406380ff053200ac18383b307420dc42c790e0853303fc03b844d0056007401783130c2a032c1d9837106020a3414c431380ee031c188c44b01fd092607f802b04922a542258076849300ac07f807704920cbc49c824d065e0dc4018830fa1c215f430a939d0a3d0afe07f844500ed0ace63a80c6852b05cc27f4255835216d2124c02b151506ae07183b30742098412a858e81ff01dc071836d01fe05ee03d839480e318941d983b104ee183403840ff803a00bc51a40c786e20db422a887b179903160b088968057038c00e802f06da01dc01581ab01fe031c062852108960e541698c54818f03fc0d5817b2972031c03b80e306e20dbc189867d13fe0a94153839d1b3a08c4124822500fa07dc4a0417b818e06ac03b83b106e20d9c018801d06de0ea4247832f05920c4c1888d3d0cfa19fc4ff817b14fa36446c58d8d1b0e118c537424f82be0acc0cfc5f90a8a150453d415f949615b452c40ff8616031e0d5802b01fe067c0af80c706c20a520afc19f0dca03fc0d5824f14aa057c4f0424f81fe22fa0cfc0ff035600ac03b801d005e03140cf844b08ae033207fc0ff0056038c1d4836d091e0afc30386e1061e098c2e285cb053e093c40242bf835600ac07182bf018a267429042bf891e0dc41b782bf13fd0cce45c888f02b6275215fc1ab005601dc2e985f5057e19fc1d881ab075229f415782b50c5600ac01782fd023a051c0618b98857f0ec41d48a7d055e0ad4315832f006200741b681990296030c6f58ddb2876363207fc67d066601dc07f801d035600ac071802f018a148415f853a866701dc00e80e3005e0db41ca844b00f6033207fc1ab00560ccc33e80c504a603fa199c1ab0056067c33e80c4865f312c07141ab805e06ac03b8453003a111406641ab862206aa193c9e5047224d20d5c07708a606aa192c36d07290c3e31286071461092605480e2818300d46c2402b8c4e192c060807701c60074017836d072a312c03d824900560c9c068402b803a00ac012802f06da0a9c2478bc5184d092630386cd04910bfe1d883a90d36132a174c37106de27fa16cc5ff0f7a4bec331425981c6096412f85c318e901e60158025005e01e49ea42c98c1e17d2141c217007e4712116c051040626e2113c2a3055e) (ReplayFast.packedGroup 6 0x10485843018ab23a9c1808ded0f4a3c2ca8b80d509d63c42180c0511bda07b41ec8f0a85ff0f6497982fba1760a52179ce9d00a237b40f683d91d9d06de0e881b6835b00f428881ad06ed0b5e2df82d685d3081ca7442d7841619cc95942d187b2301200ec01d0aed03ae00e80ea81d3007407440df803a037a165c01d23b90b2600e84c4858f007438142c5803a481a161c01d255d0afe00e8ca2856700742af42b1803a42da14cc01d0b410a5e00e9088852b00741dd4033803a00ca12ec05127110966022939d0046485a030c2b100c24dfa0d8c687036106dea5d850723ae04840db424d88fa487211bc20b03a206de02194fe83632eec0f888f2835b1e4438f81f9263906ae95487a703431c5c3a789da833f414c2059542833b14448f3418f8ab20f043fd91e70f4a141c8c081ec82f714042dd40d58ab216f406a41758f4e057e3a78ddc82bb0fd49be4117807223fa034c01d009a1e943d481ed022e1c441d583d90b56192c03481bb04ca1b4c2f14117809a426c3c9931b28c2487a08ac4712531042657980e3273903fe10e92ee812f08540df81f3012d03f60cb819502de18642f740ed8aa60854a39913881c706b438340dd88d204fc25e87d10fb21cdc39581150012463a03ac07502b205540a88b8881b7185488240c98d6e1aec5c040c7895204f468840c580a20f348b5800323c9030e9428b7681770ef46d14079a256053a03bc01d036206dc019402b878200ac3fd4071a87e2dba018d2e70e0e305a017c123230a2f9a012c123140d007600e8031004a02ec03b807900e20cbc370844b005e0b449c082d6805f00bc0618a710c0228aa061c02f0bfa17ec50e4071805e17c403c862500ee009405d8b0d146201c453488b30cda112c54585fd144501c6017807900ee18042258a22805f01e401280bb018600bc37286e113c100be03c8077004a02ec00e802f018a031c36c844b00e20342063c0c313d2031c03c862500ee009405d83b107420dc41b7836d0896114431a843f093a27344ea86f913a20f9c24690fb0c460ffc8158dbb1b7226bc3d78a310c8a1fcc08b85290a6a2772063c07900ee009405d83b107420ea422886ef0daa27544f4844b087e12744e684490996123481f40c580f2115c03b40c380ee030c16182c5065e01e403b845710f9030e03c8077004a02ec07180c50d9a1b84063825d095e03240618dca8193031401280bb00f2189417440c381fe057c03e80c2818f01e430382cb1165031603c8625004a02ec1d983b1018a09dc3068a31018e1b5432c807900ee115c225801d005e0bec06640c7818a09dc03c86250c1a28c431e834b00ee009405d837106de114421f86f905fe045c87d807700f2112c228843f018e188c1b8836d0a6a0ec41d0849d004a032482190311b92412420b841909ba293c4db852f0a520672064c07700f2112c228843f018e188c1b8836d0a6a0ec41d0849d08ae009453b852b0a4e14b46d7902d205613744db888f14320c8c06d90b4818f0dc41b6853507620e8424e8025148628545178a37091a40ac2959042818b01dc03c801d005e068203cc077018a03740648025017603f437a843906da01e41d083b3018e1624076862915aa1a6451885f108a60e5403186b108d503f603c80c7004a02ec1b8836d0b7a14d2062c07901ba032401280bb0dfa14dc37b4079819201e403b80e306da277407e8a4f072a01ec06240fd80f229ec06489dd058e009405d86b101ba29fc2f98077087228dc31988010936173c2228a2081bb0b2c06340c9818e009405d836d01921ba407e80dd02121c1c5e640dd804a02ec06486e900f229da064c0c700ee009405d80e307660e840d580c90dba163c2c480dd0532309a06ec0c907420ecc063802501761b742c4815d021213e412c40c980ee038c1b6817b018e01e401280bb0d620dc41b680dd02ba16f43788535019229ec53f88971442293c2f984030e5a10120aec3b307420c042c740dd981e0326063807900ee009405d86b106e20db41ca8063088a10cc37985bd0a6a29ec53f8897072e28da063c07701c60dc400e802f06da0e5403d8175018e063c87080d0818f0dbc063848f019218a401280bb06e227fc03c80c700ee0cbc012836d019202ec1b885350b8203740ae819f046e14f20cfc24d00f2031c03b832f004a0db406480bb06e214d42e080dd0b2a14dc60386b10826067c41088030c660b1c301419f804a02ec358819f1306259c194929a833f009405d86b1033e18fc95f424d80f2031c03b832f004a0db406480bb06e214d42e080dd180e09320aec17500ee038c1b6839500f605720bac0c7019201dc1b68079065e009405d83710a6a170406e8175052e320c3174175804a07dc02a40dd804a0db47fb8ff907821c241f040c9818e032403c80e309322552064c077065e00c400e81f1052e05d2063c0c705660cbc03b40c786da01dc1ca80c700ee038c03e802501761ac45e6851d150e0a544cf40c7831e031a03cc2bf004a032402a807901ba2f7428e818912b10afe06e80790a4a01dc15f832f0afa30ca15fc0dd00ee038c15f8bdd04a20a6603e911a84b301dc00e802f049f034c22680ca8193037403b856306e243840178889003a03240714237927208dc4f4419f927a08dc4f6407980f203720bac197004a317a06ec52500ee)) (q (ReplayFast.packedGroup 6 0xf6416392f3004e284215ac12500a237b415a93951dbd0ad605380f7077a00d4034847107b20b1c165884f056a0b1c01383d908e215641de81390a2a54dc2768433220e245a092c0f7077a00d403483c1024a08248be91831646141c28b85150ce2343c7508eaf26fa448c9ab84eb0f4e1e949f187890f2600041b9838107f2550a092c06901ee011c092815106f63aa40538e9b028a04dc566948f072907163438131041a0a3418e831f066e0bc20a8c477025a2a5c070cdd702960384a0e4125858e009c00f8029014e049209cc20d29ed049643285bd1d5e13ac276885a81ef04e407b8051024a04e407b805102222b046f692a31d8204cc5af8f14827303dc02883c106d60c046f681511a5e34cc7868f0b0ff62acc95a802b20a61e9c3d58133027204ec09a82110a4a14bc20a87c3076a1a2c34e8f1109d645941f5841b0f721efc3ce87710c86117a0a8c0f700a20c046f683c106d6044493e8ac10f4e1e94099909b0f26428499e84a7042210540e281511e263af48b280b108c2370a0a8c525078249f43d587c30f4e21fc3e3813309ce0dac1cb83b50d160c9c8b2815108c22d5c761432796be3afa0e2c0f700a22b0409981111bda0714193430181ee01441a183011dba37b478580d51e2220449ab4301868603dc02885bf06010d0e2ac80f700a201a41e0836b022249f45608ded0f4e1e9409981390f12426c3c9933d094e0c3c294880d04ba0c9c2df820903da0f648c08d370a0e0db477643279d662d7c76f41c5a72a03de1e080f71d4e4ee4a008ea0824b4a8c7874113824a508c2338113068503de70783c100d23a9c93e87a706d603dc755855124d247ac74d40f7878201a4753927d0f4e1f1c2738045020203dc74f820903a20d3c7538e9b28460fe440b802d273903de7538ea102020f0493e87a70f120c9c2b1836b04ba1eb43a187ab0eba1f1c2738d091a1a0d3c74d81252846119c93483fb092e15540e280f6869f507403440f78ba21fcc399880f0cc60d4c58b816501b203da19ac20d095d0c9e28783fd06e507160e2834f04850c461de85bd064d0c1e00c934085e715741d442d18ab6515a0d8c553284d01a603481b105e63b443fd87a50f26426c3d587c30f4e21fc3e382d1060e3b3c1ec8e9d00a22acc95a8be720a6129c09982111d62105429283b508fa1334345869d09ae3b540a884ed1d99054632f86c70d9214fc0a883110ad10bce03481b105a20bcc1838ece85e701a40d882f31d9a0ef41658eb11d3a2f9c209909b08323b52183c0690362138418383e4861b2f1c942933885e70b440d880690ab20f0493e87a51d3a0bcc2df93951d890c1e3d2909b29de3a7203bc0771789090ea2a824285a306c40348ed32546014474e425d88ca0c320d8c46b066a06c403483c1060e156424c825d0b7e126c24683df05a23bb224dc4e706691266649846a860f014495180691de21444183448d97e24d1219ac46b036201a4a1d848d04ba16fc77580511bda01a477684ed058e035419a8a5084bb01a4a1d8ed7038207cc12e448da87611ac028806925463bc2235c0690ff61e9c3c493451d410ed61ec84d5076a16ea22fc6310d8d104e3c28115026610543cc9244836301a4209943b1ddd059e3fd87a50f261eac3f783c10a56153c95191cd0b3612cc972406983622c640b3845f0362018c1bd839524de07c401b9279091a0f041f081631fa23f2c2ac85bf077a163c50180691e55059e0d8803702ce49e40b18fba88bf06c4937816318bd0ec60fe90d683630ec49e0845f093249e41e083b1290a126c2df803f08d607c40d8818f1e610ec6235845f0362126493c8f2b1f96317c2df85590ff64a9c3d281ed07b23f340f183b088bf06c493c846b095a07d422f44af8b7a4d92256c46b24f212b2235c3c1281a06c493c83c121ae3f2a0d8c49924f206c42358a0f093511ae1e094852a4611aa24dc7e71f9d06c693c849b095e06c47dd44af83ea11aa256c1f51f7511ae93c83c117d223cc091846a893749e424d8fc5272a3cd224dc7fb0f4e1c5c93c83c1290a3eec96b846a893349e424683c11fa200fc24c92a11fd9126693c848d078252140d88ff289231f9c7a94449877a1124739448d94be4aa495292a30f4e000438b808f2522048ca938f311e3a3804714446b9f023804726445fa7823f0222dc0eb0295116696e93da88af035c10d44558ab2278a228c3b50ec51136101926a88931a1c5cb444188c613643f0937a83f715440fd9094887b3ca49e38f46886b14449ff44198f4a4d5a20bce4d0a1a39c2209c7fb081714343d3887f0ad510161ca8ae488073d5c08a8f5084bb0f0412e44018ab216fc0f683d91f3d0ffe9ca901a87cf000c1bb43bba85e0f821d9d47d24a90ec69df937a86df0f641b743a988f60a521d0d41d1e410e5e2e0908e86ff08349d843798c4e02c4a5390fb27da0fbc5ab41b3a8b20aca02bc02300ae06cc0c9437188fa536a1b7c47b0ac20a521b6d0ad06e50d9e01d93fe86ab154c934434782d250ca1a1c3e7092e17f4aa542b5856a0abc0a18a84865f04cc197433589d63bca199ca971d810cbe54b8eb086531fcc4078668864f15648c5432589d62d9a191c2b5055e050c2674321a52e127218dc4eb09c2420a189c68114590c461cd8f8e861f1884311837e861b155c3cd4307a772) (q (ReplayFast.packedGroup 6 0x419a0b1c25d258d000e1bd8163000603361ca836c8007000c0b182b1008601441e6802b069e03147cd8101016204a4095941d019a3f241fc803d244e478c6c09036869f16fc2ac93ad213607b492283ab07b204cc5ab834e80070dec001839502c60db62df8236869f014401591ed17ce3eb211bc0a31695000e0b182b100563ba42df8559046e1e1c9a280031d9508de028802b213607b48f683d91e05000e0158ee900a20f340e88237297604ac2838eb917ce45ac39180032491058e01581271ff20ac40b1802b069e06b47df434f805603140948f8d2a9a4a02158c2b1024e0db41d482b100563d347978511069d0ea6015828d07fa3d341d48e308213140408443fd8056074411b8f4d14b652ea1b6c02b1ff20db47df83eb8a2225ea1b6c02b051a0db472e83a9809a0ea21dcd0850e261e4479243a9807e04a496a928123ae205438c436d82524a048eb83f90a0e0ea2093c36d0462058c0158127237e40d2093c36d0462058c09391bf00563f240ff823a824f0db41188163041a08c41bd8127072a0294a414127805646fc462812723d63e6a1dac70b12150ea60808382874302ac5a54383841a0e821b6c36d06f60e54118802b01560e0c0ec827315c90e0e158823101560dec1ca820d29050db61c182b100560db41068f651e9a04a4940810107f20e86146911e8707141c158802b069d0db67a691cb1e5d0d3e7b2897b1e990d0e14080d722364aca193c0b30162120a12cc08d016200ca11dc1c100a20f349c4416380563b6c77481631c36071c01d91a525e1058e0b1802b1db63ba485e8ecb0056029c76d8051079a083412c8af103760734109823b00fe2bac54f832b02aa2b120b1c02b1db6058c01580a71db63c040f8855900a20f3412c81bb039a202c10987290e4a1d743cb84a70a4a0c9c199839f07b232c478184f509ba2d9a199cd570b690c9e2de824106a63c22139c2731cba070472842b180563a92139c1c703863efa0c7c1c715b5059e350945926f9058e0f98eca822700ec2dc837681ab0aac383827280d3253c748402b87824c5401540538aba245a015c3c100561c4495b402b8056014c54681f1229e048484280688057058c015818f0226059c0b180d5005601a41048a5f0891044e01581631cb2044c0b385c700a5063e738805301aa01a41e087fb0f4e2c14a438e3c82cf00ac716816380a6058c0b387e700560f04a4293951cc5058e02980d500560f040b3816300a600fc03487fb0f4e1e24a714163807e0ac471a411383ea014a06ac16301aa20c402940d582c60144015805300d20354736803f02261f9c10492a31d1a16fc0c7411380a600ac8df8e5e81ab00ac08980d5066639c206ac1630056044c06a8a5f1ce503560158113064e39641e085590b7e0d0c1ef937b09ca39bc06a8e74868700ac089805302521e9c3d28717213607b404990a107b2078c4c98e6e864f014c09488c482c7058c7a7805316320c9a199c05307820ec2193c02b1c5a058e0b18113005638ca158c44d1c55044e9e08052805700ac0298113249e01a409482b08603081ca6c42b18202523c180426185da1962089c02b24ee2904029402b80a60984015811314be1242130c32702260984158432780d2523c029832702ce0ccc0948ffa8667044c02983c103ea2b2a193c1130563014c95192a9000244aa089c2b1006a00ac08980530fce3d4c0289041018a3e846f68ac1049a411a089c11304c301a412ec121046d044e0348053022609741938c031b9a08240e88687051a04c412c831f04c20cb2193c053267e3d5212ec11300a60974601904300a20f0444885e7026637b4062904916be3e8a12ec0531eaa4f047b9411380d208242ac85bf21fa014c0898c0300a216fc2ac8ded04ba40fc1ec80d503da1064822425d80a6031402885bf0ab222446f68ac10f4a04cc20081ed07562d5a089c05302264cfc7a7411380d2014c1e0836b2782139c93e92a10f4e1e9400087c70e6e09743c98383070214a46a9810102260e82015c02b0563523c034419f8ab20ef41588150805700ac193819f272a3fea0cfc0511bda04444488ac10f4e04cc38b819f1f162d7c7fe432780a64f040b383fe8057014c1e0802b1ee24f040c890d6861f2c3c821402b82ce0f0402987fb0f4a1e4c18787a70e6e1f1c034836b02020c9c7fd84e725420974000802b0702507429481131f150c9e02987fb0f4e1c5c03483c1033e07d45f48301a83a1dba0cfcb0f00a5059e02987fb0f4e1c5c3c4806926ee0a1496383f90a0e04960908bb681ef107c2f7405381ee297c02940f780a6049407b8ab3026604d4199405380a63aa40928ead02ce04947568ea101ee01a4755819f06020824a9d81251d5a014c754894f0f561fbc9ac8eae860304940298ea9129e1eac3f783c11d3e50dc756419f8a0e2c4a029c4a9024a03dc24283c11d423ab495492a30f4a014c3c991cd0002479c964850f24050496092805101ee067c5598ded026604d454b8ebc856b37b4789419f824a0f6407b847109da4e62092c12501ee01a41e0819f1d561fec3d3887f0f123a842a8945f0a160dcc8658e0f07f207c40e8939d02620a34a5f419f824a3aac74f83b90a163a82092c12500a203dc1de803500d237b415a85bf22fa460c28b85150ce20c0469d9123033e4df2180c5150ab2) (ReplayFast.packedGroup 6 0x5dc06c8fcb0b7e05dc06c8f31078e3b340018fd707ae03742ac81ac81b305dc0ed8e9d01b206f60258dec81b33a740018ec901b216fc7628aad00763b1a06ccecf1d3a3b1c02583c707ae345468c803b262e4c6c04c82110662115492e8ed50d1613944f7916f27c629349f287ab01b2143c28481c9037a15141fd87c30ee21b1c32e85d0892f3ef42a48f2c8493012c124446d8a923caa1f5cfc30a923cca0edc177143e3cac1e39294835b4c5c46782110b6a14cca8481f103b505de06e817707d611b40d68e6c88db05dc01e846d078e012c0e190bf230e4c9438887a902a64cea236c17707d61d1c7a74435807a38ac8e887190eaa45cc71641db8146076a20cc4c907210fae0bb803d05832234948417781ba05dc70e8ea7009642fc3878789268a3baa0bec0ab09ea2b9a0bbc0dd02ee02940be81c303b2246c57485bd1d5e13946b38ea082fb037470783c702ee385405281c103b22ba42de82c11c4905de0be83eb0836106401c83d70ab216fc9798035038623fc9a285111d521d5457081130f5207c402489ef1d5e05dc1b084f117921f7220cc3eb083600e420c441b92363a821f5c0dd1c1e385c02088910f4e1e248b9436d878e426c3e08ab52601091e41383e482fb0374001817d048e000c1f58e7926ea3d6a123c0031e9620ac734417d9d46246c70c40dd86da10d4236841b06da125c06e8f651e023eac261923520cd037624b846d08360db406e83eb1f063cbc26192351fc1037624b846d06d2106c1b683d700b615647658eb91d4a010428890f3089248d41c981bb11e2029c1238f032292249c2db83d109ba10543a2868b096e152c06e800b03ca05f20b8c17104b1125e1b683d700b6156422480a70b7e0964860827f02e111b620d8fc906da0f5c20d8ee9206a3d3401e929108da48d481b446d88da1c52248c4e71acd12361c9914888db0e4c493446b87262ce211dc23b1e3e3c7211dc1232696475c11d87170a221e9c9ab8f3888cb0ef42ac86870771117e0ff8bb088370db420d8435941e107e053844888370db491a841f0836117c01f84651e6210d47b74465807e4b5438c87170eaa1e9c8b994f488bf106c20f8e9d16623aa2224c05b128d107e1b6923508363a847958f4f1ea204a401e84e707864f6220dc36d246a0db420f844908ca0f1c01a83d700b60e4c13f8b3922922e8c210841b1fd204f4261894f0bce3e14090845e883700fc28893ff23ae106c5ec44659d9a2cc47854449883e0db4531844884b3010c12c444987ae0e4c44887a70f4a1e2449393451d9d107e1b69235006a016c20f903f1dd63f2c6de839304fe4524210844902421dbc22fc043020202c41779266889300f427083c727b1107e1e383d700b6139c1c99149082a107c0948d991f9a00f49ec441f87ae107a20dc0430835107e77689270f4a253a20dd22104b110669dd9172882710dc8a44401a02e4ffa1ffc46d27150e066ec81111ae90db6001840106da3d6480280031faa07045d28ef486db1004001836d1e5a3cf485e8f4a86db0db47de8ec9078e07d4a068fc686db0ffc1b6803d01221c643aa91730701100600184011faa3bd40fc8a0f20a240a4094804c8803000c2008f2d1d4607e401e80910e321d548b98f4a8803000c50784011d923f5c5318fc688030f1c0018413007a283c0fc840101221c643aa91732055104e50780031dee139c7738041264245ca200c03d0f6e02421ffc1f903e63b621fec1ff007e474438e87490c810f2628890b1178d0ee601f83c7075237c48f343a9807e52da0cec3c7007e0672160c2c127150e065818ff686db3a8c7738d6f1d910b0e38385b285831eac3ae81f325050ac60e8804500ae30a211dc3111646141c0f88518833f016405a8032809b144428c4009841a4f4a001c0090b7e1564a03800280130024026808d058e000a026c009009a000c146820d0ab20ef41618687026243f487f81c517da0c7418f82ed05810026001800900563c0c6948d2d009a15641de819f0d0e04e409885150a2e448c25184a5014e11141b6404d809a00ac79f800900563b2c85e8ee8809b00240158edb001200ac76581f304750026026800900060ac40158f4d15120dee7008f9a86db0514566836b826e04f479142b18012000c02682b1291e00ac8df8f2e869f0ef434380bb0bca1622158d1cb009b00ac7fc802b0012000c0d6948f1f7d002601585590012397402681491ff2000c1de82c3202244f47df819f1f1a4d2c09189fa801300240ff81ed005639ac055800902e60dec0df81d908090026158800300560dec1a780ab1cd60e540158559077a213c1618e83079200fc7288cf519f20dac0cf840f1c822d0c9a58123136a11a438a91d700121e4c3b5850f0a120e042ab87a0869f000c1a780ab000600ac1bd8fc9077a15640cf83951f36071c4278ae505861c2c20e81471e9240da1a7d111232a1c3c17fc1f10d0e15ca158c485000505961b782fe82c70d4c2748164824f136c78440038056000c0b18e8105620d3c0938fdf26ea40d2093c34f0056000c0b18e81056200dc093900f041240d4045812107710d3e001802b1ec90ac6001802b1e01097601e91e482c7000c0158f0102c63f7c0fc802b206a07b6a57934482c700ac0018127201e3d940288f010b7e156481a81630e2a426c0f691ed07b2)))) (q (q (ReplayFast.packedGroup 6 0xb065b4853f16c909ce385841d03ba42340d485ba84d309a426d84e5202109a680c84df201d08ce5748afb04662c420c3cafb167608d458840ef96f62dfc3598b7c81cb07d409340dd80ba490415b40bd874600e410681730ab20a3425b80bd091e16f42df857b0afe13d4055837f12260fec24c841d0e1605b415b82d5062e26241f680ef14ae049c7d99073207a130c7b640bd8072011c1d1820d170e0f5c2ac92f3017a1a0c33985851226506401685ef0842036620483f6817b0f5c2ac92f304d2048401c828d008e0e8c1d3820d0b16141c06e81870bc2036417b8909057202f49ce85af23fa4d4c1fc84450582196434c827281b309a40c380ab0072011c10685e101ba162c28b850702420e8c1468b8707ae156418b830d0e16095414f82dd063e0fe4072882501b22d9a18fc3d70ab24bcc569865507090c3601c828d041a0c5c1348187008e178406e858b0a2e141c1eb855925e604841d183a7170e02f49ce85af00460c341fc8b2d01ca2094139c0d904e50c36146935315a60bb48fe418781ba00e4106858b0a0e0f5c2ac92f304d204841d383a3051a011c11881bf04ae00842d781cf23fa4e74173935305ee0d741b083f908960b0421984450cb22f942d6831f030e036652b830d01b10c7e0b98c5b18c6319461786bf09fd037601c820d0b1603741d0427381562d9a072c4f50dea102487d40dd80be00e41eb855925e60e9c1068231037e095c01081cf273a008c1c582e706ba037415b80e522e909a601c83a3096e0a341068269063a0c7c19b82730b7e15ec1bf891305e2107416a816d0bb909ce01c820d051a09a418e83a7074612dc0238b8707ae15642c582730a2e2f4c2d780b321f509a601c828d041a0f5c2c2826884e70f5c2ac92f300720a3410693f5063e09cc15c84ae84e700e4106828d063e0c7419b93f500420d740a28272896f0a3402383d7016204ac5ab8dd7049e4fcc5d18b7901b905761eb805b07fa011439d803302ba474a259caa72585021e8f883d700b60ff40228087229206140749434896320e40a48835046620f2257c4a5082512b6553886a8827011c069824f25da017c1b181930046104a05ec0bd094b0064a1542b98e160b5412a401d8166034c12783ef109e0072041c05b0726020c22182b889372cec5bd86bb16fd12664b69189087e017a24bcb7d16f61b0459d447b95de1b0457f40dd80be0372236c3f107de1172064d2cd01922e5459e445788f6513a077cb6316d203bc590441987ae168c20c4455969a1acc5a844378822033a21acb9d191a334435b8c8a87fb18aca0443fb87ae27aa0bec4f5015605f459a823915ed0fb6a6592cc87d72cd4585823515ed01c60388ae8871b2f4c1c2c2250b6d0c4e1eb85ad06260fb41c84255883a09540ee434586920d142db4331888a0e2a12ad08d04a90c4e3089112861b475c1b98f010f1a3c0a093cf01024e3c0a0dfc3d7037d0b9e051826a858310249be42978052064a145cccf19961aec6444269808e512c13441d987ae16c41c284d48043011c010802d015e3e1c0c9828b056e539489f41bf807208240df81d903a2028a139c2b700ba10a48fe80f084d3011c97692bd01a610dc127838a847711143ee41db85ce1c520e7c1cf00ba0a5a0ecc5bf0446497419e8264837f16fc111925d067a09a206ed3cd00ba452206cc8fb207903063418590812b1acc872403981ba000c01c80d91faa3b2c728803701822fdc7c181bf1f7e3cbc02581d902463efc0fa809483b33e0c38e87150ea2426c0fa800f100d06fe50780c18072036406e80c11e5e39447658fbf006e464c0df40c181b200e47e480d900723b2c7ef81290072036410585bf1d963f7c6c380031faa03042ac92c723ae1c6c28390c71b42162c7f3865b0d0619cc7c88fe1084a51642f785310a0a008c98741bf9ca209cc97841ad83fe05ac109895a831f01241c840d981b200e477480d90072037473581f9007203640e1803d1e9a2a3438c871125e1036601c80dd01b2386c02088ff1d49036601c80dd0e8e036413983fd1cb9036606e81f90b7e028c1058afa8073000c01c818f1d92037472780d9141e125a0c7c0d917ee00e40ed8eb101ba384c0d68ec503b2063c74e80a5037e20d42de82c71daa0c3476741ad8072076c74e83c7262e037401c81db1c2600d406c8e9d009616fc5fb8eb1231e4c6c76782110359076e06c803901ba15640ed82c104763932160c3c71c5108ee01f940d23ce07c428394f683b700e406c8bf701ba283c0ec81db014a08ec1f582c7106a071c7dd423b87860f843d2909b08da3dfc99c8f2883b703645078bf708ca08ea0dfc1c715d100e601c80dd037e385c01c80dd037e35bc70741bf807203740ed8b07086900e60df803900063b9c0e18511071a3a8a01cc313058203640df83c317ee00e40e18ea116363ad2189cb31058306fc01c80d901ba283c0ec80a5031e20d41638edf155a3aa20edca0f01b106fe0ed80d9141e037405281d9037e070c41a82c703f2268416041bf81ba076401c81bf11fe472c7a141bf858e13bc41a81bf08ad0b0601c926a83b70f0c0e4c039154506b6163802707ae156497983bd24ba16d43508531062603da0bbc04b013204cc13740d981ba05dc06c8e4d1c2600fc1608e5281b305dc06c8f311d9a06b42a48fc0835b) (ReplayFast.packedGroup 6 0xabc19d842502fa135206cc20d1962156415182d502fa44ec4e284b0802f007401080b3007209ec052820d1962145c02e8b870ab2005c13180d90af210948c481dd030e474c164817d019235246fd8dd1143e38120c3c839109620d406082390435040e014939c802f0834658855905460a7c14e828902fa44ec00b80291072212c1128193113225b410d886b12fe15e443240b380ba008400e83d70ab20e8c2bd80b31212040c1b286df1179040e2ac83d70072008413d82b900ba00741068289094a4e740818023047502ce1eb857b007216141d18517003a02cc21288e50072008413d83d70ab200740df9189015607741068263092e086c0c38232837f0d1435284d4830f0f5c9798be50b5a0e32059c0210b0a00e41068289062e0a741eb85590af6145c00e8b8728b243ec1c6405d8042007401c820d170e1564059805d0b1a164424786830ce6061c1fd85ee830f0f5c2158479099a44ec265801f0831017601c820d016632c4010801d04f601740528143030e0d94157833b02fa1fda0c3c2cb041a0f5c2ac82a305aa27240be84d1227616a425841438a2e08345c383d70ab20ae42c78165060a049e023829680bb007405982cb00720834658802104f602ac0a18127064615e401c855902fa44ec02e83b71072212c15587f704360cac44c412780722e1c0528126828700e45c3855905460a7c14e80a5024e15e40a1817d88f22ca20a1d13b076e20e442582251132086a093c5170ab2036643281648167008400e8039074602cc19a80d901ce0d9419d87f681cf0b5400440d9816600e4010827b003a2a041d1820d01b215fc073805d0e160dfa073c3d705420a7414492bd28a6168c5ad93cb028503660108039041a02cc13d801d15020e8c5c383d70ab2162c34186730bde10ac266834501b209541bf40d9803a0e8c1eb8a810072008413d80b3041a162c3418b870ce617bc21584cb231202ac19a80e700120a241b192bd08ba0c4c06c8187043501761eb805d084a133420c84ca81cf0b4c24c819481b32d9c5bd86c5167502f659b8b7116c502ce01c802104f6007454083a307ae02cc0b384ca8167109400e4021803a00e45c383d70ab208c42df825725e602cc01082d722fa4df428b842b08f20594013801f0661008601c801d0462095c05983d70ab216fc979820d170e0e8c010858b27f21a0c33985ef085646240df805d056e08ec05a83f680430e9c01c801d0462095c05983d70ab216fc97981bf00420d7402e94b5084a08ec2299189056e02f435084c726fa02d48ba40bd86ba0f5c2ac85bf25e6462415b85850746076407383f726fa115c17b83b2804306fc1eb85590b7e4bcc118825700720834010838a816700741eb85590b7e4bcc118825700722e1c05982d722fa4df428b842b08f2059401380d8816700e400e823104ae06fc1d183d70ab216fc979820d170e02cc2c593f90d0619cc2f7842b2312133415b80e701b102ce01c801d07ae15642df92f30462095c059835d014606fc1d183a7041a00840e7842504ce522c5f240b3807208c412b81bf07460e9c1eb85590b7e4bcc10682e7071606340c28f8701ce03a4266401d8072083405e8cb109ea00740598039041a02f465883d70ab209ec09385910ce60c142f182690329049e01c801d0166083405e8cb107ae156409386730af2178c484838c824f00e410680bd196202cc00e827b07ae1564093817d23a624cc14684af04d30b541394127803a029401c820d017a32c40598517127e141c0b9859505ee0c0c19391d312660d0c216826911f613ac9f5812686872db45b48af716562dac0d385f321ca086a193c86b01a213fc421417d804e0a3420940d18ed221ba00ec0b30072083405e8cb1170e0f5c2ac82310b7e0b5c8be918304ae4bcc2f18517008e0c2c18285ef0b6e092c00e40b38072083405e8cb109ea02ca060c0d712fe12b2059c0bd0166030401c820d1962156406885910d0619cc1c2817d09060fc48c4846d06c60dfa0bec559007244ec0148af281a302cc01c820d017a32c4060832707ae15641a183b50ce6011c2bc84831aa20fd41f7853304360a34068836302fa10b652b906c876b00e410680bd0166030419383431962029414683170cae26240a2848307e22b74839907f1e2e287c82543438072083405e8cb10166086c2ac913b005202944258839273a0ed444c40c1807208345c38559011a474c1fd847f090209ec8cc937d018109ee106827b05360a9c0ee939c864f02cc01c820d017a32c41eb8559064e16342c886830ce60e141a191d309060fc48c4846d06c600541c885a3014a102688594cb171a1b145c14343802e00a428d81970e164ac2193c0b30072083405e8cb107ae156419385790686474c6a88579007208342ac8409126e0a749e4838c8813029424d92b10b5a1c2c119826916cd0c9e01c80b3041a02f465883b723a6011c14683170cae26240558483064e0fb406483ef224d0fb65a78b450d862cca1dbc01700522f6c34a40b380720f5c2ac85bf25e608c412b80bd22fa0b5c9be80b307ae15642df92f30462095c01c820d037e0b9c1c58f87076e10b406c438b87ae15642df92f30462095c01c820d037e073c173433186620fda1c2c2d304da0652072c0e509ca137c0fa8f0a863f11ec57e430d96160b7657b81e11655)) (q (ReplayFast.packedGroup 6 0x4acc05080a70209089689195111a4a36cc2328dd4820b041406486272246237414c41cfaa2234946d983b91ba902fe01c820d017d069e2ac858919220e7c2d8838d17a614e414e85d704c502fe05f8559075a162c0508095002e00e400181cf034e26242d1822518b20dfa112c31505a613d406e8bab03a9069e0018017075a00e42ef8fb5008a0954112817b05a6069a12ac003002e13d406e81d5166a2db435b8b6a8473065416980c903a905ee2ac819b0e0a05ea112c559234e005403b83090b7502fe01c820d017d069e27a80dd034e075205fc1cf0072028404a801704aa189c05f8933067a039411c82252566098614c866509610396022829f039a04048af40bf800600e400b8517131202fc2ac82610456077418f80e509ea2eaa130c003002e15ec24b81d484ab000c00b8095039e00e428b80a10ab206fc11581dd020a08ec07284f5034d08ee57e8aff0d662c02082c045154e098c2c98105237108e63838559073e15ec19940bf84c624fc05f4233a00a3b648038a1f1fed08ae82c8eff20660ee47b141dda00a3b647fb83b91e7907660718c5883ab416482f8eff143e40ca0e7c095014d01761f9805c837f15641cf857b1721028601c80a10ab204e401c85170a2a005c0508395077a02540b980030ac6029442781b50c4e448c14c8b4a836b02940ae82d3127e050a0c3c58b0b462f520aec0f7029b416477f8e7f043615247b14147859e09ca0a1cb4f163a2d44599863f0d6e0b62093c933053103de22a8b4e817f0a2418b401d9a4a36cc6ea8dd9003a376a050c095002e0e540528082812b005c01c80030ab216fc1049183276a162c1de92f30a0e145c06a8b911312025427a80dd014202fc07481090b6903a601c82090442092c15840bf975e416482f8eff2066007483040a185a624fc18b40958072005c1ca85bf23060ef4043c4f501ba327a041c4f501ba2d1202ec0e9085d007601f93bc802f005c91a805c802f00e402e8045002e2fdc00e808305520a941538035023e1cec6f48d771ab608ac0a6822511a5020e00b86870106007400b8039010e0834591408787ae017402d83fd0072011400b8b870ab21654106813921fa145c2599123163e00a40a480a7272621bc435883906ca258c2f9833710e602544234083803a0f5c02e805b07fa00e4022801717ee0ef42428b870ab2165410681390d0e32c487e85170966448c58f8145014e212c41c886b10de235c4bf85f304364c2444c85a910e5017605f80a500ba0a6c15282a7006a095c67b822b03ba0894555405d8106005c04380bf014a00e41eb82c7003e0ff41de8559041a04e4658814301660172041c039002e021c16380bf01ee028405283bd090a15642b1820d027232c404140f7814a123c43240a187ae005c04382c7003e0ff40138039170e1a0405040bf87ae005c04382c7003e0ff401383bd00722e1c118917d2306095c28b80a18ce203da043c01700721564043848f041a43f2043c039002e283c5c383d70ab2021c2de831125e60282043c039002e021c50783d70ab2083487e80ab0166017415181d5261901762ac8a0f0272145c10690fd170e448c02e8b1f03aa12c2059c2ad0e160b548468c58810f005c5fb801d010e0aa414d82a5054e00d412b8cf71bd235dc0a381dd0156071c09b8ac2810f007400b8039170e021c2de83110cf6124c050c0a90a2e448c4328b1e810f007400b848500722e1c2ac8563041a04e434385170156021c8918083163d021e1eb86250c4e0ff406480491c1237ec6f68d6c810705cc0c3886f109603040c588430bfe0aec0da401d802e0ef401c83d70ab216fc8be92f3003901765c3829b059a448c0938b1e803b00e428b83bd170e0f5c2ac82312306095c338911922464df448b8027235d005e00b92350072007419a8017041a13d406e805d01ce020c1bf81d106820d94585833705b9020e01c801d002e47cc1bf405d802e0e4c01c801d066a037427a8017010e02cc0e883d700b6020c022820d28320ff45c38b392292028402e40b3a3e600e202ec58b00ba16941f5821a810700e400b8045041a0074a0c8335170e0f5c1698385032a066c2ec808311e202ca05cc5ef051e1a0c30d40a18d0619cc9eb405d8b16168c21a401d802e48d401c8017003a083465883d70ab213d402e80a103a2062c0e9818506ca0a9419b833d121215e418e851707ae016c1fe80450ab20e4c8a4842126fa19644a980b9017e5452050c05d01420d5c01c8017008a016c1c98159814e021206ec42d09d6138c88a40d981b23d4409a8f9e81b304f409b8f20814300e41068017008a539c1eb805b07fa0e4c02f915680bb00e4106801d196213d400b805b008a021c0e8818b030a0174050815d004e44c4053885b105e056442540a18ce60bb418b405d8072074405081cd03a60f5c02e40a1808a123c4fb873a810f43cc00b405d80b60ff41c980dc80430284665401d8072005c00e804500b6277c2c283a307ae0ff42ac839300be03748a4842126fa1a8c130401d802e00e414e829f008a016c4ef83a707ae0ff41c98086802f00e40108017003a0174212918903ba0dfa059c55925e6162c34189e680bb00e400b805d00420074106829f00120a241b192bd04760e0a00bc021003a00e410683d7016632c413d80a5002e050c06c896306ca) (q (ReplayFast.packedGroup 6 0x66c280833280ff005c038803903a20e5400f85bf0412000c347801b112a04243eb40718072007c00180170d1e006c0388581032a0b4c03f85590272075427a80dd014e08cc2048af7166a16a46064077872a02940da8ae480e300e400f807f0006005c347801b012a029c038804505a624dc8ff82df010100560228559230216348d38015074e177c03b833280ff007c00180170d1e006c01c85590b7e08248be82652302469c00a83a704464ac42d882e7008a01da00fc003002e1a3c00d80390ab2145428b85790b0a007c1ec816500fe038c2da81a9066607441ca8a0280ff00e400180170d1e006c2c385590af2161428a8517003e040c0b2406f8af21564958806f075e2e42037c08526f9007e00b80030d1e006c00f85790d0e016627a80dd0063029c5b340239b6637546ed8d25007e4ffa00fc003002e1a3c00d85870af200e400f81d104d6099411182210ab24ac45c883ab004601bc1d780470a2e141c507867309ea037400e8031051640cc0db8efe80630b4c225843f094a0342011c5870af20744023868f103247c48fa802303260b4c018401f802e0e5400180170d1e006c2bc8a0f010d006e00b80390ab2006c1ec801f00b216f434e8909172201fc1c64059807215640598059020902ce01c80592306007c00d83d9002e1564059857d028e271405381d9096102ce2ac820d0b1d016601c80b300fe0e8c00f801b00b2039c1b2833b02fe10e43fb40598072005c00d83d9003e016405980b90b0601fc2ac80a70a06042462c40b9841a162a05ac66502f502ce01c801b002e06fc313816680ff16fc104858a80b300e402c91830ab2041400b839501ee0e8202cc0170072007c00d83d90ab2016403f85bf016501fe2ac82b9041209140e591b10b15016600b83950072000c05f85bf01ee160c052819505a6061c0ae401f8036007c2de8782803f156401c801f020a035406f805900e601fc03e8039039a074c00180170ab2007c060804500360f641d383a3077a160c0ea80d70192189c35285a30d420adca2b842701d613340788445016a02e2075c0eb0282060c178831481af0b4c225911e80b300e42ac801f020a03042c183bd0072035406f81cd03a6000c00b85bf0036029c0ea80d70192189c35291f100b247d206bc03901aa037c0e680c10b7e156400f804500360f6400b862505a60c540cd93ab0a02531406b85ba81bf00e400f855901be0416106859081bf005c2ac80c10b7e006c1ec8039003e035402289eb00060ef42c185df002a029c040823901af1a948f840c18072007c2c5820903e215642c483a700360f6497980d5002e000c06086a501ae037c08281cd00fa0ccc29c84970bae09b2082c003002e00e42ac801f0b12162c0f8820901be006c1ec80d5074e011408282d302d9037e82c8f6320660ea477f40d7808a035c0e98181286a016406f91f481af01140a140c18072162c10485590b120ef400b8003034e075200fc017003e03540018559024e15ec0a3822b01ae01f4060416d814e125a00fc039002e000c2ac81270af608ac0a3801f154e062c4af8761062905661c08dd4803f049c2bd85bf007203540228147003e05620a3c0390a2e145400d83d9002e000c2ac829506de11e40e7817c8287029c90040d5802e0e5401c819901aa16fc0528143041a2bc20a1c01b0072005c42782c7169e2ccc2df83d902e6000c2ac8563028e050c2d48b09046a08ca0a3c2d3028e2d342d486c1161208d410d40f78af600e428b85150b7e005c00d81730006158c0b640d58072067c00d83d90ab24bcc0cc8039002e145428b8189031a06145c880d525661a841d383a11f0e03ac1bc80f6833300e400b801b07b2000c2ac8199033e16fc052840516662d3c42781b50b0608ac14a83ed0d6e12fc5a841b5968e065416985451699067e2c582090741066601c8017003605cc00185630a2a145c09385bf0af605b605481b5057a213c14c41278072006c1ec80170ab24bcc0b38b90803700e4106801a820b47fc183819900ee05b419940d1a926485205bc2ab067a0ce41614095872a0e8200dc039012a16f42c59311074e15649da92f3002e03540df869926fa03440428045016e006c1af805900c2029c040406180c247c2042c04503a606140cf9434803700e404a85bd0ab24ed4979858b002e4c440df869926fa504c00d8825235210e421f86fc803700e406880b7012a16f42ac93b525e6162c00b80d5014e0114042801b00b102de01c80950b7a15649da92f301a20744022858b002e4c440df869926fa03541d3941306c2533c11080f7016e04140e894cf04420d848f882e100b253941628423279603c2082c10508961e8a082d1f10c724ba207bc2f12849034604a85bd017f005c050c395046d025601c820d017e0ef42ac85912566025400b8003045602845e180a701ee135c06881270006005c04a80bf0142029c2ac83bd0072164407b84d70a2a1a140828145055a1274251840705ee10bc32c8add1bb6245a07bc0bf077a000c00b80950ab2164411580a1014e4acc5e1834b03ba041407b85a904c103de1de855901ee086414a41058072145c28a8017000611d4239822481ef08ec1de85590b22141c00b8003186203dca4e837d0242475c75193831d6d02862ac8003002e025405f83bd0072164411585170a2a) (ReplayFast.packedGroup 6 0x34b4004408188d204dc25c40758d62000c03a868d077a082c3288081293a32d2040c36b028a300203ac20b000637dc004405d80461ac427a8087000602bc03a868d09c601741a9900f01063b6a03ac4e3000641ac80a84631e0e04a404092d50cb61c6c3a0910902c62c5c7d8813301e604ac0588b5700ea046417a9412815f138c3588ff920760d4c346805c810f1ac427a84e30046000c10580850d1a41ac81d8f070d1a138c0948bd11ed6130c0958fb0810b1ac402e8ccf0696240c9d18baf17de0992041cdad2759020601f936880e30ef401f931d258e07c4090858b28264e12011c023046201c41a984df0d62000c01880a716760ab4a3488e90d0e03bc5bf8ad7087612d45ae4071804608c41e184df0d62000c27a8a5306a6253c0408b6719121e9c34680ab0e2e01c484f8f0f08b2020c0f882f507fe079c63f408394a611641188c5b010607cc769408398b60a349bf81e303ca31cc19f8c7e80e30c3c778402380e2008c35880031dc61a340408e9f014e020a011c02300e2137c3588003010a1a34043408189be1ac40404087877a000c343820b280e4ed4328854d078600ac1f18b7f0f56028c3f7859f0b36149410e846b1d4502166a2807a804701c4358800309ea008a040cccf00ba1ab435794690d4e240c1a6834918fe18f45d7808517f1008e26f86b100460202042c13702aa27cc0158b930eee110c22787bb19860b9465d40819dc60f0c26f83e30f4a426c5298f0f1d5a116409e93010416078c62d407b84160022038c071077a0f0c26f86b1000601ec346808107c61e9c38b931d03e219445bf80a700ff082c01f83e327b21e9c090878900fd0206038807b0d1a137c358800301023cec0538031010704f4a9840818d1a0ef41e184df0d62000c10594070ca2153454783e316fe1eac3d280a30fde4ff489c821d00fb3804790407b89be000c03e803f01023d1c6d2807a810300fc1e184df07c64f643d381210e2e1e2498e81f100ff503c9938b5480fb3d546e68ded000201ee5d8807383e20022038c4df0d62000c27a807100471a3466794691206008c5d740718d6213d40018071007e137c0018bc70792327c3d38789050a4ddc28383f9143e2d9c7f680a300f60e0a038c3c31eaa410c9bd813d0252179a01cc3cf0d1a1ac4001821503ea01cc01c807108d208347c14077842a00e2039c3cf01d901c63288c6680df00fc5d340398aa600e46ee406784522c42030c3c50006085c03081ff23a2214c38e875d047e1b0c343822918ed01863a68fcc80bb333ca348c8880b300f422f4057925e2a3201cc7530b3d00ce2248fda80534ce40ef92d280471ab4353829d0baa098a004cb270011006600c805c803f18ac06d401d877a342a00dc51505a1005e2079498802b00dc033400982620cb2001c003002e0024347867d0035002600180170d1e006c34380090006005c347801b007200741ec801f00b201140118015039a015c2c08305016900560118045002a16042bf80328047161c2bc80b7004600a49c9836480b3000c00b801f003a0f64347801b0012094c01c8559072a02945a6884f00462d1c2a28ae505aa107438582b904e61a0c339908d0afe0afca2b82bc8047156428a85170af216140b2401f803a0f640048003002e1a3c00d80390ab216fc104890925e6007c02281d101d20c142da85010325007e2df801d0006005c347801b0012094c01c8395003e4b9c12d8b4a803f156428a85170b0a280c0b2401d80c2000c00b868f003600e4004801f00b2011400e8023039a015c2c0830b060a066c016824f0105018600180170d1e006c01c8009003e0164022801d004607344788057841a0c140424023803a00e400180170d1e006c004801f00b200542c08022803b000c01c80170d1e006c004801f00b2141c2bc80b7003a015c339806e80af000c00b868f003615e400480b72562007c283801d0b0e00e402c804500c2029c07280810e0e015c2d9405984a61a3c1ca80a5169a01645a38545080a0b5420e870b211a4cda02cc3950af22d2a00fc0090006005c347801b0072082403881d1003e008e1828194803f00e40e88045041216fc0048003002e1a3c00d8507016e4ac418281930a0216cc01180e88013000c00b868f00361a1c001801703aa00e400180170d1e006c00f8059001215fc165828100e605646ac40738afe15641ec829508f20bcc2c086830bde0424a2b403387b215640ca81970c2627ac014816f05e60bea004c039041a00e403b8087039a000c00b868f0036007c02c83d900fe00242ac92f3008a163404283a7030602cc03e80730066075424d86a5015e50d2059c07f014e2d2a043c039002e007c03f8077002b083400a4009926e2254004407780fe016400f8003002e1a3c00d80390ab20e540528b33029a02542c0857f00ee021c44a8b4c810f213c36286bb168a0b245a8407f803e005c01c85bf041201c40e881e9032a14041698bca80e3005c066405980b2000c00b868f0d0e006a02cc039041a016400180170d1e006c038889500fe0bf447884f501ba075420485a9061901fe27a80170072000c347801b00e201fc02c8087008a007c0cd8501112a23c406e81d5058202f2043c89503760e5438580a525622d345998b510d7641648198e7f1ec600ec526405980fe0162042d1810ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x32605384490191039641392ac81c752147fd40c980560f0ca428ff6817b008c016821b014e020476d900f1ff204a479f84c31f1a04ac55e40738c520e3a02bce9f008b0f0c64a402d808a015c0168081209d00b6011804500ae01cc01680c90156080c57d80bd041d032670b81bd1d4101fe3f7807e805b008c02b802c80e701cca478044817b029c0a880bc816f1254750407380ae02dc03940bd828a036456b40b78402080c763406f816e2a5a02bc0bd00ae008c06484e1078601bc75540c9804635f402b40bf89c2030a05ec0c900ad02b60158ea280af011401180571ed23c142618faf015a05447f140ad9e0a04f41e881ff13724b3c0058dde80af02fc05681f7004602fc09e8056816f11dc0468047025a375c22d4057816e015c05e40bf817e011206ec0a715ad03468a88dd701f2052a05fd48f017d02de5228e1a808b008c02280b720723d4c015902f208213641e18463027a030c82683d707c61e94068800c816f011401180b71ee235f483440b7808a008c06e83c3016e038c71a92951d55038e26c813d250e287c71040b78046037402280b700563d7c1c983c306d20f843d587a5020243cc22c875d0f822e3c0dd80e30aa63de2071c39300b6452420a824302aa1dea05bc0dd008a02dc0158a631df5030e06191bc81bf000485c40dd808a008c782803f1ed20f4478280a7049205e4742805108924152068c54d06d9032601183c3077502b69288e30808b011405680230192034406bc02b1dcd03461e182030056435c81540c9808a008c05687f906d200ac77b84d901a102b605b8045004602b43fc80c914723a9a064c4d926f61e9c3c483c313764c4c80b8e0e815b011401183c3015a3bac231937b0f4e02ac4339164815b008c0228203078603240858e6c808b011405680bf814e021a056cfc900c23ba2022c0d7004601143fc850b06d23c042318ea507a24582022c0451dd240d4101939709ba02fc38a871b07f21cd43a093ed051a02b47cd402d9dd200b47a640d78046035c06e80df1c36291475240df8ff203767748e6b1e9a036e1e8824881af40d47408a451ec903567108a671d5503460158551092a11647ad4007800e1162066c0b11f51032610183c321ad030627984e116cd02f605e8e1a817f118c09484dd219102f60168e3081670f440bc402d87a207aa00cc02d0031008e01180b3203e3d0c7fe94b31dbd02e61e381ea8167008c0598f13208e00fc5d48f748167008c05980b91dda3aa46b08e1e81731fe473785491ea102ce011802b01663be405bc0a707262d2a059c02300561fe420f902c810f142ca3d4085848e452a040c4f3263101fe2a7821707a62ae437185410b3901ce053820f15f501c601f8203288e4dba030c50d038200f43a54023a0de404481b878b1ecd007e00f8023000601848388f0320220d4c10a81f50342369a030c071078a0184011801f00fe0ef427580350d0e020405d8685025e07c410683f9035e10342238087238616242838073021a053c76f81751d9d01ce7768ffd10a63f32038c061004601fc01a800320923c54703801f017a0202030c0030046007c059807f0d0e01840a787a70f561c5c3c4875d00e23b7c69d821500e62a4a030c023003e01fc00180b31dda3ff4042820d00c23d42059c4eb20923c547dc803f02464f641e38f7680ff007c35884f5006313ac018402187a6488a00fc023003e3c0c0019071206e37ac01080b31f5a4d2c38a909b1ece0f4c09a91e0803f0084011801f00fd02d601d91e6803f08c412b86870416501ca0780bb01664ed42ae855b003e18a4a4e83890056376a059c23104ae082c05b4079807e01e203fc021041601fc090840f16a901fe00180230042082c04280b3078a13ac0a7807f0f4a3af4754909b026a2fea059d40f0a0e475c78a40859b82002203bd2c700eb1c5ca944039877a1a1c105940728260c82010c6b109ea037401180210072419c03a8f028073000c01186b101ba13d401080390416021403b812b17a23c2c35884f501ba316c52983c5029e2d9c3d280b3049631cc2cb81e10ed631fc24582f9199901de01186b101ba13d40108003007201dc105808518b600fc03c8b67025202cc12d824b18e616640fc8cc91fd2148c9ce40b39912056c87b8b9280ef3bb481f8075825204ac5e8405d891246ca010c00300461ac427a80dd00ba40dc8338f0327ee04a401f80750d62000ca34820b17a20c2c2c58637004101d6001820b010a04a464486b722ed017601c805d00ea3c2c75e81111d5101d601f807902522f6202ed03f1f3e04447a84039a0923c5483e803f25221c5c3d389ee804702cc03a805d004602d434683cf00721a1c05d8685088e02040f8820d010e01dcaa780b8810f1ac415182af0c4e0d9464840818d0a02ec35884472a9e1a1c1de80030ca202dc1138c908073008c02e8075016602d404083cf0d1a0ef4106803900ef3b6c03b8eca8073154c01c4081816a0ef487e854d010e00e61e7868d06d2138c04080391f1902d60018f070006405405a8fb11bee37cc05b80bd83e202e605d9297069d02de1de8687017604bc87e858b035e18548e140b5a21229e49a540b380ea017401180031ff20d4c81d86b1079e1a34774946b01560dec271910908d204dc6a0873c80eb008c03a805c815f1054292838e810f) (ReplayFast.packedGroup 6 0x3840e48edd09ce072c07b8ee0839700540018ee3078a49f43d2909b1b2e3a7a0e4ca1f10623d020e0c025258d06a61e383c31e85007e2e4801e82eb0f141e1902080a7170c33d953b09e6163ca09912f093a13f4029415786d2348c95440ffa78e3cb202ec3d907aa3d8200ac05d01c200540ab87e7000603a407f817502ef253c27087a705fe22820bac00301d23ddc95487a705fe503207fc03b009654240f893b306ee141ca9d8ded000603fc841902726ad055e00a805d01c200ec08181571d520d9c4a784e10a0e1e9c3d287890f820dd41fc81a91d56000c75685111d3a0824a9d8eaf0d1a517405d8e9a82af005408180e10076012c2b782b5000603fc6f68f14802b0174070803b02ea1f9c00184ef002a055c7be84eb26ae4f943d383f90e2e02ec9a58f2682af0ef423892a90f4e13b43f640158fce0ef423883c700964c5c8a68133014613b41378015072a055c5a2417582ea0174070803b02ee3aac00183bd0bd600ac75192c907f24d8c0c6826f036f208c904417782ea017401580ff036e0f1c98b8176836f3bf4001818a82eb017423880e121ce06dc01581751d5a3a8c07b84eb25c23aba0dbd54901c105d66b080e0824b4f1c798405d81c20174092816380061f9a07bc03b01ed049602e800301c204940d48174824b038402e8003077e00ec12b812502c634fc755811709ce0444768916f1d7e03cca2c80b105260aca0b1c16301c106a6081945e824b017400180e100763a9ca588f0c812307e40b5917f26390176070805d0122287c4188f728123017401581a901c200ec2f58f0f1d5a3bf478c804b022e3b4c10493b309ce49f4088890f1bda0dd41bb916f0f523b040998f1507f2141c07980470e220234058847d26ce22ec1ea8425235a524c14990fb09a9017601580e100760da41e28091024a4aa43d392c90e2e4b1c02e80ff1eb5049601580ff1d4502461e280e100760da404892a90f4e4b2438b92c700ba4aa43d38717258e0f1401d92c907f2364c28393c70fce03fc0928f3081230f140d480e100760da40db80ff1d5649f43d387a50f521e2438883770a0e4f1c74e8209235a02441ea8425037f0e442918af2837b4f1c74e41b781fe3a9a0d4c0e121ce55247878163a19a232c2d340e182c6038472c41a7827a059e2708bfd2379058e0708163005639a20b1c0e104ae059c7368163000639c470b8e2d0146069c0fe81a91cde06d62708ded00022ec20d4c3c719e209bc212818d081e04cc8c48115069239d48fe83b32a5604842f341a7800639c472684170a3a00f41028b6f176217042758e7482c739cc0b18e2d043a4f8471e81352979058e70b81631ce5067e70c87751c5d066e205894e8333154ca634197824628f204dcb25013505ee0158f4a81c305ec01580e102ce065c001819910623d4a0ccc03711b23d3c0fe913302161c5c1e187a71ea24d5c2128402832f3d2c98f800300564e34817417b82ce3bac75083c7009600ac7738ded07c23bb43d2922d04dd05d675581bd1e2500e62e184f3007103860b3825702ea00dc015819703323d3c6aa8f4b25521e9c38b914f0242048c7908477152e44cc0bd8f531e560ef405d80e1155230520ccc0ff032f00ac8218f5520620f1c025819701324e4439181230e2e3e8c546840f017607f48264197826604f4137904883271a2c0c6c4ed1b8d05d60ba8ea0831700ac77d40738c5601ca0b3c1671cb2059c79d83c7252a3b5a036c06d07c9052e1e3814a801b426c0064185805639f2006c13d030a00320c4c5530bd9061e84d821d145248620c2c399260101b6036856882ff081ca36416d9ec2000c7af411d843a154c23e8abf023a04cc1718cfd17f50036231800c82cf05b40b38ec70836385a0b3c16d02ce05fc7264183807a2a9410f417f807a05fc7398181878a4a820bfc0031ce205f695687170f4e1c74269850d26da49f20bdc3c5039105d607f8ef082db05b470b8ea1009605d4778821d2636426c3d293e682eb05b47508e1700064a2475a941d025603cc18085a703764d220b6c0a309ce04a40ba816d1c5a154c0088e3d27da5074095901c82eb059c7168e73078e000c1d88e7082db0f1494a4167911a4a4a0b2c0ff1d41058e71687751ce10226146808916ae375c9bf93f1056d05760708b5682b700ac77b415987824bd20aac1fd1e890536a5b926b02970f147a34147800610f2074c3c301d1050e53592a88283112c31a8d00821b080c0864139a46a3bb2048d2191d5101fe101807f0121049e3fc8f5e8233010474e41098b96000c2e4410580563b22081c3c707863aa207cd47507b9019e1d2806681ef142c9f140f180563d6a077d235201101c6285807080ff01fc38e40ed852210da075c02b1df903a61e3950a81bf3cac7e88023842e0f4c2a981f50342204c39180de800f008c0168007043603a40758e630157404c27080ab1e8903ae80984e1014e03aa068c12d01a103ae015900909e60e4c5a240e9805a001c8098ee100460f0c80d80e91cc609247a240e9805a001c80980e78056038e20f90088183105405ec05b0919001e0168023017a001c0608e15019306f474f40c18056107c76c4007804602f4016821b0192001a055c13d250d001e05580c10786001c07140c9804600b406480bc800f04a427083c321ae4f642208565000d)) (q (ReplayFast.packedGroup 6 0xac75b40498b820ba200dd3970036204a00fc4e11769006e002917e802b005400f8e2d01c228e400d401f802a038400d801f002a03840878ea0803f080c8a587190e22071c869808502c201aa00dc02b0036007c00a8e68803f0054015801b205e006c00a80e100563b9c0019031078a08c4627810a8037005400d8e710036005407080031c5a385c0118e7280370054070823100363bbc0c88f530426076c546401b802a038411880a5003e00d40018229074a20fc024855300ba01a47508d211dda012c98d8bc10fe21164394909b0a4a1a2c3468eeb0eba1e9400d8ef30cf6071c1f28b090482135c0a089bc80d30f140d08023236e1e9c3f58f5107c612ac0d8405d802a038400180490462029403383a504520f540b283c5107e20f40fa91b715d611842ba85830529012611883a51eaa3bc4025931b006e467a00fc01501c201240018eef1f9e007c7a940498092037c7634049812e3d54778801f835a474200ac05d003e01241e3801500d25204710405d803e28e4024c069002a007c71a87f91c1d007e0158015003e01a40ba40158076005455680150152012401d8078809300540548069005601d402481271d450126015805d009102a600a823100d202a4015807502da3de405580b51eea0f0c4a787a52136520406a40b58462109427681151ef6042419240ab9ee2287c75540798ade1fe40814049807610944eb850b038e01242a3407580ea01a40158079015638647108e0f016a030c6a6872921361fbc3d28a9b129e1a2c0c68e1e818704cc09e826f1c3d02d603a80ab00d201e47078e21078a498470e40ab80f20f1401f844d00d201e403a874d1c6901e6015807500d2007c0cf8e7a80eb0f1403480150eb25204a2f8eaa80d3000c0348079030a02ac9f08069005601e471f8e1900ea4d2a055c069005601e470c803f000650449508e7880f3000c03480791c46007c0fa800300d201e471183a91c6d01e600f806900f202ac70f84e10186383a055c01f01564aa43d587ef078a064c0d8407981561a1c03c40ab816a01a405583c502aa387205ac0690156007c1e28e1d24fa1e9484d8e0f19e6074c6a640ab8356007a03cc03f25522e7ca4f4069815601e42428069002a08c401d80030ac60da41e292a90eb202d496487a70f5618043f78687045202946848d0d042a154c0d8941b0f362c5427b83e90c8e0ca203cc069002a01e403480150eb23a9c00a83c500764b241fc92a90f4e1d640348369018e4fb41aa8e9a818f00543ac8069012e3a72055c069002a01e601d8003155a3ab2034c01500d207d40d5803b00062a3438b87a7296e253c7bb806d89de4d5c7be4069802a06ac0fa803b000652dc50f8f72803f007c00a80e100da01e405580691c42031c70f4069815600fc89a80691d221e9c1e184e10e2e1e2442b92c703e2048479281f90cdd02ae0558e1f1c1e04f400181671c4502ae343820b000615cc3d3894f25523a4a03cc06d003e005407080790156387470f84e70191031e0228e0e8157038400a801f00da01e40e780e100da00540c792d480f301e470e8e1f0006388c1b480aa80f300fc00180a301ee3a2474680791c661ac427a80c681ef4b54413814a815751dc0a540799d123a3c5d993fe80db007c00a80e100da11c4212826f0266072c03c94db0fce07247078e2500020f1c945935680f3072c0c6868b09da10941b487e71c42388c70785eb0a9e4aa41ea87ab0f4a1fbc80181590b3501b600f801501c2109403c83bf039e02ac3f380f71c42142c1b88c1509ce38942a6865f00d903de3f38e0f02223842055c1cf015638847118e0f078a22446a187a6815700fc89a81811d2901e6001807901563a3423e8b571c6604cc0e640ab88fa000c09580b116ae04cc0558e231c1e2b04005811c8157000c09480f680f3000c0558e1d1c863a3409180788157000c0558149239203da0e9c24d1c21073e70e91351d15073610e94bc80f301e48eb8bb31d1d07263f38e0f296238820d4c69d0319063e38b87a700d105de02091e680d344d403441759c3244d473d41598a4a063a064c3c3019105566818e1e8297139c9bd947907bd05260888e0e81ef01dc7468a631c6d032623193511c4102ae7088e49177a01da018c5510ed9007e00a80311cc6038400f8e14806300540188e5f01c238540018e65078a02ac0bb8e60815700540188e5f077a00ac72d814919da095c23883d521b500c600a80e11c2a00fc94887190eaa00c473280032626398a018c01501c24f0c70a401fa96638aa00ac01501c200ec00f80ab01ee13b400a80c90436042401840ab835215bc05540c9802a038400f80a90d6203dc01d814b0352001c06492c907c202d4a0683f90f4e1c5c96381210cfe128437686db0de202ac2b38b3f170a30645c040ab8156407a0a5c0f70296045400a80e1003e00ec212814d82b205d20a5c0e1002a007c0aa8831029a052a0bac02b0ade40220aacee32a923b820a6c1551d3d052e74f95471e8d007e00a8003029605d407b80e10192053400f40c981923b7a0a6c67b000600ec1f08b9f0299007e00f821a8297000c07b801501c2072477184ef043613ac0a58f47204e0f7a0e4c0f7002a03840e5802b1db2072479e41cb800606da0e4c4ef204e053c10d41b788e20ef40c6826f291a103c0db40f7802a) (q (ReplayFast.packedGroup 6 0x16600681470059014e0298031803e003400a8f2b007a008c91a8f51294201f2011c00d02f5007e00a801f04620034053802b08923a8a00fc00d002a3a7c018801f0045014e015800d01fd00c60e890f3001a02b2011c00d1d41007e0de800d8046003401f8ba9003d003600a801f0462029c015800d005a000c2249030803f007c00a8031008b016c1c982748063008c015800d003e0f1c016803500060054818900b007e298c104905d077a014c83284eb2a564f640cb8121019a47a2011c015004608c4006802d0006107c0754023801a007c0168003002a3b8c0e890f301d5003600683c725521e9484d804f0f561f0c3f787a70e9e154c10e815717f652942cf859d263604d409e813b0c8e14b4293800b000207bc6c992c904e2143c29f83e90f3e1744410846f0ee21a4c273848706a21b2a006c00d003e0f1c02e803100460164022806a8047003401880a700ba00ac0168003002a08a4033810909e62c2c270808515d6313c91a80231ff9021600f820d005900c6006803080bb00b400183a4801b003402e803f005a007c104801503a20f1c6c980772592141c09083f90202465a03ac121234e47a202ec00d003e017402c806b001a0f1c10e804480d700ac00a93e7129e40ac91a903e80bb00ac0168035077a007c1048053010a003400a81d1078e0f8c0cb90f31c023e6202cc015025247ac3b740458f4e1e9438b909b221a023a006c04525521e9484d800d0a0e364c0008d8e801b4aa43d2909b0f4e1d3c02c802d003e082400a81d1005607a40b490f302b601740068553043a2fec77c81ef0266544a02cc01f291e0052019c02d041200540e8800303d200cc0ca4045802a035ca76801e8067148c1698c12803f011400f80a700b235bc015802d000600cc00a4059803e01140358075011200b40018fd100b24122044c0a7005600b400180150892402a03ac0751ade011401680031da501d6022802d00063bc2035c04500560f1c0168003002a48d47ed8d6b2061011602293c700d6007c0538023005600542248fbc808b01ac00f83c7031200ac00a8fc71f7648d4022406b80ea007c018c01501ae48d40184045817e3f32018ced7017e3bb200fc3c7005a000c00f8031008a00fc950806b033a3fb2035c01f008a067400f8045006200ac0168003002a3f6c91a8ff1098638047c440458062007c00a802d00063b4c075923516623c52018c01f278e022400f802b078e00b400a806b007e4a847eb805b246a0e4c7f484e1098604f44a78f85008a0964346810100623fba044c01f011200b4a5581f10d0e050a044c01f00eb4f1c035c015020a48d40d38ece803f0054016802b000601ac77890311fa248d400f904880d70f1c035818900e9021600a84e109d640cc91a904a80eb01ac01583c7005a00d400a8d831f8e016c91a83931f9a138409e894f0bce0114094868d1f9600e47e9406b9d8e00540358ef309d6035c02d83c7246a0e4c776813d0d1a053c022c7ab0f4a1fbc3e09519008901ae00a80d7078e01ac775927d0f4a003409c406b802a035c91a806b1dda07c4706406b805a00d402bc3bd00a500c608d8da0805b00540188057046200ac053802d08923d7a02cc4e100b100b6016806b007e2ea402b406b80623aac1e3803100ae0f843d2909b00d635e4789406b802a00c491a818a80af005401880e7005a1f9c02b4069826a478a02bc01500ae074401890f30315015e00a80310056038c02b87e70059015e0188eab00620054016818b246a3c4c6898400805b00c400a80551dde01a4118802b205e015c7e79235208e00b44a787ad0e8644248f58fa080d300c400a8fff005640bc02b94ed1f9d015e0188015005640bc91a904709c200c47778bb51ea500c6018913500d2015c01580150462107c7a5406980ae01ac034801529da3cea035c069002a48d402b8f2b006201ac7a8406982f6015e01880b900d20054053844900ad01a600a806903a2015c879801480d300c41e3948500d2015c01883c71f764ab438b87a72a56086c95687170f4e2aec0be894f20023fec0d48ffc80d300c41e3948518be01a402b8015023e00c403a81b51f9901d600a805b072601cc1e392ad0e2e1e9ca95871d09a600f455d850d176215c44a784d70cb6412c82480bd00be1704214835b03ad01a600a923500af00c401580571fee00fc0a6405780ae00c40fe801503a20f1c5f481210601015e018802b1fb200ac1e38069290a07ec7e340458b3602bc25d404182560222018c09700ea040c1dd809700ea00c402b8ede8063021403a8097002a00c40e8804509c2040c1b480f9008102160428030808b005401590f31df101060228ea6806301d404b8d1300820264081803121861e3c269856a80633b3423180308133040c0bb8ece8083025c68980750206479c0208118812f025c03a8eed09c202da04bc0151dae025c0e8802b21e63b9a04bc0751d8e066c7764075802a00ac91a8ea300ea056c04b91eb00b9025e04b802b00ea005491a815b09223b2203ac075002a48d40158ed9005628e47514075810a005491a809880830f1c8f383e10002010403a87a48133025c0828041005652c47514097802a48d406b4085802a01e60e88131060101d684d809924fe0cba035c0e5129d01a61e387e909a61c7c3d592cf0126054c1f1405d8222) (ReplayFast.packedGroup 6 0x2c6001803b02ce03b204ac0ed08e213b486287152959006605380ed00320302031d14301f62ada003c0030076001c03180951b8a36c467783cd132e09e45508968812b018c003839d04620252031c03b000e09dc13e80430202047c55880cb07f204840318dc51b62080c550897480c7047c68e92c70e2a426c285814e800f001c03181170075001e03180070129021e1e6808700a20f3401f80b1025205e40458e90816341ec3d88e8a810f407c80d82491cc501c652280a4800f021c031803b014e0efc0588139014a02a45f980710a16044c003810d09e243aa058c101007e0f3402880a1024a04440ac817702f2472c058812702760a4c0d940a182020284a0e8b610231021e03180a701da523c0434167a91e028638087f900f9018e050816700c600ec08080e701f201e41df80f7018a027c06b4079807603fc700802f040a01e404441678fce00ea0a8c2d32665018e01d815102ce018c3f380f101ee092408141678202010c0a8803b02ab1f9c07c80f101ee03143e680d707f2507a0a8c03b014201e470087e701f2022412e80d6804b07d4012414f84264baa08cc03f26de070208bc0ff03420472089c0a917e60262076c1890249034e093817902210306380807d015a08b40424019881e12140238173051a054409881450186034c5678ac90032181456881a5050d027ea2c812b01da0aca031c3cd1eb901260c581188077019c001804900760534522805c809300ec024814d00ba029c0a58149089204d4055819f248901260b380c10e72069a01dc03b013e012c03180a3029a045406e850b022e1e3c089806d09a606ec2a881950092051a01dc09f0076037408b879100da1c4c8ed80f328cd027e06081ab029e052c0a68115029248d42858467026a02ac1e68051030a1c8c3ca809f094e08442928397028e54cc3e287c90e6a1d541f39504829f030427681ab029648d4055814907b211c41e6814d0a1605540a78be7218a1c8c39287df0f0e06143cb83730736129c2b48529037106ae118839d0182059c0d3c0b128b2052c0a68059077e04041598293138201b20b3ce010295030600180c081bb43340a640d186d24562060c0c101a2012c085814d022a47b41e8872306d2518c08540d1821605340b3924310bd030600180d102960454085846307a205341b49165027a0f4439187d1248a1dec06080aa81a3103c06880dd0296042c0a68149030e069c0554187a1e623c422440dd881e03440a280c30296042c0a480dd029a069c05590f3072607446898186834f0da446340d181a2052a0d0c99b01f1067e6d58722833b37f4078419b8a16143404441978aa207f432f89d28323427c0258190832b197c2b44191838e4682046c08d08ee0a520c7c1530192039426180e28317291404b402f81ae00bc07c4189829a03fc8df8138830f14745fa4185a8e205320c0c133026a2d5c0a4407f829600fc03f417d918a03e2061c135018501be03783472419026e3c0813a80030f4c10e8d4b03fa0014000809a82f7479406b4177827247940664175a9ee4a5c705416d81fe2aec044415d82560572013c3d3030d0066013801881fb510c07e407f811e01fc0a0416b806e1c3204ec3d30aa608740b58cfd0139030e09e80c282d300ec39040d188ee03420b3c133026a2a5c0a4415f82be1c8a006c00d0efd05960068df482c3003483a415b801a33ea0acc00d1bdd055e0068de682ab00346934153801a3c1a0a7c00d1a5505360068f048297003470d4149801a3ae20a3c00d1e11050e0068d5c82830034742413b801a3f8a09cc00d20a9049e006906e824b0034809411d801a3fe208dc00d20290466006900e822b00347804111801a41a2087c00d1bc9042e0068f02820b00347414103801a39aa07fc00d207103e6006902881ef003481a40f1801a40da075c00d207903a60068f4c81cf00346db40e5801a40ea071c00d20e103860068e8681bf003483540d7801a3e6a06ac00d1e4503360068fae819300347d840c7801a3e0a061c00d1f5902fe0068faa8173003472040b7801a3e9a05ac00d20ad02be0068e76815b00347ea40ab801a3bd2054c00d20a1029600690048133003482c4097801a3a02047c00d1cb902260068fc8810b00347f0407d801a3efa03bc00d1ca101d60068fde80db0034765406b801a3f92033c00d1dd101760068eda80b300346964053801a3daa022c00d1ecd00d60068f2e806700347b24031801a3d62016c00d1c6100ae0068ea4804700347b4401f801a3db200acf3f001b008c00f800d005a000c2b180151eaa00fc0158f7327824a840b6923501d100ae006801f005a158c00a802b02da107c006802d0006007c011856300623cdc015816d1eaa00fc6b48035002a48d41c98bbf01d20c6c99180328063003401680031eaa00fc288917327fe1d547bb87a900d9008e00f800d005a000c756401f803e0f140118231014e5204015800d002a11247a54023803e00540188053004601140068a1f01e1008e029800d00460052029c031003e00340298a1f0249014e018801f078a00347a78f2b007a4a82018c01500620114029801f007e00c41e2800d002a49ac0158d9303e23cf428381d100ea01da029c01500620034011cf3b03a243cc0114031805a0054018805300b60e4c0398059089243cc128825f0011)))) (q (q (ReplayFast.packedGroup 6 0x374005850b0f1e1e1c1ea842509a6400ca9784f1028d004e000800702a648d4005c00101560f4c00540118296003e91a80aa801b0d54391400b96ea350c3ca40018002002c1e98595001a003c0088013012e06dc1de84ed081e02bc24f80510172009408140138022003400780010016165400981b70ef203da009c04b001a003c000800b07a6004c1de84ed081e127c00c80b7004a03e200ccf970015004e008800b131a02a2008c00d0026006405c800b0aa6004200cc00d00260d640ad800f28b2000400583d308fa028c094821d0aa6060c00d807703e2011c177812b283a4fb45ab937d155e0b6c07e40018002006409287e701fd009609180248033006400583d3042e080c3be8231001a01fc0814019801a050401b800b233e4572009c00b251a4a4a000c00100170064006800f000e004c06f800b01c206dc50d81608033003400780070026037c276840f0016038401b80b523ca032424f839f077a1f9c04a40138016001c00680e10026059400784a925aa04a438a871921361e4c3888019016a0f34922933d24961fd4968804f26e64a049b080f5034647ea00cc007001a038400592d50e321d5400c90cd02c10066094800d001e0f54003842500160384025913d00d6461c8eb80470376071c283811b004e0824902400d800e00bc00c800d21e606ec0e8800b007601aa006c007005e0394003802f007a01ac00681ec807b00fc003802f016a04048f2941d019100be017803d030601d404492d501061c54042909b246a48cc056403d807a00bc02191eb017d010e02194ed0031010e021803d23d602da021c101025200f491987230e2e4b1ca0e80d6807b154c008801907a600bc0e890f301520144091802501ed00bea47802f00b60e4c0398187008600f40b64043805e48d47008043018e130c04240439c0200bc91a81870726016c0398abb007a049c26180cc807b01ec00c402f9c0200bc01e822f02f603e2017c089015a362406340278fce475c10494d0804b00fc0344019804a00640538449000e00bc0288026805f02b405a8d4f0149009e0038027005e472c0354027823645c403e40258202009c00c941d051a519c01283f90706296c0674025a5ee0094940402780aa07f402f8043003200fc0248e012036009c96a901f0e2a48d484d92332011012602f8019007e3e4c02491e501dd017e021874d0031015600c94ab0087010c0fa8007008607f4812404380324c7438c8755000e525c0b04019823a0064091812901ae380407b4019814e11240be400f80c60154007813f00860f4c00c400f801e017c02a80430f02031a007c06300be01540218065006e0f4c007933908d225dc39580f70aa6199a007c0bf001e035a032c05f0086103c037800100ca0332037c05f0262028c0a288b480cb0ef409881c50d0e2ee202fc05f00c70154021877901e1017e02a804300be103c09e806310be011c391871701764e3404d405f80be055c0878055006e012c0218a670e461c9438b871105de2a340f8878100ea05749f6941d08fe104407985ef00ca05bc524405f81b601560218553043a041409e926315be1c8c03b87170e9e040c26192d5017201bc04b400f87a6154c00791468087010c00540178d0e005a021c00700aa037c02180070096038c207818f1372018c023800c80ab010c0038037009602cc0714043800e0382013c027252100ee288889c804f009c38a402f83ea0a0a005c00701c900160e3800b000a0c62005c215038e08f418c875b0016207200cc12312d1003e39580d0800f00ec0078019000e040c0178ba10239001e003800f0032010c0818425231200ec00180e7161a00bc02a83bf01ee4a4c38a871b2136431c02f80d7026a54cc98580eb0422170422894da80bf11f4a9a809f05d647f202ac4252312103c27681a9031a1a948fe815108b9010e01d8019008603c40178a670e461c5c9c64043801e040c00cc03b001e006400181410fce06440924019a26a00ea007c00f003200be00180fe8033003c00380bd082a43cc1c9844900b6040491a83d70076006406c81450ac6029c8fa80890336094428e820517d500661c992351c02067407b400f800e00ec00780bd082a0e4c91a83d70006049c6fe84c302223804066400f800e107c2b180070726017c13f805b21e6112491a803b03a2094428e850b02e2051406181fd17d5001e00780f9079a00ec003800300aa00640818037132e479408e80d70b8203ac017819701ed00be01b8a97025a04cc992816b0376070c079817f01110066007803b01f2001c00180550032266c08e4019801e03e401d801901ee031406b800700060efc080804301ce123c04f81548033003c01d8007000601547008079005e080c08e400f8032000c09c803b001e02bc0b18070801f00ec00c8007000604e400780a925aa04a438e871b09a6431c04387f90149021e00181390b8202642858f8f07360652007c0190076000c09c8e01016e4d2c38e87150ea2003c0b180a5040648e2024cf930986407a00cc3cd007600fc003800300320124053810909e2021c1ca8b45011e1fe40a094f90115023e01f8125011e53e48ec40878076012400180b1237e0282024c16300750066001803b0fce030400c8087009204a48ec40c18076000c3f38051079a00fc05880a10ff2034a050c0a10249) (ReplayFast.packedGroup 5 0x29c0fa809115d6083401a4009800200ac008803503f200040158009006604a40748011009a00d2004c001028619240078023002200e400f8687041600341de800300a6103c098800902ea061c90493d100622b5402286a70a562f7a006c0010056048c0064011800203a4a708507000200448eb802a801f005c000800f006a004c38e8011012600aa00bc00103fa00aa009c00109a6003c01a855103a200ac0fe90f929750046000802b02861924091812901aa00cc23b82070081003e007800100561c74956400f8002134c07485130ad5003670080d480170004016400780660006003800d001e00041e580aa800f000400580070216019c1b4800f246a052c21283d509da0044006854f07a6158c801878701b9002e00580010229001e0008067027a001c42f87230f124334007400787a2003c003800b0002054c08a814b0a9e38040a4806708d20da43cd87d115b202040a3400f801e00040038153029a004c02e801702be006200bc0010216001c0a9801300ba057c5bb40118002012c02880108027000400d8149002602ac0058115003a042c2768016803b001c000815300b21ce400581150072051c56c87d30f2e2dd200dc0130016000408a83bd00b21ce400386870d0a04bc05d84ed035e10341ed91c30119004e0b9800b0002045402c800702a61ce41058039028e004c0a48017001206dc26b8187021600a40a54013800e00040a9821d0002016439c800b022a00e40a3820b000e054c1e98dbf0d0a02eca4e84ed081a10c408591c3027a006ca7b914d0a3e052c27d94c2801f004c00780010299003e0008067000e0084012805d0452003c000800702a608740058115021604f45bb8ac70e5205143f78477025e066400e8146801f0004003815302d2052c7cb800e804b000439c800b022a082402b81470042001c0a98553043a0f4c7cb80ab142e052c02591450fe2006c0124021800e00040a9821d0e72002c08a80a70412015c0a380a31f2e02ac91a8021021500960c9810a8043498c00dc7270faa1ca43f783d30d1a138c09e95192271004e000806c80170004005810b08c600341e9801323aa0004005810b027a00341e991e0802700041b48066801b001c000815280170004005814d28b2016400381530e7200340a4847d05de0e1c00d818105c6104404e85ef00261454036400d8002019c1b4800702a60f4c00680070002054c0108be70021006e000847d27da0e1c0c0806d05c6027200cc0070002054c02e915d21be0042009c00100b21ce423e82ef070e06042f782e3013a01b40b78af28017000403380070002054c2a7856307a60da4009814b0096)) (q (ReplayFast.packedGroup 3 0x44002800d94360002002c0050022006400580011b5a34c2002c00f001a001400b400d80160044a6a8018800b002c0008011006e004c1ea8425252604a438c801d23ae1c4400a8507000a003410491ad037d001600f800500210086866800080130024051401f80060062005c009001500769a392c6800b07d40024001800203a200dc00101a900660008052802f00040224015800200d2009c00100610046000802a801f0004011400d80020052004c001001a008c00480150056003c0308034801f0004007948f0065003e000802b0252003401191d901d10036000800901d200040018229002a014c10a85530056) (q (ReplayFast.packedGroup 2 0xc009800c80070004008800b0006286c0074003800a006c00193e1000d001608380090022005c00180070036051409b812319c9000e008800b25261c643aa8005000600840074013800644d4007400d80160044009800d001d004e00c80050022001c00584ed077a11c400081b70fda54fc00940058016) (ReplayFast.packedGroup 0 0x10022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33784 : (runProg 6 (evenMask 217) (s33784,get4 s33784 0) p33784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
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
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h70 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R Z7650 u98 98),(R u1 Z3 1)⟩,⟨Z1108,(R Z4572 u36 36),Z1108,Z1108⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5309 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2954 57),Z6665,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z188,Z4080,Z7841,Z188⟩,⟨(R Z1329 u30 30),Z4706,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2322 101),(R Z5698 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,(R Z6857 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4252,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u94 Z1537 94),(R Z4812 u8 8),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2529 121),Z6018,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3322,(R (R Z7010 u70 70) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z910,Z4416,Z910,Z910⟩,⟨(R Z1787 u36 36),(R Z4901 u8 8),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2794,Z6354,Z2794,Z2794⟩,⟨Z3616,(R Z7310 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7680,(R u65 Z25 65)⟩,⟨Z1181,Z4604,Z1181,Z1181⟩,⟨(R u108 Z2198 108),Z5388,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6728 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u71 71) u80 80),Z4114,(R (R (R Z400 u70 70) u71 71) u80 80),(R (R (R Z400 u70 70) u71 71) u80 80)⟩,⟨(R u91 Z1381 91),(R Z4738 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2378,(R Z5773 u36 36),Z2378,Z2378⟩,⟨Z3251,(R (R (R Z6891 u70 70) u71 71) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1553,(R Z4831 u8 8),Z1553,Z1553⟩,⟨(R Z2592 u98 98),(R (R Z6064 u70 70) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3382,(R (R Z7058 u71 71) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z941 27),Z4458,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),Z5079,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,Z6482,Z2834,Z2834⟩,⟨Z3668,(R Z7359 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u8 8),(R Z7756 u98 98),(R u1 Z45 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4642,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),(R Z5465 u36 36),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),(R Z6771 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4178,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1398 27),(R Z4766 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z5812 u56 56),Z2414,Z2414⟩,⟨Z3277,(R Z6930 u70 70),Z3277,Z3277⟩⟩,⟨⟨Z763,Z4316,Z763,Z763⟩,⟨(R u91 Z1591 91),(R Z4858 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2651 52),(R Z6093 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3472,(R Z7112 u71 71),Z3472,Z3472⟩⟩,⟨⟨(R u52 Z1002 52),Z4502,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1959 37),(R Z5134 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2894,(R Z6552 u98 98),Z2894,Z2894⟩,⟨Z3735,Z7506,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4028 u8 8),Z7790,(R Z139 u71 71)⟩,⟨Z1247,Z4672,Z1247,Z1247⟩,⟨Z2276,Z5497,Z2276,Z2276⟩,⟨Z3179,Z6824,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z544 91),(R Z4214 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,(R Z4785 u8 8),Z1446,Z1446⟩,⟨(R u16 Z2444 16),(R Z5871 u56 56),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3301,(R Z6979 u70 70),Z3301,Z3301⟩⟩,⟨⟨(R u16 Z796 16),Z4364,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u94 Z1647 94),(R Z4882 u8 8),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u101 Z2740 101),(R Z6150 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3564,(R Z7143 u71 71),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4540 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5187 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2938 121),Z6598,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3811,(R Z7541 u104 104),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,Z7657,(R u1 Z9 1)⟩,⟨Z1134,(R Z4580 u36 36),Z1134,Z1134⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5323 u56 56),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2974 121),Z6688,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z192,Z4090,Z192,Z192⟩,⟨(R u94 Z1344 94),(R Z4714 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2336,(R Z5734 u56 56),Z2336,Z2336⟩,⟨Z3205,Z6869,Z3205,Z3205⟩⟩,⟨⟨Z621,Z4260,Z621,Z621⟩,⟨(R u94 Z1541 94),(R (R Z4816 u8 8) u36 36),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u52 Z2544 52),(R (R Z6029 u70 70) u71 71),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3339,(R (R Z7015 u70 70) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z922,(R Z4430 u36 36),Z922,Z922⟩,⟨Z1812,Z4914,Z1812,Z1812⟩,⟨Z2800,Z6378,Z2800,Z2800⟩,⟨Z3633,Z7318,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u8 8),(R (R Z7733 u98 98) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4614,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),(R Z5412 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6734 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4128,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R Z4751 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,(R Z5778 u36 36),Z2382,Z2382⟩,⟨Z3259,(R (R Z6896 u70 70) u71 71),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z686 16),Z4292,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1560 27),(R Z4838 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2597 52),(R (R Z6070 u70 70) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3388,(R Z7083 u71 71),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z967 91),Z4466,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R Z5084 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z6490,Z2841,Z2841⟩,⟨Z3691,Z7368,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z4004 u8 8),(R Z7761 u98 98),Z88⟩,⟨Z1234,Z4650,Z1234,Z1234⟩,⟨(R u108 Z2262 108),Z5473,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),Z6777,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4188,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1403 27),(R Z4771 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R Z5843 u56 56),Z2427,Z2427⟩,⟨(R Z3288 u56 56),(R Z6950 u70 70),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4328,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6100 u70 70),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3495,(R Z7117 u71 71),Z3495,Z3495⟩⟩,⟨⟨(R u52 Z1009 52),(R Z4514 u36 36),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1969 37),Z5159,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6561 u98 98),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,⟨Z3745,(R (R Z7523 u98 98) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4036 u8 8) u56 56),(R Z7805 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z1251,(R Z4680 u56 56),Z1251,Z1251⟩,⟨(R u37 Z2291 37),Z5506,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3183 u30 30),(R Z6839 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u91 Z554 91),Z4226,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1470 u30 30),(R (R Z4795 u8 8) u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2451 16),Z5976,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3305,(R (R (R Z6993 u70 70) u98 98) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z830,(R Z4382 u36 36),Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4886 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6164 u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3572,(R (R Z7149 u71 71) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4548,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2070 57),Z5213,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2942 121),(R Z6610 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3817,Z7552,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7662 u104 104),(R u1 Z16 1)⟩,⟨Z1148,(R Z4587 u36 36),Z1148,Z1148⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5359 u56 56),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2978 121),(R Z6715 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4098,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z4720 u56 56),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2345,(R Z5747 u56 56),Z2345,Z2345⟩,⟨Z3233,Z6875,Z3233,Z3233⟩⟩,⟨⟨(R Z642 u5 5),Z4268,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1545 94),(R (R Z4822 u8 8) u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 Z2557 52),(R Z6038 u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3353,(R Z7026 u70 70),Z3353,Z3353⟩⟩,⟨⟨Z929,Z4440,Z929,Z929⟩,⟨Z1817,(R Z5020 u36 36),Z1817,Z1817⟩,⟨Z2804,Z6392,Z2804,Z2804⟩,⟨Z3641,Z7338,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3983 u8 8),(R Z7739 u98 98),(R u65 Z33 65)⟩,⟨Z1201,Z4626,Z1201,Z1201⟩,⟨(R u108 Z2250 108),Z5445,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u52 Z3070 52),(R (R Z6740 u71 71) u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4150 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1390 91),(R Z4755 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z5783 u36 36) u56 56),Z2392,Z2392⟩,⟨Z3264,(R Z6918 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z4300 u56 56),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1570 27),(R Z4847 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z6078 u70 70),Z2632,Z2632⟩,⟨Z3437,(R Z7089 u71 71),Z3437,Z3437⟩⟩,⟨⟨(R u91 Z977 91),(R Z4476 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z5090,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2853,(R Z6534 u98 98),Z2853,Z2853⟩,⟨Z3708,(R Z7375 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4012 u8 8) u36 36),(R Z7770 u104 104),(R u1 Z101 1)⟩,⟨Z1239,(R Z4658 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2266 108),Z5479,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3142 121),(R Z6798 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4196,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1423 91),(R Z4776 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z5850,Z2432,Z2432⟩,⟨Z3293,(R Z6956 u70 70),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z780 16),Z4348,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1625 16),(R (R Z4867 u8 8) u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6130 u71 71) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3524,(R (R Z7132 u71 71) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z1027,Z4524,Z1027,Z1027⟩,⟨(R u37 Z1973 37),(R Z5174 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2929 57),(R Z6568 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3752,(R Z7529 u98 98),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z175,(R Z4044 u8 8),(R Z7810 u104 104),Z175⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4688,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R Z5550 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,(R Z6845 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z560,Z4234,Z560,Z560⟩,⟨(R Z1499 u85 85),(R (R Z4803 u8 8) u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2467 108),(R Z5992 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3310,(R (R Z6999 u70 70) u98 98),Z3310,Z3310⟩⟩,⟨⟨(R Z878 u85 85),Z4398,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4891 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6246,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3579,(R Z7160 u71 71),Z3579,Z3579⟩⟩,⟨⟨Z1095,(R Z4556 u36 36),Z1095,Z1095⟩,⟨(R u121 Z2102 121),Z5221,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R Z6621 u104 104),Z2946,Z2946⟩,⟨Z3825,Z7559,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7673,(R u65 Z21 65)⟩,⟨(R u21 Z1160 21),Z4596,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2188,(R Z5379 u36 36),Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R Z6722 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4106 u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),Z4728,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,(R Z5759 u36 36),Z2367,Z2367⟩,⟨Z3239,Z6883,Z3239,Z3239⟩⟩,⟨⟨Z665,(R Z4276 u36 36),Z665,Z665⟩,⟨(R u94 Z1549 94),(R Z4826 u8 8),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6047 u70 70),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3375,(R Z7034 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z933,Z4448,Z933,Z933⟩,⟨(R u37 Z1880 37),Z5066,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z6458,Z2824,Z2824⟩,⟨Z3649,(R Z7353 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u8 8),(R (R Z7745 u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z1212,(R Z4634 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2254 108),Z5453,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3097 108),Z6765,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u74 Z486 74),Z4164,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1394,(R Z4761 u8 8),Z1394,Z1394⟩,⟨Z2406,Z5796,Z2406,Z2406⟩,⟨Z3270,(R (R Z6924 u70 70) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z729 16),Z4308,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1584 91),(R Z4854 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),(R Z6082 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3446,(R Z7094 u71 71),Z3446,Z3446⟩⟩,⟨⟨Z985,Z4490,Z985,Z985⟩,⟨(R u101 Z1903 101),Z5099,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2857,(R Z6545 u98 98),Z2857,Z2857⟩,⟨Z3718,Z7390,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4020 u8 8),(R Z7775 u104 104),(R u65 Z117 65)⟩,⟨Z1243,Z4664,Z1243,Z1243⟩,⟨(R u108 Z2270 108),Z5488,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,(R Z6819 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z518 27),Z4207,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z4781 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,(R Z5857 u56 56),Z2437,Z2437⟩,⟨Z3297,(R Z6973 u70 70),Z3297,Z3297⟩⟩,⟨⟨(R u16 Z787 16),(R Z4356 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1636 94),(R Z4874 u8 8),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u101 Z2729 101),(R Z6136 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3546,(R (R Z7137 u71 71) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z1038 u116 116),Z4532,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1998 101),Z5181,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z6580,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3757,Z7536,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z184,Z4054,(R Z7817 u104 104),Z184⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4698,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5616 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3197 94),Z6850,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u74 Z593 74),Z4244,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1530 94),(R Z4807 u8 8),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u57 Z2493 57),(R Z5999 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3314,(R Z7004 u70 70),Z3314,Z3314⟩⟩,⟨⟨Z898,(R Z4408 u56 56),Z898,Z898⟩,⟨(R Z1737 u38 38),(R Z4897 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,Z6270,Z2790,Z2790⟩,⟨Z3596,(R Z7170 u71 71),Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1101 21),(R Z4564 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2117,(R Z5294 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2950 57),(R Z6626 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3840,(R (R Z7644 u98 98) u104 104),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7651 u98 98),(R u1 Z5 1)⟩,⟨Z1111,(R (R Z4574 u36 36) u56 56),Z1111,Z1111⟩,⟨(R (R Z2141 u10 10) u44 44),Z5315,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2955 57),Z6670,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z189,(R Z4082 u36 36),Z7848,Z189⟩,⟨(R (R Z1330 u10 10) u30 30),Z4708,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2325,(R Z5702 u56 56),Z2325,Z2325⟩,⟨(R u94 Z3202 94),(R Z6858 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4254,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u94 Z1538 94),(R Z4813 u8 8),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2532 121),Z6021,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3326,(R (R Z7011 u70 70) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z911,Z4420,Z911,Z911⟩,⟨(R Z1788 u36 36),(R Z4902 u8 8),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2795,(R Z6364 u98 98),Z2795,Z2795⟩,⟨Z3619,(R Z7312 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,Z7681,(R u65 Z26 65)⟩,⟨Z1183,(R Z4608 u56 56),Z1183,Z1183⟩,⟨(R u108 Z2200 108),Z5401,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6729 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104),Z4116,(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104),(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1382 91),(R Z4745 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2379,(R Z5774 u36 36),Z2379,Z2379⟩,⟨Z3252,(R (R Z6892 u70 70) u71 71),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z673 16),Z4286,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1554 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6066 u70 70),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3384,(R (R Z7060 u71 71) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z5081,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,Z6485,Z2837,Z2837⟩,⟨Z3670,(R Z7360 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3998 u8 8),(R Z7757 u98 98),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4644,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),(R Z5467 u36 36),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),Z6773,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4180,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1399 27),(R Z4768 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R Z5819 u56 56),Z2415,Z2415⟩,⟨Z3280,(R Z6931 u70 70),Z3280,Z3280⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4320,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2656 52),(R Z6094 u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3475,(R Z7113 u71 71),Z3475,Z3475⟩⟩,⟨⟨(R u52 Z1005 52),Z4504,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1960 37),Z5141,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2900,(R Z6557 u98 98),Z2900,Z2900⟩,⟨Z3737,Z7507,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4032 u8 8),Z7795,Z141⟩,⟨Z1248,Z4674,Z1248,Z1248⟩,⟨(R u37 Z2278 37),(R Z5503 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3180 u30 30),Z6826,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4216 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,(R Z4787 u8 8),Z1447,Z1447⟩,⟨(R u16 Z2445 16),(R Z5954 u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3302,(R Z6980 u70 70),Z3302,Z3302⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4366,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1650,(R Z4883 u8 8),Z1650,Z1650⟩,⟨Z2753,(R Z6152 u71 71),Z2753,Z2753⟩,⟨Z3566,(R Z7144 u71 71),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1046 21),Z4542,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5193,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z6600,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3813,(R Z7543 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,Z7658,(R u1 Z10 1)⟩,⟨(R u94 Z1136 94),(R Z4582 u36 36),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u74 Z2150 74),Z5326,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2975 121),Z6706,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z193,Z4092,Z193,Z193⟩,⟨(R u74 Z1347 74),(R Z4716 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2339,Z5735,Z2339,Z2339⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩,⟨⟨Z628,Z4262,Z628,Z628⟩,⟨(R u94 Z1542 94),(R Z4819 u8 8),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u52 Z2553 52),(R (R Z6030 u70 70) u71 71),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3341,(R Z7022 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z924,(R Z4432 u36 36),Z924,Z924⟩,⟨Z1813,Z4988,Z1813,Z1813⟩,⟨Z2801,Z6380,Z2801,Z2801⟩,⟨Z3635,(R Z7333 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u8 8),(R Z7735 u98 98),(R u65 Z30 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4616,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2207,(R Z5413 u56 56),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6736 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4140,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R Z4752 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2385,(R (R Z5779 u36 36) u56 56),Z2385,Z2385⟩,⟨Z3260,(R (R Z6898 u70 70) u71 71),Z3260,Z3260⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4294,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1564 27),(R Z4842 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2600 52),(R (R Z6071 u70 70) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3390,(R (R Z7085 u71 71) u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),Z5085,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2847,Z6491,Z2847,Z2847⟩,⟨Z3694,(R Z7371 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4006 u8 8),(R Z7762 u98 98),(R u1 Z89 1)⟩,⟨Z1235,Z4652,Z1235,Z1235⟩,⟨(R u108 Z2263 108),Z5474,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),Z6794,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4190,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1404 27),(R Z4772 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R Z5847 u56 56),Z2429,Z2429⟩,⟨(R Z3290 u56 56),(R (R Z6951 u70 70) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4332 u36 36),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1606,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1606,Z1606⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z6106 u71 71),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3496,(R (R Z7128 u71 71) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z1016,(R Z4516 u36 36),Z1016,Z1016⟩,⟨(R u37 Z1970 37),Z5165,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6562 u98 98),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,⟨Z3746,(R Z7525 u98 98),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4038 u8 8),(R Z7806 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨Z1253,Z4682,Z1253,Z1253⟩,⟨(R u37 Z2294 37),Z5507,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3184 u30 30),(R (R Z6840 u98 98) u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u91 Z555 91),Z4228,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1476 94),(R Z4799 u8 8),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u16 Z2455 16),Z5982,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3306,(R (R Z6995 u70 70) u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4384 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4887 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6166 u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3574,(R (R Z7150 u71 71) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4550,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z5216,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z6612 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3820,Z7554,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R Z7664 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1151 21),(R Z4588 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u74 Z2162 74),(R Z5376 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2979 121),(R Z6717 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4100,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1353 74),Z4722,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2348,(R Z5748 u56 56),Z2348,Z2348⟩,⟨Z3234,Z6876,Z3234,Z3234⟩⟩,⟨⟨(R Z643 u5 5),Z4270,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1546 94),(R Z4823 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2560,(R Z6040 u70 70),Z2560,Z2560⟩,⟨Z3359,(R Z7028 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z930,Z4442,Z930,Z930⟩,⟨(R u108 Z1853 108),(R Z5038 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2805,Z6393,Z2805,Z2805⟩,⟨Z3642,Z7340,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u8 8),(R Z7740 u98 98),(R u65 Z34 65)⟩,⟨Z1202,Z4628,Z1202,Z1202⟩,⟨(R u108 Z2251 108),Z5448,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3075 u44 44),(R Z6742 u71 71),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4152 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1391 91),(R Z4756 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,(R (R Z5784 u36 36) u56 56),Z2394,Z2394⟩,⟨Z3265,(R Z6920 u70 70),Z3265,Z3265⟩⟩,⟨⟨Z724,Z4302,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,(R Z6079 u70 70),Z2639,Z2639⟩,⟨Z3439,(R Z7090 u71 71),Z3439,Z3439⟩⟩,⟨⟨(R u91 Z979 91),Z4484,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z5093,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2854,(R Z6536 u98 98),Z2854,Z2854⟩,⟨Z3710,(R Z7376 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4014 u8 8),(R Z7771 u104 104),(R u1 Z103 1)⟩,⟨Z1240,(R Z4659 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2267 108),Z5480,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3143 121),Z6800,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4198,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1424 91),(R Z4777 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z5851,Z2433,Z2433⟩,⟨Z3294,(R Z6957 u70 70),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z781 16),Z4350,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),(R Z4869 u8 8),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6131 u71 71) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,(R (R Z7134 u71 71) u98 98),Z3525,Z3525⟩⟩,⟨⟨Z1029,Z4526,Z1029,Z1029⟩,⟨(R u37 Z1974 37),Z5177,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2930 121),(R Z6570 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3753,(R Z7530 u98 98),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z177,(R Z4046 u8 8),(R Z7811 u104 104),Z177⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4690,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),(R Z5568 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3193 94),(R Z6846 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z565,(R Z4238 u56 56),Z565,Z565⟩,⟨(R u94 Z1527 94),(R Z4804 u8 8),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2473 108),Z5994,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3311,(R (R Z7000 u70 70) u98 98),Z3311,Z3311⟩⟩,⟨⟨Z883,Z4400,Z883,Z883⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4892 u8 8),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2781,(R Z6254 u98 98),Z2781,Z2781⟩,⟨Z3589,(R Z7161 u71 71),Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1096 21),(R Z4558 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2106 121),Z5228,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R Z6622 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3833,Z7564,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7675,(R u65 Z22 65)⟩,⟨(R u21 Z1162 21),Z4598,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2193 u44 44),(R Z5381 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,(R (R Z6723 u70 70) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4108 u56 56),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),Z4730,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,(R Z5760 u36 36),Z2371,Z2371⟩,⟨Z3240,(R (R Z6885 u70 70) u71 71),Z3240,Z3240⟩⟩,⟨⟨Z666,Z4278,Z666,Z666⟩,⟨(R u94 Z1550 94),(R Z4827 u8 8),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2589 u116 116),(R Z6048 u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,(R Z7035 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R u37 Z1885 37),(R Z5069 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2827 u56 56),(R Z6462 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3661,(R (R Z7354 u98 98) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3992 u8 8),(R (R Z7746 u98 98) u104 104),(R u1 Z39 1)⟩,⟨(R Z1222 u8 8),(R Z4636 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2255 108),Z5461,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),Z6767,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z488 74),Z4166,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),(R Z4762 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,(R Z5798 u56 56),Z2407,Z2407⟩,⟨Z3271,(R Z6926 u70 70),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z732 16),Z4310,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1585 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2645 u116 116),(R Z6084 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3449,(R (R Z7108 u71 71) u98 98),Z3449,Z3449⟩⟩,⟨⟨Z989,Z4494,Z989,Z989⟩,⟨(R u101 Z1904 101),Z5100,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2858,(R Z6546 u98 98),Z2858,Z2858⟩,⟨Z3719,(R Z7502 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u8 8),Z7782,(R u65 Z118 65)⟩,⟨Z1244,Z4666,Z1244,Z1244⟩,⟨(R u108 Z2271 108),(R Z5490 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z6820,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z522 27),Z4208,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),(R Z4782 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,(R Z5863 u56 56),Z2438,Z2438⟩,⟨Z3298,(R (R Z6974 u70 70) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z789 16),Z4358,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1641,(R Z4876 u8 8),Z1641,Z1641⟩,⟨(R u101 Z2732 101),(R (R Z6138 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3547,(R Z7139 u71 71),Z3547,Z3547⟩⟩,⟨⟨(R Z1039 u116 116),Z4534,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5183 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2934 121),Z6584,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3763,Z7537,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z185,Z4058,Z7834,Z185⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4700,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z5671 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,Z6853,Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4246,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u94 Z1532 94),(R (R Z4809 u8 8) u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2516 121),(R Z6000 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3315,(R Z7006 u70 70),Z3315,Z3315⟩⟩,⟨⟨Z901,Z4410,Z901,Z901⟩,⟨Z1765,(R (R Z4898 u8 8) u56 56),Z1765,Z1765⟩,⟨Z2791,Z6272,Z2791,Z2791⟩,⟨Z3613,(R Z7171 u71 71),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1102 21),(R Z4566 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2122,(R Z5299 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2951 57),(R Z6628 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3841,(R Z7646 u98 98),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R Z7652 u104 104),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z4576 u36 36) u56 56),Z1114,Z1114⟩,⟨(R (R Z2143 u10 10) u44 44),Z5318,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),Z6672,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z190,(R Z4084 u36 36),Z190,Z190⟩,⟨(R Z1331 u10 10),(R Z4710 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2329,(R Z5703 u56 56),Z2329,Z2329⟩,⟨(R u94 Z3203 94),(R Z6860 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u108 Z611 108),Z4256,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1539 94),(R Z4814 u8 8),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2537,Z6026,Z2537,Z2537⟩,⟨Z3331,(R (R Z7013 u70 70) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z913,Z4426,Z913,Z913⟩,⟨Z1799,(R Z4903 u8 8),Z1799,Z1799⟩,⟨Z2796,(R Z6370 u104 104),Z2796,Z2796⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3891,Z7685,(R u65 Z27 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4610,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2201 108),(R Z5404 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6730 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z4120,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4746 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2380,(R (R Z5775 u36 36) u56 56),Z2380,Z2380⟩,⟨Z3257,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z675 16),Z4288,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1558 27),(R Z4835 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,(R Z6068 u70 70),Z2594,Z2594⟩,⟨Z3385,(R Z7065 u71 71),Z3385,Z3385⟩⟩,⟨⟨(R u27 Z954 27),Z4462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),Z5082,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z6488,Z2839,Z2839⟩,⟨Z3689,(R Z7361 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4000 u8 8),(R Z7758 u98 98),(R u65 Z64 65)⟩,⟨Z1232,Z4646,Z1232,Z1232⟩,⟨(R u108 Z2260 108),(R Z5471 u36 36),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),Z6774,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4182,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1400 27),(R Z4769 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2416,Z5829,Z2416,Z2416⟩,⟨Z3283,(R Z6947 u70 70),Z3283,Z3283⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4324,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2662 52),(R Z6096 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3488,(R Z7115 u71 71),Z3488,Z3488⟩⟩,⟨⟨(R u52 Z1007 52),Z4506,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1961 37),(R (R Z5153 u36 36) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6558 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3742,Z7509,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4034 u8 8) u56 56),Z7796,(R Z162 u8 8)⟩,⟨Z1249,Z4676,Z1249,Z1249⟩,⟨(R u37 Z2284 37),(R Z5504 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3181 u30 30),Z6827,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u91 Z548 91),Z4222,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u21 Z1461 21),(R (R Z4789 u8 8) u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2449,(R Z5958 u71 71),Z2449,Z2449⟩,⟨Z3303,(R Z6981 u70 70),Z3303,Z3303⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4368,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1657 u80 80),(R Z4884 u8 8),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2762,(R Z6158 u71 71),Z2762,Z2762⟩,⟨Z3569,(R (R Z7146 u71 71) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u21 Z1051 21),Z4544,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5204 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R Z6606 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3814,(R Z7544 u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,Z7659,(R u1 Z11 1)⟩,⟨(R u94 Z1139 94),(R Z4584 u36 36),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2155 108),Z5333,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),Z6709,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4094,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z4718 u56 56),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2341,Z5736,Z2341,Z2341⟩,⟨Z3219,Z6872,Z3219,Z3219⟩⟩,⟨⟨(R Z639 u5 5),Z4264,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u94 Z1543 94),(R Z4820 u8 8),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 Z2554 52),(R (R Z6031 u70 70) u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3351,(R Z7024 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z925,Z4434,Z925,Z925⟩,⟨Z1814,Z5005,Z1814,Z1814⟩,⟨Z2802,Z6384,Z2802,Z2802⟩,⟨Z3637,(R Z7335 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3980 u8 8),(R Z7736 u98 98),(R u65 Z31 65)⟩,⟨(R Z1199 u71 71),Z4622,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2211,(R Z5414 u56 56),Z2211,Z2211⟩,⟨Z3052,(R (R Z6738 u71 71) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z4753 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R Z5780 u36 36),Z2388,Z2388⟩,⟨Z3262,(R (R Z6899 u70 70) u71 71),Z3262,Z3262⟩⟩,⟨⟨(R u74 Z704 74),Z4296,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1565 27),(R (R Z4845 u8 8) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2601 52),(R (R Z6072 u70 70) u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3432,(R Z7086 u71 71),Z3432,Z3432⟩⟩,⟨⟨(R u91 Z971 91),Z4470,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z5086,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2850,Z6492,Z2850,Z2850⟩,⟨Z3696,(R Z7372 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u8 8),(R Z7766 u98 98),(R u1 Z92 1)⟩,⟨Z1236,Z4654,Z1236,Z1236⟩,⟨(R u108 Z2264 108),Z5475,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z6796 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4192,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1421 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R Z5848 u56 56),Z2430,Z2430⟩,⟨Z3291,(R Z6953 u70 70),Z3291,Z3291⟩⟩,⟨⟨(R Z776 u71 71),Z4342,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u16 Z1616 16),(R (R Z4865 u8 8) u36 36),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2700,(R Z6114 u71 71),Z2700,Z2700⟩,⟨Z3517,(R (R (R Z7129 u71 71) u98 98) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z1018,Z4520,Z1018,Z1018⟩,⟨(R u37 Z1971 37),Z5171,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R Z6564 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3749,(R Z7526 u98 98),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4040 u8 8),(R Z7807 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1254,Z4684,Z1254,Z1254⟩,⟨(R u37 Z2296 37),Z5508,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3186,(R Z6842 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z557 91),Z4230,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1477 94),(R Z4801 u8 8),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u108 Z2462 108),Z5984,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3307,(R (R Z6996 u70 70) u98 98),Z3307,Z3307⟩⟩,⟨⟨(R u65 Z859 65),Z4394,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4888 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6168 u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3575,(R (R Z7151 u71 71) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4552,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z5218 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z6618 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3823,Z7555,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R Z7665 u104 104),(R u65 Z19 65)⟩,⟨(R u21 Z1152 21),Z4592,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,(R Z5377 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R Z6719 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4102,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1365 27),Z4724,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2351 u38 38),(R Z5749 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3236,Z6881,Z3236,Z3236⟩⟩,⟨⟨(R Z644 u5 5),Z4272,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u94 Z1547 94),(R Z4824 u8 8),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2574,(R Z6045 u70 70),Z2574,Z2574⟩,⟨Z3372,(R Z7029 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z931,Z4444,Z931,Z931⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5058,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2806,Z6400,Z2806,Z2806⟩,⟨Z3644,Z7341,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z3986 u8 8),(R (R Z7742 u98 98) u104 104),Z35⟩,⟨Z1203,Z4630,Z1203,Z1203⟩,⟨(R u108 Z2252 108),(R Z5450 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3090 108),(R Z6745 u71 71),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),(R (R Z4758 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R (R Z5785 u36 36) u56 56),Z2401,Z2401⟩,⟨Z3267,(R (R Z6922 u70 70) u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z726 16),Z4304,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1572 27),(R Z4852 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),(R Z6080 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3441,(R Z7092 u71 71),Z3441,Z3441⟩⟩,⟨⟨(R u91 Z980 91),Z4486,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z5095,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,(R (R Z6538 u98 98) u104 104),Z2855,Z2855⟩,⟨Z3713,Z7383,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u8 8),(R Z7773 u104 104),(R u1 Z104 1)⟩,⟨Z1241,(R Z4660 u56 56),Z1241,Z1241⟩,⟨(R u108 Z2268 108),Z5482,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),Z6803,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4200,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1425 91),(R Z4778 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z5852,Z2434,Z2434⟩,⟨Z3295,(R Z6958 u70 70),Z3295,Z3295⟩⟩,⟨⟨(R u16 Z783 16),Z4352,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1628 u30 30),(R Z4870 u8 8),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6132 u71 71) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3539,(R (R Z7135 u71 71) u98 98),Z3539,Z3539⟩⟩,⟨⟨Z1036,Z4528,Z1036,Z1036⟩,⟨(R u101 Z1995 101),Z5178,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R Z6572 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3754,(R Z7531 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z180,(R Z4048 u8 8),(R Z7815 u104 104),Z180⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4692,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),(R Z5573 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3194 94),(R Z6847 u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4240 u56 56),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u94 Z1528 94),(R Z4805 u8 8),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5997 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3312,(R (R Z7001 u70 70) u104 104),Z3312,Z3312⟩⟩,⟨⟨Z894,Z4402,Z894,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4893 u8 8),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2783,Z6260,Z2783,Z2783⟩,⟨Z3591,(R Z7164 u71 71),Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1098 21),(R Z4560 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2109 121),(R Z5271 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),(R Z6623 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3835,Z7565,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7677,(R u65 Z23 65)⟩,⟨(R u21 Z1164 21),Z4600,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2194 u44 44),Z5383,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6725 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4110,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),Z4732,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,(R Z5767 u36 36),Z2376,Z2376⟩,⟨Z3245,(R (R Z6887 u70 70) u71 71),Z3245,Z3245⟩⟩,⟨⟨Z669,Z4280,Z669,Z669⟩,⟨(R u94 Z1551 94),(R (R Z4828 u8 8) u36 36),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6054 u70 70),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3378,(R Z7054 u71 71),Z3378,Z3378⟩⟩,⟨⟨Z935,(R Z4454 u56 56),Z935,Z935⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5072,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2829 u56 56),Z6470,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3663,(R Z7356 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u8 8),(R (R Z7747 u98 98) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4638,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z5462,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,(R Z6769 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z491 74),Z4168,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1396 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2408,Z5805,Z2408,Z2408⟩,⟨Z3274,(R Z6927 u70 70),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z733 16),Z4312,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),(R Z4856 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,(R Z6090 u70 70),Z2646,Z2646⟩,⟨Z3469,(R Z7109 u71 71),Z3469,Z3469⟩⟩,⟨⟨(R u52 Z999 52),(R Z4498 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1939 101),Z5101,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2887,(R Z6548 u98 98),Z2887,Z2887⟩,⟨Z3722,Z7503,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u8 8),Z7785,(R u65 Z129 65)⟩,⟨Z1245,Z4668,Z1245,Z1245⟩,⟨(R u108 Z2272 108),Z5492,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3161,(R Z6821 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R u27 Z531 27),Z4210,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R Z4783 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2439 16),(R Z5869 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3299,(R Z6976 u70 70),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z790 16),Z4360,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u94 Z1643 94),(R (R Z4879 u8 8) u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u101 Z2734 101),(R (R Z6140 u71 71) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,(R Z7140 u71 71),Z3550,Z3550⟩⟩,⟨⟨(R Z1040 u116 116),Z4536,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5184,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),Z6590,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3799,Z7538,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z186,Z4060,Z7835,Z186⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4702,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R Z5676 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3199 94),Z6854,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u108 Z600 108),Z4248,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1533 94),(R Z4810 u8 8),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2519 121),Z6006,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3316,(R Z7007 u70 70),Z3316,Z3316⟩⟩,⟨⟨Z906,Z4412,Z906,Z906⟩,⟨Z1785,(R (R Z4899 u8 8) u56 56),Z1785,Z1785⟩,⟨Z2792,Z6282,Z2792,Z2792⟩,⟨Z3614,(R Z7172 u71 71),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1105 21),(R Z4568 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2134,(R Z5307 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2952 57),Z6654,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3854,(R Z7647 u98 98),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7654,(R u1 Z7 1)⟩,⟨(R u94 Z1132 94),(R Z4578 u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 Z2144 108),Z5319,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2973 121),Z6684,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨(R (R Z1332 u10 10) u30 30),(R Z4712 u56 56),(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨Z2335,(R Z5716 u36 36),Z2335,Z2335⟩,⟨(R u94 Z3204 94),(R Z6861 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨(R u94 Z1540 94),(R Z4815 u8 8),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2541,Z6028,Z2541,Z2541⟩,⟨Z3337,(R (R Z7014 u70 70) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z918,Z4428,Z918,Z918⟩,⟨Z1811,Z4910,Z1811,Z1811⟩,⟨Z2797,(R Z6372 u104 104),Z2797,Z2797⟩,⟨Z3632,Z7317,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3974 u8 8),Z7686,(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),Z4612,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2203 108),(R Z5408 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6732 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104),Z4124,(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104),(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4748 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2381,(R Z5776 u36 36),Z2381,Z2381⟩,⟨Z3258,(R (R Z6895 u70 70) u71 71),Z3258,Z3258⟩⟩,⟨⟨Z680,Z4290,Z680,Z680⟩,⟨(R u27 Z1559 27),(R Z4837 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2595 52),(R (R Z6069 u70 70) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3386,(R Z7066 u71 71),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z964 91),Z4464,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1893 101),Z5083,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2840,Z6489,Z2840,Z2840⟩,⟨Z3690,(R Z7362 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4002 u8 8),(R Z7760 u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1233,Z4648,Z1233,Z1233⟩,⟨(R u108 Z2261 108),(R Z5472 u36 36),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),Z6776,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4184,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),(R Z4770 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,Z5841,Z2418,Z2418⟩,⟨(R Z3285 u56 56),(R (R Z6949 u70 70) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4326,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z6098 u70 70),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3491,(R Z7116 u71 71),Z3491,Z3491⟩⟩,⟨⟨(R u52 Z1008 52),Z4512,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1962 37),(R Z5156 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6559 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨Z3743,(R Z7522 u98 98),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4035 u8 8) u56 56),(R Z7803 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1250,(R Z4678 u56 56),Z1250,Z1250⟩,⟨(R u37 Z2285 37),(R Z5505 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3182 u30 30),Z6828,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u91 Z550 91),Z4224,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1467 21),(R Z4792 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u16 Z2450 16),Z5966,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3304,(R (R Z6992 u70 70) u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4380,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1659,(R (R Z4885 u8 8) u56 56),Z1659,Z1659⟩,⟨Z2771,(R Z6162 u71 71),Z2771,Z2771⟩,⟨Z3570,(R (R Z7147 u71 71) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u21 Z1057 21),Z4546,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2067 57),(R Z5212 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),(R Z6608 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3816,(R Z7545 u104 104),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7661 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4586 u36 36),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5341,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2977 121),(R (R Z6713 u70 70) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4096,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u94 Z1351 94),(R Z4719 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2342,Z5737,Z2342,Z2342⟩,⟨Z3232,Z6873,Z3232,Z3232⟩⟩,⟨⟨(R Z640 u5 5),Z4266,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1544 94),(R Z4821 u8 8),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 Z2555 52),(R (R Z6032 u70 70) u71 71),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3352,(R Z7025 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z927,Z4436,Z927,Z927⟩,⟨Z1815,(R (R Z5017 u36 36) u56 56),Z1815,Z1815⟩,⟨Z2803,Z6390,Z2803,Z2803⟩,⟨Z3639,Z7337,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u8 8),(R Z7738 u98 98),(R u65 Z32 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4624,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2222,(R Z5439 u56 56),Z2222,Z2222⟩,⟨(R u52 Z3063 52),(R Z6739 u71 71),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4148,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1389 91),(R Z4754 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,(R Z5782 u36 36),Z2389,Z2389⟩,⟨Z3263,(R (R Z6900 u70 70) u71 71),Z3263,Z3263⟩⟩,⟨⟨(R u94 Z707 94),(R Z4298 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1566 27),(R Z4846 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2604 52),(R Z6077 u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3433,(R (R Z7087 u71 71) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1897 101),Z5088,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2852,(R Z6533 u98 98),Z2852,Z2852⟩,⟨Z3707,(R Z7374 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4010 u8 8) u36 36),(R Z7767 u98 98),(R u1 Z99 1)⟩,⟨Z1237,Z4656,Z1237,Z1237⟩,⟨(R u108 Z2265 108),Z5478,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),Z6797,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4194,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1422 91),(R Z4775 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R Z5849 u56 56),Z2431,Z2431⟩,⟨Z3292,(R Z6954 u70 70),Z3292,Z3292⟩⟩,⟨⟨(R u16 Z778 16),Z4346,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1623 16),(R (R Z4866 u8 8) u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u37 Z2703 37),(R Z6122 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3519,(R (R Z7131 u71 71) u98 98),Z3519,Z3519⟩⟩,⟨⟨Z1026,Z4522,Z1026,Z1026⟩,⟨(R u37 Z1972 37),Z5172,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2924 57),(R Z6566 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3750,(R Z7528 u98 98),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z174,(R Z4042 u8 8),(R Z7809 u104 104),Z174⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4686,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,Z5529,Z2299,Z2299⟩,⟨(R u94 Z3188 94),(R Z6843 u98 98),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u91 Z558 91),Z4232,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1483 94),(R Z4802 u8 8),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2464,(R Z5990 u98 98),Z2464,Z2464⟩,⟨Z3308,(R (R Z6998 u70 70) u98 98),Z3308,Z3308⟩⟩,⟨⟨(R u65 Z866 65),Z4396,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4890 u8 8) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2778 u38 38),Z6238,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,(R Z7158 u71 71),Z3578,Z3578⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4554 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5219,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R Z6620 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3824,Z7556,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7666 u104 104),(R u65 Z20 65)⟩,⟨Z1158,Z4594,Z1158,Z1158⟩,⟨Z2181,(R (R Z5378 u36 36) u56 56),Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R (R Z6721 u70 70) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4104,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1372 27),Z4726,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2353 u38 38),(R (R Z5757 u36 36) u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3237,Z6882,Z3237,Z3237⟩⟩,⟨⟨Z647,(R Z4274 u36 36),Z647,Z647⟩,⟨(R u94 Z1548 94),(R Z4825 u8 8),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2585,(R Z6046 u70 70),Z2585,Z2585⟩,⟨Z3373,(R Z7030 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4446,Z932,Z932⟩,⟨(R u37 Z1879 37),Z5065,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2821,(R Z6454 u98 98),Z2821,Z2821⟩,⟨Z3645,Z7342,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u8 8),(R (R Z7743 u98 98) u104 104),(R u1 Z36 1)⟩,⟨Z1206,Z4632,Z1206,Z1206⟩,⟨(R u108 Z2253 108),Z5451,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3094 108),(R Z6746 u71 71),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R Z4759 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,(R Z5788 u36 36),Z2404,Z2404⟩,⟨Z3268,(R Z6923 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z728 16),Z4306,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1580 91),(R Z4853 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),(R Z6081 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3443,(R Z7093 u71 71),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z982 91),Z4488,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1902 101),(R Z5098 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2856,(R (R Z6540 u98 98) u104 104),Z2856,Z2856⟩,⟨Z3716,Z7387,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u8 8),(R Z7774 u104 104),(R u65 Z116 65)⟩,⟨Z1242,Z4662,Z1242,Z1242⟩,⟨(R u108 Z2269 108),Z5485,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),Z6805,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨(R u91 Z1426 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z5853 u56 56),Z2435,Z2435⟩,⟨Z3296,(R (R Z6972 u70 70) u98 98),Z3296,Z3296⟩⟩,⟨⟨(R u16 Z784 16),(R Z4354 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1634 94),(R Z4871 u8 8),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6134 u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3545,(R (R Z7136 u71 71) u98 98),Z3545,Z3545⟩⟩,⟨⟨(R Z1037 u116 116),Z4530,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1996 101),Z5180,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),Z6578,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3756,Z7533,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z181,Z4052,(R Z7816 u104 104),Z181⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4696 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),(R Z5582 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,(R Z6848 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4242,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1529 94),(R Z4806 u8 8),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u57 Z2490 57),(R Z5998 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3313,(R Z7003 u70 70),Z3313,Z3313⟩⟩,⟨⟨Z896,(R Z4406 u56 56),Z896,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4895 u8 8),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2784,(R Z6262 u104 104),Z2784,Z2784⟩,⟨Z3593,(R Z7165 u71 71),Z3593,Z3593⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4562 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2112,(R Z5276 u36 36),Z2112,Z2112⟩,⟨(R u57 Z2949 57),(R Z6624 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3837,(R Z7643 u98 98),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,Z7679,(R u65 Z24 65)⟩,⟨Z1173,Z4602,Z1173,Z1173⟩,⟨(R u108 Z2197 108),(R Z5386 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6726 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z326 u5 5),Z4112,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1380 91),(R Z4736 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2377,(R (R Z5770 u36 36) u56 56),Z2377,Z2377⟩,⟨Z3246,(R (R Z6889 u70 70) u71 71),Z3246,Z3246⟩⟩,⟨⟨Z670,Z4282,Z670,Z670⟩,⟨(R u94 Z1552 94),(R Z4829 u8 8),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6062 u70 70) u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3380,(R Z7056 u71 71),Z3380,Z3380⟩⟩,⟨⟨Z936,(R Z4456 u56 56),Z936,Z936⟩,⟨(R u101 Z1889 101),Z5073,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),Z6474,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3666,(R Z7357 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u8 8),(R Z7754 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4640,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2257 108),Z5463,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),Z6770,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4176 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1397 27),(R Z4765 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,(R Z5811 u56 56),Z2411,Z2411⟩,⟨Z3276,(R Z6929 u70 70),Z3276,Z3276⟩⟩,⟨⟨Z739,Z4314,Z739,Z739⟩,⟨(R u91 Z1590 91),(R Z4857 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2649 52),(R Z6092 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3470,(R (R Z7110 u71 71) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z1001,(R Z4500 u56 56),Z1001,Z1001⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R Z5111 u56 56),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2889,(R Z6550 u98 98),Z2889,Z2889⟩,⟨Z3724,(R Z7504 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4026 u8 8),Z7786,(R u65 Z130 65)⟩,⟨Z1246,Z4670,Z1246,Z1246⟩,⟨(R u108 Z2275 108),Z5496,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3172,Z6823,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R Z4784 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R Z5870 u56 56),Z2443,Z2443⟩,⟨Z3300,(R Z6977 u70 70),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z793 16),Z4362,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u94 Z1645 94),(R Z4880 u8 8),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u101 Z2738 101),(R Z6146 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3563,(R Z7142 u71 71),Z3563,Z3563⟩⟩,⟨⟨(R Z1041 u116 116),(R Z4538 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5186,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2936 121),Z6593,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3810,(R Z7540 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z187,Z4078,Z7836,Z187⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R Z5689 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u94 Z3200 94),Z6855,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u74 Z605 74),Z4250,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1536 94),(R Z4811 u8 8),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2523 121),Z6010,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3317,(R Z7008 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z908,Z4414,Z908,Z908⟩,⟨(R Z1786 u36 36),(R (R Z4900 u8 8) u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2793,Z6285,Z2793,Z2793⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩,⟨⟨Z1107,(R Z4570 u36 36),Z1107,Z1107⟩,⟨(R Z2138 u44 44),(R Z5308 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2953 57),Z6656,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3858,(R Z7649 u98 98),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33784 ok33784)
