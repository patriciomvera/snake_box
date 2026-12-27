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
private def s27367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106659448) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 131952670801960) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 990900781685899334) (lf 16443482325) (lf 16443482325)) (lf 2023639)) (node (node (lf 147337511018500) (lf 1135014319085289502) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 8412426952121298173980) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 8707601870102859120652) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841377)) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 12550774941) (lf 1144046258022760488) (lf 12550774941) (lf 12550774941)) (node (lf 129757741858980) (lf 891797393312874522) (lf 129757741858980) (lf 129757741858980)) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 1035951072684589152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 98415418146824) (lf 5436399685) (lf 5436399685)) (node (lf 140203907735727) (lf 120952453726276) (lf 140203907735727) (lf 140203907735727)) (lf 3342687))) (node (node (node (lf 1138823) (lf 1026904287253135384) (lf 1138823) (lf 1138823)) (node (lf 7449485359) (lf 810743600102408238) (lf 7449485359) (lf 7449485359)) (node (lf 14430036119) (lf 999920075568562268) (lf 14430036119) (lf 14430036119)) (lf 17114816699)) (node (node (lf 96766755176584) (lf 1008913530189774888) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564857) (lf 8265105201110486532124) (lf 1564857) (lf 1564857)) (node (lf 105785658223678075989245982) (lf 8781541968785162420236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304358969569)) (node (node (lf 51129237069837) (lf 1116994971498381370) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135009372759752860) (lf 9150422825756193669166) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 991335) (lf 8117360116132747804708) (lf 991335) (lf 991335)) (lf 3309873)) (node (node (lf 8412490009117514285188) (lf 1135032459752079460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794253) (lf 1062947927746248716) (lf 1794253) (lf 1794253)) (node (lf 1153054011731837104) (lf 1062958370958999622) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 1008911879311720512) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159665344664) (lf 738665111048454152) (lf 123159665344664) (lf 123159665344664)) (lf 141304224719085)) (node (node (lf 12147990681) (lf 878304193461829676) (lf 12147990681) (lf 12147990681)) (node (lf 3825639465) (lf 1080958479172468766) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 1062939679260966926) (lf 6510338129) (lf 6510338129)) (lf 9482770506747171700928)) (node (node (lf 52228882915343) (lf 1135012668542779456) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9150611986836148224064) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 1071946878650286116) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 8486285992611741450374) (lf 1135043454868357240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137707148) (lf 98416626008090) (lf 129757137707148) (lf 129757137707148)) (lf 1859795) (lf 3309953))) (node (node (node (lf 2751668233) (lf 878300893987373086) (lf 2751668233) (lf 2751668233)) (node (lf 106114751766673) (lf 1144037460319125600) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070931) (lf 999873890375827464) (lf 14967070931) (lf 14967070931)) (lf 115457138711701987074490430)) (node (node (lf 10671562903) (lf 878300895061114926) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 8412499016312405999656) (lf 16711622825) (lf 16711622825)) (node (lf 15772475619) (lf 120952453726222) (lf 15772475619) (lf 15772475619)) (lf 3293453)) (node (node (lf 6509797401) (lf 1144030866671910996) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231119024) (lf 1080990369707769956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9298240007368016167116) (lf 9445624775231123537968) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424597)) (node (node (lf 828759099802157192) (lf 756691608480841758) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5839167571) (lf 98418102501424) (lf 5839167571) (lf 5839167571)) (lf 16712114389) (lf 102264246198330)))) (node (node (node (node (lf 155655) (lf 139647641542782) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 783720902826508332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 120952453726259) (lf 1761367) (lf 1761367)) (lf 17249018041)) (node (node (lf 6346382602072256233604) (lf 783718703467708456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716797751741530148) (lf 6346436651858344083484) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298167940976811344028) (lf 8117360102938608271372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023611969)) (node (node (lf 10404368998033204142098) (lf 131954483036212) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953493661) (lf 9150422824656682041388) (lf 12953493661) (lf 12953493661)) (node (lf 1892455) (lf 1062934181703090202) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 95119098552483) (lf 1117015865977405536) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436399625) (lf 1062947927477813256) (lf 5436399625) (lf 5436399625)) (node (lf 9372026984762366017710) (lf 140746078945348) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260781))) (node (node (node (lf 1204363) (lf 131951597019160) (lf 1204363) (lf 1204363)) (node (lf 7449468943) (lf 1026916382216585262) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 1062971569863491678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889492573)) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 1080987066340999196) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 1071933684510752780) (lf 140202699579551) (lf 140202699579551)) (lf 141304358772929)) (node (node (lf 14832345243) (lf 954870336271843392) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 9150620984139798331438) (lf 4362592303) (lf 4362592303)) (node (lf 8120999977) (lf 990882084149559332) (lf 8120999977) (lf 8120999977)) (lf 3506485)) (node (node (lf 3154452519) (lf 131956831510630) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 98417296834574) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 999920069864292432) (lf 958547) (lf 958547)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1026927927893983260) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381414440) (lf 1135012668878323776) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 136354475966616) (lf 792708306576998408) (lf 136354475966616) (lf 136354475966616)) (lf 17249050861)) (node (node (lf 14295670941) (lf 1008900880973979692) (lf 14295670941) (lf 14295670941)) (node (lf 4362543129) (lf 8264979101420431556638) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 999895880608120846) (lf 8657838173) (lf 8657838173)) (lf 9482761497348356702400)) (node (node (lf 122056462254230) (lf 963886881576763476) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325167) (lf 8412724220483030745172) (lf 17114325167) (lf 17114325167)) (node (lf 1639370194860933164) (lf 9445795905419894161444) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293509)) (node (node (lf 2751766537) (lf 1144052853146370172) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 990890334647713818) (lf 7449747535) (lf 7449747535)) (lf 2007157) (lf 107212853870620))) (node (node (node (lf 92919001325701) (lf 878307491057238046) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607913) (lf 1135032460087623780) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846119067) (lf 8191345235418162102280) (lf 16846119067) (lf 16846119067)) (lf 141304358985919)) (node (node (lf 14429642899) (lf 1026916381881040942) (lf 14429642899) (lf 14429642899)) (node (lf 8254873627) (lf 8265096200508301541416) (lf 8254873627) (lf 8254873627)) (node (lf 1876069) (lf 140746078945294) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 1297089473536049180) (lf 1035945571368353878) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1728707) (lf 1135039062928752742) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 1071953475720052784) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599)) (node (node (lf 1342130966160048162) (lf 963857191340261406) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430134419) (lf 135802974158916) (lf 14430134419) (lf 14430134419)) (lf 16980549813) (lf 116557897359444)))) (node (node (node (node (lf 548883) (lf 756688309610414104) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 954857688666898476) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 122057803939920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615723)) (node (node (lf 1215997190170861574) (lf 837761898996252712) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443187381) (lf 9297915703657241051164) (lf 16443187381) (lf 16443187381)) (node (lf 1826911) (lf 891789696731480076) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 6862900449933387776138) (lf 1144021519816441908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980123805) (lf 9150548925446248644652) (lf 16980123805) (lf 16980123805)) (node (lf 1108016365720846534) (lf 999883785980477466) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162411)) (node (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 565257) (lf 806234502648332300) (lf 565257) (lf 565257)) (node (lf 9372022478413690945710) (lf 1062971565098647620) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309935))) (node (node (node (lf 1597587) (lf 1134990678310223896) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410598) (lf 1135002773273673774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711950551) (lf 8117197971152999383048) (lf 16711950551) (lf 16711950551)) (lf 14020088513050675347548)) (node (node (lf 1728659) (lf 1116999921246863400) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 1080990364875931676) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 8781650055176219508748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224686305)) (node (node (lf 1286285) (lf 1026926277485690944) (lf 1286285) (lf 1286285)) (node (lf 8523341883) (lf 1080990366889197626) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 1153011673150816292) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 12013142030) (lf 1925315) (lf 1925315)) (node (lf 2007251) (lf 1062971565098647632) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 4764852231) (lf 4764852231)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 6241869851) (lf 990866690986770440) (lf 6241869851) (lf 6241869851)) (lf 16980549853)) (node (node (lf 954862087250788484) (lf 131952939196460) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526453) (lf 6420241649148895789096) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 120952453627918) (lf 17248821471) (lf 17248821471)) (lf 3514795)) (node (node (lf 999903581552459926) (lf 1026937276360065108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 1135039061720793172) (lf 8657575985) (lf 8657575985)) (node (lf 139104396091621) (lf 999895880608284720) (lf 139104396091621) (lf 139104396091621)) (lf 3260747)) (node (node (lf 101716705222821) (lf 774704907478728732) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302181903) (lf 135800692441124) (lf 5302181903) (lf 5302181903)) (lf 8121131061) (lf 92368641548328))) (node (node (node (lf 756683911430455428) (lf 1026907585788018718) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855234388183685070992) (lf 1135043455203901560) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555767837) (lf 693631312992616460) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824383)) (node (node (lf 7895918115861830975622) (lf 1116988374428614702) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 9298167911833444024360) (lf 16845856923) (lf 16845856923)) (node (lf 7315693605) (lf 792718201376342042) (lf 7315693605) (lf 7315693605)) (lf 3522835)) (node (node (lf 15235063971) (lf 1117010368419266646) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 806221308240166920) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 9445723854422925869104) (lf 69826438291503) (lf 69826438291503)) (lf 3195229)) (node (node (lf 1417261) (lf 1134993977180651550) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 135804450734148) (lf 64327672045637) (lf 64327672045637)) (lf 9298276040562678857908) (lf 123154967126112)))) (node (node (node (node (lf 1138821) (lf 954870333587488792) (lf 1138821) (lf 1138821)) (node (lf 15906218125) (lf 131952939237420) (lf 15906218125) (lf 15906218125)) (node (lf 14430134471) (lf 135805524607056) (lf 14430134471) (lf 14430134471)) (lf 16980599019)) (node (node (lf 9961593105864873598982) (lf 954855489308098600) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16443154597) (lf 1080959578549895196) (lf 16443154597) (lf 16443154597)) (node (lf 69825364418591) (lf 1062926485121695756) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002353)) (node (node (lf 8043618172539877081226) (lf 1008908580441292858) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16979959965) (lf 1117024660526923820) (lf 16979959965) (lf 16979959965)) (node (lf 9076870067985174806694) (lf 8191345245313766752282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309867)) (node (node (lf 125905424130181) (lf 131956696973379) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 135799081926668) (lf 876635) (lf 876635)) (node (lf 141303419347121) (lf 1153051255569743940) (lf 141303419347121) (lf 141303419347121)) (lf 3539315))) (node (node (node (lf 2483101701) (lf 756690508633669660) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823270) (lf 1008908580776837178) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101239449) (lf 693629113969360904) (lf 15101239449) (lf 15101239449)) (lf 17249050875)) (node (node (lf 10537345171) (lf 1144021519011135528) (lf 10537345171) (lf 10537345171)) (node (lf 2023575) (lf 6346436652957855711262) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 84667764260878) (lf 53332690051153) (lf 53332690051153)) (lf 141303956250817)) (node (node (lf 1302559) (lf 131954281373760) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9150593972437638709312) (lf 12953575611) (lf 12953575611)) (node (lf 15906726115) (lf 8781541981979301953572) (lf 15906726115) (lf 15906726115)) (lf 3440955)) (node (node (lf 15503515811) (lf 136355549569144) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 129754385448974) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023603) (lf 1153051255569743952) (lf 2023603) (lf 2023603)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 756691608145297438) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849681) (lf 1035951069262037088) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967087323) (lf 1152996279988027400) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 2080579607) (lf 1116987273641484332) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 8412490009113151242280) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 140746078846990) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 4362330137) (lf 1117009265149542484) (lf 4362330137) (lf 4362330137)) (node (lf 141300197744817) (lf 1135039062526099552) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091565) (lf 891809488611885104) (lf 139104396091565) (lf 139104396091565)) (lf 3293521)) (node (node (lf 828759099802173604) (lf 1008892088102420508) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972615) (lf 990890335318802468) (lf 14966972615) (lf 14966972615)) (lf 7852564533) (lf 95667176431662))) (node (node (node (lf 1155211) (lf 131954482855966) (lf 1155211) (lf 1155211)) (node (lf 483379) (lf 1080989265095852056) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 6493992581253686394892) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099733975230)) (node (node (lf 1253527) (lf 878307492533633076) (lf 1253527) (lf 1253527)) (node (lf 16980123835) (lf 1080990365681238056) (lf 16980123835) (lf 16980123835)) (node (lf 130307497681061) (lf 8191147086930162090010) (lf 130307497681061) (lf 130307497681061)) (lf 3195163)) (node (node (lf 55528357437477) (lf 1144031966183538774) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 806241099449761800) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203907735787) (lf 999907975236206660) (lf 140203907735787) (lf 140203907735787)) (lf 3162463)) (node (node (lf 3020201997) (lf 837761899331797032) (lf 3020201997) (lf 3020201997)) (node (lf 1531287651155091524) (lf 135805524607044) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 974935) (lf 126453502009446))))) (node (node (node (node (node (lf 155653) (lf 136352529252472) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 1116985076229275688) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810645) (lf 1112510067527876678) (lf 1810645) (lf 1810645)) (lf 2039929)) (node (node (lf 147337511141389) (lf 1144001176099864606) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 1080950782456741916) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 9445471633052583362572) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841345)) (node (node (lf 1269787) (lf 1035926879670681652) (lf 1269787) (lf 1269787)) (node (lf 16980074669) (lf 8486285994806401679404) (lf 16980074669) (lf 16980074669)) (node (lf 134155788370084) (lf 84667764604954) (lf 134155788370084) (lf 134155788370084)) (lf 3277089)) (node (node (lf 88255274414891845003001860) (lf 131956428857440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581701) (lf 135798813491208) (lf 581701) (lf 581701)) (node (lf 140203773485287) (lf 122052099571780) (lf 140203773485287) (lf 140203773485287)) (lf 3514795))) (node (node (node (lf 1204359) (lf 1026927927625547800) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 837765197866680366) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 1112511168515915868) (lf 122609976631495) (lf 122609976631495)) (lf 16846119099)) (node (node (lf 11812348044) (lf 1026913083346157608) (lf 11812348044) (lf 11812348044)) (node (lf 1515687) (lf 1080981568782778396) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 990868890010124300) (lf 140202833862871) (lf 140202833862871)) (lf 141304358969537)) (node (node (lf 6241361933) (lf 1116999922454822970) (lf 6241361933) (lf 6241361933)) (node (lf 1135012671294636188) (lf 1080980470479093806) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8121016361) (lf 8707655926492527198244) (lf 8121016361) (lf 8121016361)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 1135032463510175844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925325) (lf 1071955127001006092) (lf 1925325) (lf 1925325)) (node (lf 140753663541424) (lf 1071965570347958342) (lf 140753663541424) (lf 140753663541424)) (lf 3449251))) (node (node (node (lf 1122437) (lf 954870333855924252) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 1026926277821235264) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867253227672) (lf 8117306057544056471560) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719069)) (node (node (lf 14295474329) (lf 864785695783780396) (lf 14295474329) (lf 14295474329)) (node (lf 3825639449) (lf 9150359766565317345310) (lf 3825639449) (lf 3825639449)) (node (lf 8657838175) (lf 96761587040270) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171569856)) (node (node (lf 122606218076311) (lf 1135014321366990912) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1117024661869101120) (lf 12819325087) (lf 12819325087)) (node (lf 59930565189677) (lf 1153011673150914596) (lf 59930565189677) (lf 59930565189677)) (lf 3440961)) (node (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 891811142845382682) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 83572548526104))) (node (node (node (lf 9740061028098481635332) (lf 837756401438113822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132504104607917) (lf 1035953268285292644) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 1062924286098538504) (lf 16846151899) (lf 16846151899)) (lf 115457101795695841518534718)) (node (node (lf 10268893319) (lf 864786795295408174) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 8486285992607378423848) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 122052099571726) (lf 15504007331) (lf 15504007331)) (lf 3326221)) (node (node (lf 6510092317) (lf 1008923973604081750) (lf 6510092317) (lf 6510092317)) (node (lf 565315) (lf 9150621013826612281444) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 990888681219424304) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490133)) (node (node (lf 3959808045) (lf 774706006990356510) (lf 3959808045) (lf 3959808045)) (node (lf 14430150867) (lf 1153018270220443696) (lf 14430150867) (lf 14430150867)) (lf 16712114357) (lf 107214867136570)))) (node (node (node (node (lf 286727) (lf 139651064135806) (lf 286727) (lf 286727)) (node (lf 130304007577765) (lf 810742500590780460) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 120958292295760) (lf 52232641470535) (lf 52232641470535)) (lf 1153058410315284664)) (node (node (lf 7526974222789667537028) (lf 878297596123529256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416622757) (lf 7822176177757792567324) (lf 12416622757) (lf 12416622757)) (node (lf 9298167940976811278492) (lf 8707655913298387664908) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889590881)) (node (node (lf 10404369013426501156891) (lf 1116991672963498036) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980123829) (lf 9150449846254446313516) (lf 16980123829) (lf 16980123829)) (node (lf 7449927751) (lf 1071941381092048922) (lf 7449927751) (lf 7449927751)) (lf 3227941)) (node (node (lf 99517145063587) (lf 1135030260728823904) (lf 99517145063587) (lf 99517145063587)) (node (lf 581641) (lf 98415686041612) (lf 581641) (lf 581641)) (node (lf 8855513644349823500462) (lf 999920069864292420) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933))) (node (node (node (lf 1335435) (lf 131954482806808) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 1035923581471342638) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255893) (lf 1153051258992459884) (lf 15101255893) (lf 15101255893)) (lf 14020102025499227619436)) (node (node (lf 10109185075051814371347) (lf 131952670761000) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466535) (lf 9371954881531346681884) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 1152998479011381260) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751857)) (node (node (lf 10537361549) (lf 963875882702389312) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 1135039059170656302) (lf 4362592287) (lf 4362592287)) (node (lf 827433) (lf 999889283538518052) (lf 827433) (lf 827433)) (lf 3522869)) (node (node (lf 6912548903) (lf 131956831969382) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 12013043726) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 1062970465587003472) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485))) (node (node (node (lf 1351813) (lf 131951865454620) (lf 1351813) (lf 1351813)) (node (lf 97318524526737) (lf 1144019868133081152) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794139) (lf 8117360100739585015816) (lf 1794139) (lf 1794139)) (lf 17249050845)) (node (node (lf 810733705035399300) (lf 1026915282369413164) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120705081) (lf 1080989265498505246) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 1153018270220419086) (lf 8657838161) (lf 8657838161)) (lf 3195139)) (node (node (lf 999903581552459926) (lf 1008922874092453972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 9298185950421209350228) (lf 17114325151) (lf 17114325151)) (node (lf 1639378441399517228) (lf 891809487940780080) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342661)) (node (node (lf 3288670217) (lf 1144052856904466556) (lf 3288670217) (lf 3288670217)) (node (lf 5436465167) (lf 1112510064575086618) (lf 5436465167) (lf 5436465167)) (lf 8389599349) (lf 86871083409438))) (node (node (node (lf 92919001391241) (lf 954870333990141982) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030800529) (lf 136355549151352) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956933029675162) (lf 76970377461772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887647)) (node (node (lf 10671546503) (lf 1026927929101942830) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 1080980470076440616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162520133) (lf 738675005847797786) (lf 59930162520133) (lf 59930162520133)) (lf 3260687)) (node (node (lf 1335331) (lf 131955757768790) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 1135043461646352504) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 1153018270220681264) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490135)) (node (node (lf 1342130966965370924) (lf 1008893187614048286) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698569875) (lf 12013142084) (lf 14698569875) (lf 14698569875)) (lf 16443547861) (lf 116561319952468)))) (node (node (node (node (lf 548899) (lf 878300893584719896) (lf 548899) (lf 548899)) (node (lf 11611185293) (lf 963864887921655852) (lf 11611185293) (lf 11611185293)) (node (lf 12618104419007622332438) (lf 129749620490291) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389615675)) (node (node (lf 1216014782356905990) (lf 878304193193394216) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482917) (lf 8412490002516081475612) (lf 1482917) (lf 1482917)) (node (lf 69825498701911) (lf 76971183210508) (lf 69825498701911) (lf 69825498701911)) (lf 14167680482238421467232)) (node (node (lf 8043492070650799079562) (lf 864793392365174842) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12148121757) (lf 1080987067414741036) (lf 12148121757) (lf 12148121757)) (node (lf 1108016365720846502) (lf 1062934181703188506) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195179)) (node (node (lf 125905692598437) (lf 1035953267949748324) (lf 125905692598437) (lf 125905692598437)) (node (lf 663561) (lf 98415686483980) (lf 663561) (lf 663561)) (node (lf 141303419363565) (lf 1071978764487606340) (lf 141303419363565) (lf 141303419363565)) (lf 3342703))) (node (node (node (lf 1597603) (lf 1135014318682636312) (lf 1597603) (lf 1597603)) (node (lf 130853696299174) (lf 1144009972528431150) (lf 130853696299174) (lf 130853696299174)) (node (lf 15101255833) (lf 74771354206216) (lf 15101255833) (lf 15101255833)) (lf 14020102025498824900700)) (node (node (lf 10403111059) (lf 1134999474403246120) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 9371981903129110954012) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 9445795892225754628108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224686273)) (node (node (lf 14832345229) (lf 1026927930309902400) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 1117024661466447930) (lf 4228243487) (lf 4228243487)) (node (lf 893035) (lf 891802891542118436) (lf 893035) (lf 893035)) (lf 3506487)) (node (node (lf 11342766215) (lf 1144040758518464614) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 16576544782) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 1071978764487606352) (lf 2007219) (lf 2007219)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1134992877333479452) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849705) (lf 1008923973939626070) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 999873890375729160) (lf 6376087635) (lf 6376087635)) (lf 16980484317)) (node (node (lf 954862087519223940) (lf 131952938606636) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622761) (lf 6862963506918730334248) (lf 12416622761) (lf 12416622761)) (node (lf 17248821469) (lf 122052099473422) (lf 17248821469) (lf 17248821469)) (lf 3547567)) (node (node (lf 2080612377) (lf 1035944475614822484) (lf 2080612377) (lf 2080612377)) (node (lf 11806492703664705568816) (lf 9150621006130030886998) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 132507057823949) (lf 1062946276330995760) (lf 132507057823949) (lf 132507057823949)) (lf 3342667)) (node (node (lf 97318121808009) (lf 783712106733486108) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449862223) (lf 891811143516471332) (lf 7449862223) (lf 7449862223)) (lf 8389566565) (lf 107213659177000))) (node (node (node (lf 756688309476966532) (lf 1026927928028200990) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8855301943827497320592) (lf 1144050654458658936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057693) (lf 693631313797922828) (lf 68725987057693) (lf 68725987057693)) (lf 140203773386943)) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 8486529186987256873000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 7305703371390492999706) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 1017911383462019235) (lf 1135024763170685014) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6912925767) (lf 98415417606152) (lf 6912925767) (lf 6912925767)) (node (lf 13503584176538450182222) (lf 8707863098672456384560) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3277149)) (node (node (lf 3288703013) (lf 1144001176435408926) (lf 3288703013) (lf 3288703013)) (node (lf 1531274456545771588) (lf 122057803939908) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 991351) (lf 123158389719136)))) (node (node (node (node (lf 1204357) (lf 963853892469833752) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1116987275252531244) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134423) (lf 130853897093200) (lf 14430134423) (lf 14430134423)) (lf 16980599003)) (node (node (lf 97316510998665) (lf 954870334661230632) (lf 97316510998665) (lf 97316510998665)) (node (lf 466967) (lf 1080966175619760156) (lf 466967) (lf 466967)) (node (lf 105784551419033653416149022) (lf 1071933684510654476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002337)) (node (node (lf 1286173) (lf 1026922978950807610) (lf 1286173) (lf 1286173)) (node (lf 864793395117523100) (lf 1135039059036438572) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 8121016421) (lf 9445723842328297963546) (lf 8121016421) (lf 8121016421)) (lf 3326251)) (node (node (lf 125906229436549) (lf 131956697751652) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246157188972610) (lf 990890333708189708) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140753663541484) (lf 1153052355081388100) (lf 140753663541484) (lf 140753663541484)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 131953878761530) (lf 1450033) (lf 1450033)) (node (lf 16711852185) (lf 693629114774667272) (lf 16711852185) (lf 16711852185)) (lf 139105067180253)) (node (node (lf 12147957907) (lf 783720902490964012) (lf 12147957907) (lf 12147957907)) (node (lf 9076653869361316282518) (lf 1080956280149180446) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 1071941381091704846) (lf 70925010329693) (lf 70925010329693)) (lf 141303956119745)) (node (node (lf 2080595983) (lf 131954483134528) (lf 2080595983) (lf 2080595983)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 16846266603) (lf 990882084149657636) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 11745419399) (lf 138554572824700) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 130853897093134) (lf 15906611405) (lf 15906611405)) (node (lf 2056419) (lf 1153052355081388112) (lf 2056419) (lf 2056419)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 774706006654812190) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 131956428898400) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 891787498379329544) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747998)) (node (node (lf 5838675991) (lf 1116999921515298860) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 1080958479843557416) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 108857020432398) (lf 7181475939) (lf 7181475939)) (lf 3195149)) (node (node (lf 6509813785) (lf 1117009268907638868) (lf 6509813785) (lf 6509813785)) (node (lf 12953526449) (lf 9298276029010826690656) (lf 12953526449) (lf 12953526449)) (node (lf 132507057627309) (lf 8117459201921619902512) (lf 132507057627309) (lf 132507057627309)) (lf 3342673)) (node (node (lf 792726454291169416) (lf 1026906486611935260) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714439) (lf 1062947929356861476) (lf 16040714439) (lf 16040714439)) (lf 7852433461) (lf 107214061830190))) (node (node (node (lf 1269899) (lf 1116979578335592478) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 6346391615862070296604) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 738667309266403340) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881518900173848766)) (node (node (lf 12416393353) (lf 954862086377865268) (lf 12416393353) (lf 12416393353)) (node (lf 12550840493) (lf 9150620980841263448104) (lf 12550840493) (lf 12550840493)) (node (lf 134706081079461) (lf 8707655920994969059354) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 55528894308389) (lf 1026943869671735392) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 98415418048520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735783) (lf 1062958370958917700) (lf 140203907735783) (lf 140203907735783)) (lf 3211615)) (node (node (lf 7315234853) (lf 1008898685172187176) (lf 7315234853) (lf 7315234853)) (node (lf 14832804051) (lf 135805658841156) (lf 14832804051) (lf 14832804051)) (lf 2040055) (lf 126456924602470))))) (node (node (node (node (node (lf 286725) (lf 138548129915004) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 1134999474738790440) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007253) (lf 999907980940656710) (lf 2007253) (lf 2007253)) (lf 13872528070710259515448)) (node (node (lf 1206988891270258692) (lf 774711504212951080) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 792710504794947596) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808609)) (node (node (lf 32437673631771) (lf 1035935128759353396) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980074653) (lf 1080959579623637036) (lf 16980074653) (lf 16980074653)) (node (lf 1099008066820260004) (lf 990876586591420442) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326241)) (node (node (lf 88255274414894044026257412) (lf 131956429316192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4765294601) (lf 990890333439754248) (lf 4765294601) (lf 4765294601)) (node (lf 140203773452463) (lf 129749620490308) (lf 140203773452463) (lf 140203773452463)) (lf 3178861))) (node (node (node (lf 1335431) (lf 1035911486507892760) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 864786795630952494) (lf 3154436111) (lf 3154436111)) (node (lf 118211661586583) (lf 1153042462899437660) (lf 118211661586583) (lf 118211661586583)) (lf 9372081034554964132026)) (node (node (lf 11812348040) (lf 1026927928699289640) (lf 11812348040) (lf 11812348040)) (node (lf 1515671) (lf 9371909845535072895004) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 999876089399083020) (lf 123710025162911) (lf 123710025162911)) (lf 141304358904033)) (node (node (lf 10537361549) (lf 1135014320964337722) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 8486529190285791756334) (lf 1564735) (lf 1564735)) (node (lf 843817) (lf 891802890871013412) (lf 843817) (lf 843817)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 1144039659006836836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679499) (lf 1153019920293822476) (lf 1679499) (lf 1679499)) (node (lf 140753663525040) (lf 1153030364848586822) (lf 140753663525040) (lf 140753663525040)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 1008913529384468508) (lf 11074084997) (lf 11074084997)) (node (lf 1369121227842879528) (lf 131954281414720) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136353804877976) (lf 792708305771692040) (lf 136353804877976) (lf 136353804877976)) (lf 17249050869)) (node (node (lf 12147957893) (lf 878307491996762156) (lf 12147957893) (lf 12147957893)) (node (lf 8120639541) (lf 8264925058224903012382) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 891809487940616206) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506746634698944)) (node (node (lf 122608365592731) (lf 1144019867797536832) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 1135039060378615872) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 8191345250811324891172) (lf 68726792429613) (lf 68726792429613)) (lf 3547567)) (node (node (lf 26940786647049) (lf 1144050654123114616) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1112497969947000858) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 107212585435160))) (node (node (node (lf 92918464454791) (lf 837756396606275614) (lf 92918464454791) (lf 92918464454791)) (node (lf 132503030833297) (lf 131956697333860) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070875) (lf 1071931485487497224) (lf 14967070875) (lf 14967070875)) (lf 141304358985967)) (node (node (lf 14429659287) (lf 878307492130979886) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 7084360464600666636328) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15772442787) (lf 129749620490254) (lf 15772442787) (lf 15772442787)) (lf 3162383)) (node (node (lf 6510092313) (lf 1026938372113596502) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 1117024664285020260) (lf 581699) (lf 581699)) (node (lf 8855504637150434525356) (lf 999895880608383024) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359063)) (node (node (lf 7181033517) (lf 783713206245113886) (lf 7181033517) (lf 7181033517)) (node (lf 14698586323) (lf 1153018270221000752) (lf 14698586323) (lf 14698586323)) (lf 16980549861) (lf 105562781081664)))) (node (node (node (node (lf 548871) (lf 878287699444989976) (lf 548871) (lf 548871)) (node (lf 11879686285) (lf 837764098355052588) (lf 11879686285) (lf 11879686285)) (node (lf 52232641372183) (lf 120954265763920) (lf 52232641372183) (lf 52232641372183)) (lf 2056315)) (node (node (lf 7527046280383705464964) (lf 810740301231980584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515701) (lf 8264898035527627112476) (lf 1515701) (lf 1515701)) (node (lf 9298154428528259072156) (lf 8781442889593360089100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889590849)) (node (node (lf 10404369013426501148690) (lf 1116999922052169780) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953428125) (lf 1080980470344876076) (lf 12953428125) (lf 12953428125)) (node (lf 131407143526599) (lf 891797393983979546) (lf 131407143526599) (lf 131407143526599)) (lf 3309861)) (node (node (lf 125905424130211) (lf 1135030264486920288) (lf 125905424130211) (lf 125905424130211)) (node (lf 663621) (lf 806229005090111500) (lf 663621) (lf 663621)) (node (lf 9372026984762365821102) (lf 1062970465587003460) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342701))) (node (node (node (lf 1597579) (lf 1116976279800709144) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 131953073455150) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868629) (lf 630578719186059272) (lf 16711868629) (lf 16711868629)) (lf 14020102025499227619420)) (node (node (lf 1237139) (lf 131954482937896) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 1080989265364287516) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 8191345237617185357836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751841)) (node (node (lf 121506572230797) (lf 1008911878976176192) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523358271) (lf 8412580087702768582708) (lf 8523358271) (lf 8523358271)) (node (lf 991273) (lf 1062939679261229092) (lf 991273) (lf 991273)) (lf 3359031)) (node (node (lf 6912598055) (lf 1117019160754192486) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 108863664209934) (lf 1695883) (lf 1695883)) (node (lf 2056437) (lf 1071977664975962192) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 1105927) (lf 131954482839580) (lf 1105927) (lf 1105927)) (node (lf 132503030849709) (lf 1008922874427998292) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376104027) (lf 891787497708224520) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 954848893111255172) (lf 1026927928967725100) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639529) (lf 1117024659587399710) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 108856349327374) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 122058542669978) (lf 1008922877850550356) (lf 122058542669978) (lf 122058542669978)) (node (lf 1581121) (lf 1080990368634028116) (lf 1581121) (lf 1581121)) (node (lf 1639378441399468076) (lf 96762392510512) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3162443)) (node (node (lf 97318121824421) (lf 711654512695427100) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 1062947928685772826) (lf 6375989319) (lf 6375989319)) (lf 8121131109) (lf 86871082819614))) (node (node (node (lf 6198790635083801870468) (lf 963857191004717086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132504104607889) (lf 138554572406908) (lf 132504104607889) (lf 132504104607889)) (node (lf 1810525) (lf 76971182768140) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 131953073414190) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 9298113868637915480104) (lf 12819325083) (lf 12819325083)) (node (lf 59930162520101) (lf 738675006653104154) (lf 59930162520101) (lf 59930162520101)) (lf 3293455)) (node (node (lf 303139) (lf 131955758227542) (lf 303139) (lf 303139)) (node (lf 6778691653) (lf 1144050660901109880) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 8191345257408394657840) (lf 1957999) (lf 1957999)) (lf 3539287)) (node (node (lf 1342130966965354530) (lf 131951999713310) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8043744303020015894674) (lf 16576544836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547829) (lf 117657408987222)))) (node (node (node (node (lf 9518817198302440767492) (lf 864774700667502616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218149) (lf 1008900884195442732) (lf 15906218149) (lf 15906218149)) (node (lf 12618104422856248573974) (lf 129754385449040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8523833403)) (node (node (lf 1216014783430647814) (lf 864783496760524840) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16443154597) (lf 1080958479038251036) (lf 16443154597) (lf 16443154597)) (node (lf 53332690001951) (lf 990868890010025996) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238152835136)) (node (node (lf 8043618172539944263818) (lf 878307492936286266) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980025517) (lf 1080989266438029356) (lf 16980025517) (lf 16980025517)) (node (lf 1108012517094375590) (lf 1071941381092147226) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244331)) (node (node (lf 99517145063557) (lf 1035953271707844708) (lf 99517145063557) (lf 99517145063557)) (node (lf 745551) (lf 891811141905858572) (lf 745551) (lf 745551)) (node (lf 132507192107185) (lf 1153043558988234820) (lf 132507192107185) (lf 132507192107185)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 1143997877564981272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635831471) (lf 1008905282241953844) (lf 130854635831471) (lf 130854635831471)) (node (lf 16711868569) (lf 891787497707782152) (lf 16711868569) (lf 16711868569)) (lf 141304224768237)) (node (node (lf 14161207443) (lf 1135014319756378152) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 1117024659453181980) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 792718200033984526) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224555201)) (node (node (lf 1810589) (lf 1035933476740448320) (lf 1810589) (lf 1810589)) (node (lf 8523341871) (lf 1135039059975962682) (lf 8523341871) (lf 8523341871)) (node (lf 909419) (lf 8117459195324550135844) (lf 909419) (lf 909419)) (lf 3522871)) (node (node (lf 15503532199) (lf 1144040762276560998) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 120958292295694) (lf 1794187) (lf 1794187)) (node (lf 2056439) (lf 1153043558988234832) (lf 2056439) (lf 2056439)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783057) (lf 1144031962760986710) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255168603) (lf 1062924286098440200) (lf 8255168603) (lf 8255168603)) (lf 9445872513900345131228)) (node (node (lf 954862087519273092) (lf 131954482970668) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622745) (lf 7822194198753371848744) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 129749620391950) (lf 140752589668572) (lf 140752589668572)) (lf 3383707)) (node (node (lf 4362330141) (lf 131955623551060) (lf 4362330141) (lf 4362330141)) (node (lf 12953575601) (lf 9298185957018279116896) (lf 12953575601) (lf 12953575601)) (node (lf 132507057823917) (lf 1071953475719954480) (lf 132507057823917) (lf 132507057823917)) (lf 3178833)) (node (node (lf 101716168319113) (lf 837755302262030364) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989263) (lf 98417297195044) (lf 6375989263) (lf 6375989263)) (lf 8389566549) (lf 94567664803884))) (node (node (node (lf 756688309946753158) (lf 1035935127282958366) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8855301943827363070096) (lf 1144052853481914492) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725718556701) (lf 8117261023746805940236) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106334)) (node (node (lf 1261038683667218440) (lf 1135014320159031342) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953542837) (lf 1080989266169593896) (lf 12953542837) (lf 12953542837)) (node (lf 64328745918533) (lf 792718202181648410) (lf 64328745918533) (lf 64328745918533)) (lf 3408153)) (node (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 806229004821676040) (lf 127008023044231) (lf 127008023044231)) (node (lf 13503516619794991923246) (lf 108857020432452) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293533)) (node (node (lf 3288702989) (lf 774711504548495400) (lf 3288702989) (lf 3288702989)) (node (lf 1531287651155091538) (lf 135804584968260) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1040503) (lf 125353990381668)))) (node (node (node (node (lf 1335429) (lf 1008889888743620632) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1135001673762045996) (lf 1433647) (lf 1433647)) (node (lf 14967038151) (lf 135805658841168) (lf 14967038151) (lf 14967038151)) (lf 16980598971)) (node (node (lf 96766755176584) (lf 963862688562855976) (lf 96766755176584) (lf 96766755176584)) (node (lf 93696104730989123072213014) (lf 8412670146501176623132) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 1152998479011282956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002305)) (node (node (lf 1946378253) (lf 1026927929907249210) (lf 1946378253) (lf 1946378253)) (node (lf 1135012671697354924) (lf 9298276000423524368428) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 843877) (lf 792723698934480932) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 6641602578041397330052) (lf 1117018061242564708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695949) (lf 1112510063635562508) (lf 1695949) (lf 1695949)) (node (lf 1153054011731837104) (lf 990900775847329862) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 878300893853155356) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 1116994971833925690) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950489) (lf 8117261021547782684680) (lf 16711950489) (lf 16711950489)) (lf 16980599021)) (node (node (lf 12147990675) (lf 878297596391964716) (lf 12147990675) (lf 12147990675)) (node (lf 1515577) (lf 8264916051025648255006) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 90164517175310) (lf 6510338141) (lf 6510338141)) (lf 141303419248833)) (node (node (lf 6375596059) (lf 1116998270033264704) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 16040943843) (lf 999889283538616356) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 15503581351) (lf 139654083993726) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 140749501890574) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 8781650099156684619868) (lf 2056403) (lf 2056403)) (lf 3441023))) (node (node (node (lf 891803995751907463) (lf 878296495940796446) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 97318390276241) (lf 1117015862554853472) (lf 97318390276241) (lf 97318390276241)) (node (lf 16846135515) (lf 8117459179931387346952) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 5838725143) (lf 1135014320024813612) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 9297933724652820332584) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 999907975236206606) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 6510092319) (lf 1135023663659057236) (lf 6510092319) (lf 6510092319)) (node (lf 17248559281) (lf 9372063005305799114848) (lf 17248559281) (lf 17248559281)) (node (lf 139104127590605) (lf 8707755012281399296048) (lf 139104127590605) (lf 139104127590605)) (lf 3375445)) (node (node (lf 828755251310133384) (lf 1116978479159509020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040845519) (lf 98418102403120) (lf 16040845519) (lf 16040845519)) (lf 16980582645) (lf 98965711314996))) (node (node (node (lf 1155085) (lf 1116999920575774750) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 7895918118056491204636) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 738667310071709708) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2105473)) (node (node (lf 1253513) (lf 1008913530995081268) (lf 1253513) (lf 1253513)) (node (lf 12550840477) (lf 1117024660258488360) (lf 12550840477) (lf 12550840477)) (node (lf 134156258156770) (lf 8781442897289941483546) (lf 134156258156770) (lf 134156258156770)) (lf 3326235)) (node (node (lf 55528894341157) (lf 1026943873429831776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 135798813392904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192058031) (lf 1071965570347876420) (lf 132507192058031) (lf 132507192058031)) (lf 3277151)) (node (node (lf 7315234829) (lf 1026913083681701928) (lf 7315234829) (lf 7315234829)) (node (lf 1745107) (lf 108863664291910) (lf 1745107) (lf 1745107)) (lf 2089207) (lf 16107307147))))) (node (node (node (node (node (lf 548869) (lf 138551552508028) (lf 548869) (lf 548869)) (node (lf 11879686309) (lf 1144006673993547816) (lf 11879686309) (lf 11879686309)) (node (lf 16443482325) (lf 1062958375723958342) (lf 16443482325) (lf 16443482325)) (lf 17249018101)) (node (node (lf 95118293082253) (lf 878296496611885096) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460663054386) (lf 9371657643955939688476) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8265136760400524181660) (lf 792710505600253964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023808577)) (node (node (lf 50031738724379) (lf 131953476067380) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953493677) (lf 9150368781461153497132) (lf 12953493677) (lf 12953493677)) (node (lf 134156258156708) (lf 999883785980379162) (lf 134156258156708) (lf 134156258156708)) (lf 3178789)) (node (node (lf 88255274414894044227608580) (lf 1117015862219309152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 663623) (lf 999897532694511624) (lf 663623) (lf 663623)) (node (lf 9372026984762366017742) (lf 130849266335812) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195245))) (node (node (node (lf 1597575) (lf 1035935126880305176) (lf 1597575) (lf 1597575)) (node (lf 4228243471) (lf 1008901983707070510) (lf 4228243471) (lf 4228243471)) (node (lf 122609976533143) (lf 1153057309057876060) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 96766755176584) (lf 1035920282600914984) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023609) (lf 8412724189696705167388) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 1062926485121794060) (lf 140202833862815) (lf 140202833862815)) (lf 141304358904001)) (node (node (lf 1286299) (lf 954868683447631936) (lf 1286299) (lf 1286299)) (node (lf 4362592315) (lf 9150611976940543574062) (lf 4362592315) (lf 4362592315)) (node (lf 991333) (lf 90165322743844) (lf 991333) (lf 991333)) (lf 3424565)) (node (node (lf 8412526040113757855876) (lf 1144039662764933220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695939) (lf 98416625664014) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 8191345269503022563398) (lf 1007733) (lf 1007733)) (lf 3187075))) (node (node (node (lf 1155205) (lf 1026906486276390940) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430828) (lf 1116998270368809024) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 136354475983000) (lf 7305703361494888349704) (lf 136354475983000) (lf 136354475983000)) (lf 141304224653533)) (node (node (lf 14295670937) (lf 954870334929666092) (lf 14295670937) (lf 14295670937)) (node (lf 4362543145) (lf 1080959578684112926) (lf 4362543145) (lf 4362543145)) (node (lf 6510321745) (lf 96762392346638) (lf 6510321745) (lf 6510321745)) (lf 9482770504547611443392)) (node (node (lf 104464276209814) (lf 1144021520621748288) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819226783) (lf 1144046259633373248) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517284) (lf 8707854084876131860516) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3227973)) (node (node (lf 3288670245) (lf 1144050657881211000) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 98416626106394) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450) (lf 85771571781660))) (node (node (node (lf 92919001325703) (lf 864777999202385950) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751733905) (lf 1117018061578109028) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569883) (lf 1152996279988125704) (lf 14698569883) (lf 14698569883)) (lf 141304358985951)) (node (node (lf 10671546515) (lf 954870335063883822) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 1080966176425066536) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 130849266335758) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211535)) (node (node (lf 1297089471254331416) (lf 1026938375871692886) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630403) (lf 1117024664419237990) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 1062946276331094064) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408215)) (node (node (lf 7181131821) (lf 837756401773658142) (lf 7181131821) (lf 7181131821)) (node (lf 14698602707) (lf 108863664209988) (lf 14698602707) (lf 14698602707)) (lf 16980549845) (lf 107215269789760)))) (node (node (node (node (lf 286739) (lf 711652313336627224) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 864785696119324716) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248672326) (lf 135804450734160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8523849851)) (node (node (lf 7527046286980775231620) (lf 878300894658461736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 1080956280014962716) (lf 12416622757) (lf 12416622757)) (node (lf 9298167940976408625308) (lf 9445525676248111906828) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889394241)) (node (node (lf 102815008792731) (lf 1135014320561684532) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980123821) (lf 9150539918246993887276) (lf 16980123821) (lf 16980123821)) (node (lf 131407143297191) (lf 990876586591518746) (lf 131407143297191) (lf 131407143297191)) (lf 3326245)) (node (node (lf 125906229436579) (lf 1144037459983581280) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383241) (lf 1112473779751305228) (lf 5436383241) (lf 5436383241)) (node (lf 9372026984762097385646) (lf 1071977664975962180) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3285391))) (node (node (node (lf 1335443) (lf 1116999920173121560) (lf 1335443) (lf 1335443)) (node (lf 104465417232550) (lf 1116988374764159022) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430150809) (lf 630578719991365640) (lf 14430150809) (lf 14430150809)) (lf 14020102025499227553884)) (node (node (lf 1269907) (lf 1116985075893731368) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 9445723834631716569100) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751809)) (node (node (lf 14832345243) (lf 1008913531800387648) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 1080980471284400186) (lf 4228341791) (lf 4228341791)) (node (lf 1925227) (lf 1071946878650187812) (lf 1925227) (lf 1925227)) (lf 3408183)) (node (node (lf 11342766243) (lf 1117019164512288870) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 135802974158862) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 1153042459476590672) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 1116978478823964700) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783081) (lf 1026937272937513044) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 74772159954952) (lf 8255152219) (lf 8255152219)) (lf 16980549869)) (node (node (lf 954862087519273106) (lf 1035935128222482476) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120639513) (lf 1135039058096914462) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490653) (lf 5369266190) (lf 141302345490653) (lf 141302345490653)) (lf 3416479)) (node (node (lf 122058542669974) (lf 1026937272601968724) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592305) (lf 1117024663211278420) (lf 4362592305) (lf 4362592305)) (node (lf 139104396091627) (lf 990888681219326000) (lf 139104396091627) (lf 139104396091627)) (lf 3195211)) (node (node (lf 92919941079177) (lf 756690508969213980) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 98417297096740) (lf 7449731143) (lf 7449731143)) (lf 8121131093) (lf 107212988088350))) (node (node (node (lf 684626317392527492) (lf 1008893187278503966) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8855301943827497320616) (lf 139654084034686) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 6493947545257412608012) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415)) (node (node (lf 14429642887) (lf 131954482987054) (lf 14429642887) (lf 14429642887)) (node (lf 16845889723) (lf 1080987067146305576) (lf 16845889723) (lf 16845889723)) (node (lf 7315693637) (lf 8117306067439661121562) (lf 7315693637) (lf 7315693637)) (lf 3326223)) (node (node (lf 11208532131) (lf 1117010364661170262) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 1144052859924365436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324271) (lf 8707854091473201627184) (lf 69826438324271) (lf 69826438324271)) (lf 3178845)) (node (node (lf 1342130966965370914) (lf 1116979578671136798) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1744981) (lf 120958292295748) (lf 1744981) (lf 1744981)) (lf 16443416757) (lf 117660831580246)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1026915282704957484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038163) (lf 129750358917200) (lf 14967038163) (lf 14967038163)) (lf 17114833147)) (node (node (lf 1216014783430770703) (lf 878307491728326696) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2007221) (lf 9150359765465805717532) (lf 2007221) (lf 2007221)) (node (lf 69825498701855) (lf 999876089398984716) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002361)) (node (node (lf 8043618171440365453450) (lf 954870335869190202) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980025501) (lf 1080990365949673516) (lf 16980025501) (lf 16980025501)) (node (lf 1108016365720617126) (lf 1153006175592775706) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260715)) (node (node (lf 125906229469349) (lf 131956697292900) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 98415686582284) (lf 876623) (lf 876623)) (node (lf 141303419363505) (lf 1071986461069115460) (lf 141303419363505) (lf 141303419363505)) (lf 3391859))) (node (node (node (lf 872488965) (lf 1144021517937393688) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410598) (lf 131953476108340) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711950549) (lf 74772159512584) (lf 16711950549) (lf 16711950549)) (lf 141304224768221)) (node (node (lf 14161240211) (lf 1144006673658003496) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 1135039057962696732) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 84666958954510) (lf 1843297) (lf 1843297)) (lf 141303956250849)) (node (node (lf 14832345229) (lf 1035935129564659776) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 1080987068756918336) (lf 8523341855) (lf 8523341855)) (node (lf 16040960235) (lf 8707755005684329529380) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 11745419427) (lf 136355549110392) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 122057803939854) (lf 1925259) (lf 1925259)) (node (lf 2023651) (lf 1071986461069115472) (lf 2023651) (lf 2023651)) (lf 3359103))) (node (node (node (lf 13355786375) (lf 1144021518205829148) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 1026943870007279712) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 1071931485487398920) (lf 6376087579) (lf 6376087579)) (lf 2089087)) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 8264916056523206393896) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 130849266237454) (lf 1859683) (lf 1859683)) (lf 3227913)) (node (node (lf 6509813789) (lf 131955624009812) (lf 6509813789) (lf 6509813789)) (node (lf 17248559295) (lf 1117024664016584800) (lf 17248559295) (lf 17248559295)) (node (lf 139104396091597) (lf 1153018270220582960) (lf 139104396091597) (lf 139104396091597)) (lf 3211601)) (node (node (lf 6789194545579406164104) (lf 954848892573876252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 135800692539428) (lf 7449731087) (lf 7449731087)) (lf 8389566517) (lf 107213927612460))) (node (node (node (lf 756688309946753156) (lf 131951999672350) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 434227) (lf 9150395792063801491480) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 8707556834106585333772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099734106302)) (node (node (lf 10268893321) (lf 864790093830291508) (lf 10268893321) (lf 10268893321)) (node (lf 12953542813) (lf 9150611973642008690728) (lf 12953542813) (lf 12953542813)) (node (lf 59930162274341) (lf 8117360110635189665818) (lf 59930162274341) (lf 59930162274341)) (lf 3162395)) (node (node (lf 29140078370853) (lf 1144031962425442390) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442498) (lf 806234502379896840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13503584176538449985582) (lf 990900775847247940) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342685)) (node (node (lf 7315267629) (lf 783718703803252776) (lf 7315267629) (lf 7315267629)) (node (lf 1531287650685304900) (lf 129754385449028) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 974951) (lf 125357412974692)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 3288719375) (lf 1144008873016803372) (lf 3288719375) (lf 3288719375)) (node (lf 14967038103) (lf 140749501890640) (lf 14967038103) (lf 14967038103)) (lf 17114816731)) (node (node (lf 9731932296) (lf 1008898684836642856) (lf 9731932296) (lf 9731932296)) (node (lf 1515699) (lf 1080980469271134236) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424395685918) (lf 891789697402585100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358969585)) (node (node (lf 6241361947) (lf 131954483085370) (lf 6241361947) (lf 6241361947)) (node (lf 1135012671697354908) (lf 9372062976718496792620) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6913040425) (lf 792723699739787300) (lf 6913040425) (lf 6913040425)) (lf 3211569)) (node (node (lf 8412526040113757855906) (lf 1117018065000661092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679555) (lf 999897532962947084) (lf 1679555) (lf 1679555)) (node (lf 132507124990128) (lf 999907975236288582) (lf 132507124990128) (lf 132507124990128)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 878307490923020316) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 1135009370343440442) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354475983060) (lf 738665110243147784) (lf 136354475983060) (lf 136354475983060)) (lf 16980599005)) (node (node (lf 14295474323) (lf 878300894926897196) (lf 14295474323) (lf 14295474323)) (node (lf 4362543157) (lf 8412490003615593103390) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329681) (lf 90165322481678) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171700960)) (node (node (lf 6375596047) (lf 1116999922857476160) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 1080989267780206656) (lf 17114341567) (lf 17114341567)) (node (lf 16846282987) (lf 1062939679261327396) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 15503515783) (lf 139654084452478) (lf 15503515783) (lf 15503515783)) (node (lf 15906480269) (lf 806234503587856410) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 9445732885811436437596) (lf 2056371) (lf 2056371)) (lf 3211649))) (node (node (node (lf 1122313) (lf 783713205909569566) (lf 1122313) (lf 1122313)) (node (lf 132503030833321) (lf 1135030261064368224) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832853147) (lf 990866690986868744) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 9371720700947792756776) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 1153030364848504846) (lf 15772459235) (lf 15772459235)) (lf 3260685)) (node (node (lf 4362313753) (lf 1135023667417153620) (lf 4362313753) (lf 4362313753)) (node (lf 141300197695665) (lf 9372081019704308629600) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127590573) (lf 8781541988576371720240) (lf 139104127590573) (lf 139104127590573)) (lf 3391829)) (node (node (lf 828759099802173576) (lf 1134992877669023772) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580942) (lf 891811144321777712) (lf 184724396580942) (lf 184724396580942)) (lf 16712114405) (lf 107214464483380))) (node (node (node (lf 147336437276676) (lf 1134993976845107230) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 8264852999531353325596) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 8117306059743079727116) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841401)) (node (node (lf 1515673) (lf 1026919680415924276) (lf 1515673) (lf 1515673)) (node (lf 16980074677) (lf 1135039058768003112) (lf 16980074677) (lf 16980074677)) (node (lf 1099008066820260004) (lf 9445525683944693301274) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178785)) (node (node (lf 88255274414894044227608610) (lf 1035951068926492768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 891811141637423112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735759) (lf 1153030364848504900) (lf 140203907735759) (lf 140203907735759)) (lf 3318163)) (node (node (lf 26941055082509) (lf 1035920282936459304) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 135802974240838) (lf 14832804051) (lf 14832804051)) (lf 2023655) (lf 16107724944))))))
set_option maxRecDepth 524288 in
private def p27367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240e4b9879e90f721ec4c5868d125921ee345869112811e5607086f58696051a2cec40301a5053619e814682930524158814c89b309942d240d78b3a1e544d4890b09b2101437a887b01ae1764718899c90f713643ca89a90b3a1bd41da83ad00f600a400c884f019610e421780f9130e21ec21784391c4a381c4db857b0a4a26b243dc82d095605240ab887a905b17f471d46f5921600a400c89c10bae035c0658439085e03fc4c386810d1e27144db893d0bfa0cfc71983610cf2098c310832081af0b0413b807b018620b414380610e4a1b3c37a80f501ae036c06c896f10f610ac0a38797067a381a2e4c1e311e116763ca89a9121625642ed84d9058209dc0148019120639144e08525136e26b42ff84dd0b9216b42d98e4701a2386c07f82870e521b443b1859d0a0230d421989870d021a3c4e2893d067e22ba61ac5ff075a00b4010896f06f20f84720851107ee23c42ca8383072230d22cec02b0032067427d859c9c8f00a400c80d28b3b081c186859d127a15ec34189c48b9300ac00c85c89c8b13643ca89030bca38c2721c5e50aa213f4713c5bb0ca91e5e1a587969c3f09b405149a98f2a136401080191c4e20b416a8e1f00e226a44c3852b136e26742f68e3113821a3c340893d138a09b419f836093531e5426c8e27105a387c00c802100e200b41d6843306f2385c292852b136e26b44ce85ff09ba17b44d484fc9c3f1e5470f4e318a4a26dc4d685511c53137427e4e278032008407980731c3f01e471849038a5626723cbc07b01da389a3cac7950f2e136440d8409075a00b401083790a4a240c412852b11fd20962fd85df1c7e0a8c305481b8bf6178c16b860a8f2b17ec0148019050a209430585e110361e524d4c5950a211e5626c87970bf6209430585df0bba178401582850032068c4d487950b5a1024014852b13421a044d2833f0cf238cc06847958f2a26a6295897a8f2b1e54347852b13411e561d283b5090a249c4968931128205ec237836d1a511b5636a87950b551bce3b286f2906b25cc37a482585c60b7415182a10f2e10242fd84d9075a00b401083791c5210dc4128525106a24d471f852b126120d61d68021005a0de415189a9106a387c71f897f0d1226ca71fc4dd0a29387e29589a50d1225ea4d4c9a90a2a13742958996906b0a8c41a816512fd20d62bd8516904b205470f881d0d1220a441a86170cee15ec29288249c530064171828500520342710c74112e71ebc3924969854a0a8403d81469257188433c472d8daa1cb414e48a7886e03423cbc5fb114e1e5c30548a78bc600642f08029114e10d406848af8056008433b86790b0215ec20f8e28914f177c2ee85ad0bf613644b28973114e258c3478681125625ac4bb833f0a3e19dc2bd8968914f17842f180190052206e21e80d08f2f0b741718797085a10dc495881b02ca258a3cbc02900320b5c17180d08b93140c27e85550339136645785fb1c7e227c26c88951c42177430582e302ca204226cce3f113e22ac2fd807b0056008416e860b0b5a16cc2e485df0bba17842f188a311662264446868104ee22dc19f86790cee0bcc24885810af6224445381c10c2617dc26c82bb01ae107c44e83e10f2e104271fc021003238fa720c1bd0afa145a71fc43d0fa201cc71a4e3d8bba182a71dc33f0c2e38cc33c4e398b7e0aea71bc6170b8d38d603c809e9c670ed41d6807b005a00ac0108019095a38140a34e31813e2002717c02900320c240684e2d887a2002715c0f1057538a60e082ba9c4f12a40a84e25930e0ed41d6893d1c0e1a3c2fe8e249a4709fc6914e259382185c33a8677069612b2711c27f0bfa18842e34e2191662254347889e9c3f2074418868f102938766a986291a9d386e01080191c3303f40394c8b83f207ec6454dc993822714341893c9a4718846e44c799a4607f463c4c478d1e270261acc35043e311a70bc079014538560fe85330a951d963dc8764846b185c33b423384660abc11a4e1388be044a572c2cb058a2b92283c5ff0372138c28945018a0216bc28341dd85420abc0ee4b4396862dac3418b6c9c2317ac27e4e0f85be077a1afc079008e022a1acc35f06b20aea706c41d06f1382e03c8217077e012404647478f361d1a20ac5f9082938261de80470266022a1bdc36706f5381e4e289870d1224f20f0c1b50a2d076e0ed82a303c1381607080df095a0ed401a4e03807607fc700c081048a1b6c3d4871e9bff12940a547118f4e1c426fec4ef0a9137ee36f87738f1e1dca38cc1b9036e162a366c6cd0e3137e63a4870d8efe1c326fbc4610b8d1c4e3d487129beb088c04a4df3812a37566ea87129be311941dc4dd1807637440404def8a6a08840f44ded807e071c27981809bd70b6c1b047978b561d9c3d787969bd314cc2a44de7853a1c8c3dc872c9bcb074c0384de38e221e9c36c4de180a2025234dc34b0c2e1a6a6efc0951bbb0e5c0f44ddb8db21b963d386e49bb31e9c37b4dd78df237563d486e69ba71e2c3bf86e09ba3060436e870b8f361c2a6e7c4f10a91373623785d50c5910461f084108d3717f4253869b0cf1372e2ff81b5057537261a282f2833306340cc80349b8f06f428c4dc596ce147c57e4b2d858a0b2c5964dc3836a144a5a9c5f70bf22d4a590c32706522c826e0c2bf06a529de15f82c914ed) (q (ReplayFast.packedGroup 6 0x9a432985a48d9f39443e5428784d6028a0eec0d707ee22740ee88c31001077606b83f703ba0064014828705961b3c188896e8d9f230c3f242878b920a1c21981dd12150a1e0ee80d707ee2274014801911860a1c425896f10590a1e06b83f703ba227422288c3075a0084016837900f60c4418c830501f20a1c4598147068e20a4343876d11c6244a143c3ad004200b41bc87ed1122037418b85f3124e23dc2e782870d9e1d9c20884991051230e1358e1691670eb4010802d06f2219c448c6871051212e1d68021005a0de442548299052212e0f08e430b3520a6721852713491b4611f87d883c317f42bd81e08b371484293899283bb172423f84d50b9210ac1d68021005a0de423f84390bce035c1fb889d076e01e4368859b1052077405188010a4e1fd20eec5fd0ab20064015802104d616540378235113e0772414c0d707ee172421583ad113a0ed425a8969105209a4135882d8fca20043438808905301e4051880110121a1c45987e48b3700b41d683b700420de432a85b50b76185c2cd476d91861a1c46b459b8b4a166c12985910e5306d428a46d18aa219542d2859b0b6a185c129882d0b210fde2e4889112720fdc21b8439136e20a434389bd0d36056443b43f790961724448893912aa242c18b843d0866241c4db896b057e176c4e285f30d0e0f841438729137a1b3c368869b0ece1d8c43b876d07060fda425c5c9112224e401480191096033421e89b70d0e26f434d815510ed22464488311005200644b74891862200a400c84391121216619d897e905b06d471f48118d9e0a1a3b6c0dd07c2104a2e4c0d70b921db444e88588edb172406b82d91022179439289b70eda0c2c18883b7075a00a400c85fd0c2e0cfc33c823512fe162c0da8e3f083a20b4065497f8362093c11748118b92035c1878019061600ac0d282d91022076413387fc924317ec71e4811876e0eb415782b7036206d42c582350eda38f44db45c98b920c2c18780d704d20b640158019102215440d288f183b20abc1b0481181ae172413485a48b93035c2e48921055e0a8440888f0926b10742564921926a035c44e87970c2e17f433b80d7113a1e5c2bd85c9124215442d2493581ae1724408c26b1021248649086911262146c49a492192f6146c4bf48f181ae2484015801903b216942a8889f852606922e4c0d7113a17243cb88af11e21cac44f81e311ae24862ac891984be169247dc3fb0b8d22de2f285510ca9172606b889d05b209a417c830f1242235c1b0833b0b9122ce19e8360915f0d242c081b10471227e49089130d22246244ec5fb05c238f2446c3490b1521664c189b70d2224e241cc2af0542077a408c7f10d221f923cbc8391c0d1db64c186851379182e2fd82e10c151c962fd860a81af035c44686910d0a22cc392881110b21e5c3b688b70a4614a44d989a509ba22662f288958aa213f23b6c3110ed91e5e29688aa8edb0b6c1da83a50bfa20b419f8617085e1e5c33b83610eda121c2ca865490b3216441c488d91661c9406b802b0032227c4468983112a148c294897f12f613742f2855109fe0c3c0ce489591660c2c446c0d70e4a227c45988390c2e260c2fe85230a5225fc712897a90b324e430b8e30907326b471d476d8bfa0ed41d685ad0b6619e445784ac8e4b204406b872510711cae1a28e448e4b01ec3958149086610e406080fd0e4a173c2e888fa8e4b30d42f9807b0a5a226444e888d10b20f8406e82870d9e1d9c208841307160e0c09e8c38850f09dc39282868e5710cc21c80c101f203f471a872b0a5a2262395c52d0b9e30d444e888d112a09dc3b682870da71b4c3954c35859a0b1444649c584ee0a1a44ac4910be6104406e807b0f96051c19e88949073035c4e2852d1071271640889c501fa30d403c809f1ca305543f24c3581ae30d444ac52d10b222542538687116d30d603d81490a5a21624e2c8b300520064408843912df0c2c069475f8f5e1d7a459c0d7102203fc29688b311561a3433f8895116e0cfc1b0826d0fa1204606b881112de035c4e2867f1869393618480cc986b14b445949c5986a271270dc5ff1c7d271640880d71c9a1a1c4b7c52d116d242e0148019019a0c5c06848918616032a408c0d7121627144088079004200643fe8073013d2216132821a90232214723852d102222540ac8858910b189c19f8e1b1c8a14b4442896f1121393e3dc879c938b271472743f587c20fd2727c90b1c9e20c44a081591c8e21fa727c0d70d1a393629688949c93201434687e4849b09344d449c580f2271472488d11c3e1f52724c33f1c9239343fe833f1c92393470d87d89c9b01e47268e1f11d9393612a8e4b86c20a8c1174e499c9201e4010801900e6027413688ab0a5a035a724c33f1c8a078c3f04e4780f6129c0a44e4580f609fc31082f2938b00a400c8307061a032a442c8b3061e2212485c0d7121626b44e28e3b928a1a444c749c581ae242c43d89c51c76227c4c185291c8625ea720c7430f431e8c3d04e3b81ae21ec30b8691127238c644a85fd0a4614a449a89311c4b15ec26e8513055e19da485c0d7186a14b44854e1b84ae26a261ac3110616006401480ca938b0ed41d28403026a121a4e0c15b10cd26b63428687125926a62c0823292df078c44449598aaa068a471c1e311c5242e44f868b1165) (ReplayFast.packedGroup 6 0x33724dec1f70a9526de07980cc935319ac2c6499386d6171a4c3c28f01a125ae38887848dc71cf437147038f1e1c0a3b8c7a90ee1251622c866b099e12c24a0c07b015e384a49cc351048d24b601b8080925718042fe84b4924f18042fe84aa92270e7c1ce8e0c92170aac2e1851291ef075403948e3899636fa448c0a901991bee3c786fa90ff165c2c6487b883a12aa433c6390c8a171a3c5c22f0b211bde0e38e02844f1e143c587a70efe1bdc370822690970e7c1d2883185060a0401a482d806e072c7004721878e0f2c669457f8efe1c82259c77f0f1512be25983a9095d15e62bf8579077120562fe8345125519e62fe86788ff30b840ef47ed9b921fb44a0867f12891fb6343868d13911fa60b68dd08f871fb443d8c47130d1ede1da83a5080612323cdce4910011d4e3a9839a8ecf1b8c39e875a8daf1e6c36b46cf90021a2c3f846b58526076a0adc22f037a161a0a6c15b1c2e20140a683110d9d05363b38e170d9e1f0c3db86b50d9e1a740a689128f871ad40ad83b5074a212c42946b59c2e056c40287671c2e1b3c35a87b792161f2a3b3ce1711c61edc3b38157124e13343f847b79c2e1b3c0ad831110091d9e70b87c68d9f056c1da807b075a205436781490fd212ac3db894113161d9c4e486890f860ba23dbc6cf00f60ed40a48815075a1fa425580ed028e0d0c19282af0c02230c24883b703ba0ba420e8e17105a1fe42b6858d0b221aac71f87f510121f8440085cd0bea185433182cb0c0a393c3db47f980f61b3c0a483b5102a0eb43f484ab083a03b40a382af0c02145c3fc482d9c2e1f923fcce1700f61b3c0a483b5102a0eb43f484ab083a230c40487d90ff215c46af83831aa92076373880f8f521e1a0eec67d03b91fa603c80a300f61b3c0a4815b100a13440ee82e88d9f20540ad86cf05d21fa440782e902b60ed41d6881d11c612d403c80a3086620c240ec1dd10fd1fa636782e9102a0ed41d684b111c621bc433868911051b3e40a83b5075a1b3c25889128d9f01e44b580790d9e028c41846cf8cfa056c03c80a311ee1b3c402832b0d5a030c06088010fd21f7416585cf12711d9e3b38940902b264c0ad807b102a1a643528941131605743b3879510fd2056174815b1c2e0774402480f83ba25023e1c4350d851db63e1892d0eda20723e1c7c3101e20523e1c1651381176e2f0860a829b0ed403d83ad096212ac20f814c844b0cfc353836082b7176c03d807901461fc41128891105a1f0c0ad88f7067a051c18682f7056a1f543f0822f03c61f62416c913044a176c03c80a30fe2189c1da83a512de10bc24287e908de20b46b18d4f071e312a4b7c3b5075a38cc19f84aa922701ec0a48912912301e405185db0c4e0ed41d287c71097122c49342258bb601e405187f10c4e0ed403d83ad0fca1a3c448884b02ca089436181490f8610d425545db80f2176c4b589b711c626a44b783b5075a26f41b0833f096a2f9461a807901461f1c2158e2e986b01e40a980a30f852f964b783b5136e238c1d689a9137a0d8419f8be3886612d24dec9a905d20b6406b49b792de23da4d9c33b1c9526b615183609353176c03c89a912d5249e03d8079124e31bc0918cf693531af44c9c0791307028c3fe42eb84f20414175497f84f20baa4b7c07b029213442ed8079121625ae05187e4927b0a941508146921701ec48545db80f224f417486830bb6391c05188088bb7176c47b495580d60272431c327065a218c3958882927b176c03d88f709a20522493c11d023e32223dcc7b90f6d176e1a6807902720cac493867d014620c436780c101861f743f482bf0bb624e64e28e2106a5249e174868d027201e40518e2d1061244e47188f780f2244a471c07b11c633e409d8cc891c701ec09e813f19691fb643d893c8e63115c0a081088cc30ac41b044a591ee0202174c07901460892113c07f00060422112cccb17ca2f8c03d88e30f960ba449387d9044e089411489390f8e391c0a488090922129433087ed0f6e1ef43dc87a30e7e1cc44aa87c301b60a7416782c31002206c3ee495580f6038406081470fba0cf46e087e4927301ec67f8079023a323a493c8e30f96230e03d88c291c701ec471491381461f2a174c07b1c2e0ba43f2890b867a0d84152814685d3385c4858ccb0f8e01ec0a4849117ca33fc1da83ad11222024255832d01da051c1a183470fc21f64174822903c6196c3ea87b706261ee43ee873f1b81242e03d8cff00f2323c1da83a5023604846b889078806121a47bc6e30e7a1d2a461c347045e0ad40a341e183c2230a126c6ed012d078603d81e101ae0934471ccff0276332a46bc7790f4e1d52461ce171122391c3e548b387a2014404188899bb6024a126c1e100f2093412080a30fa109364d480791112028c12182410faa09343ec41e19c2e22bc1a6802d00420eb44488e47106210cc21e837903c20eb4010802d06f21f643f687f910020dcc7248d61043e337a448c07b005a00ac00c8021075a212c0a484a90696051c70287f102ca1f0a425c7cb02ba1fc2418c7cb02b21f0a416c019004220a607e806e8e4f1e8c39347378f721cda407c15d101d1db60ac816510dd1d9e4c58165106117260d8822f054207621fbc347045d07761fb85c901ae01ec03c81dd099a12040a482870ece1b3e36787c68ecf))) (q (q (ReplayFast.packedGroup 6 0x1fa60fc87e89e6f07240fc8dd09e6b191c2424dd38a92374c0404f3388a21cba798ce950b8d3cbe12280971e5b1b9438e48f781f623da795c3d5027e025a794c21f0dca1c446fa8f2780163c12792c6e51e1d3c8e01180729e4311940a74f1f813639aa78ec5370b193c6e1ea84571d5a1bbc3a94f1982da060278bc0ad05753c56746849a9e2703cc0684edb83ee3b6a729c7091bd9393e0fb8e4e8f4b14cc0fb8e530a911cd639a87a49bd307dc6f44f11807e13dc1b74f0f80a20f440494f0d88420de24dbc3ef136d241e22c8133120d3c2e15a814e9e13126c20483789e0f088c04b4f058a6607dc0f44f03843e3c0629981e89dff015c302c3670c0937d61eb8df48a7b14f42668ef69dfb08a46f04efb856a08c277cc4e106fd3bde24584870bce18642e34ef58686045a779c74f0c553bc604d821101193aee09f84bd1d753bbe7388ead0dde1dda776c139012d3bae2ba8ee98f221bb2773c13b1c413b960dc84e302e53b8e27b8ede9dc313342424edf8a621522227c44f12fd3ac60808eb09dbb0f4c3784edb8a6637f276cc3ed0b8d3b5e1b6893287ff0ffc7494ed5801637ba738c4bd1ce13b4e0948ed1815e045a767c0a9001e034c1428184831f063c01a4ecd827a3b2e22b8108930f03fc4c34ec988420aea763c53503d137061738dc09ccf114409d8e6702113b1607d80549d8700940d14ec1939237c275fc0ff01f20aea75ecdd5012d3a6e1b38e9a9d773ab475cc1670e061baa75bc6e51d5938660218e18928b04a44a24eb5808a01bc0398eb383a6028a758c0f705753abe02d82ba9d5b0f5409f80929d5702bc754c0431d4f100c07e80cc882f105c1f64ea580a20f4409d811d1d47024c6ed807e9d4308a404b440787761934203848c9d3f14dc6f8c07b1be13a2e74586e69bbf087c0b68dde9d3b0efc10b8049011d3a6e29b8dc89d3307fc0404e9787aa050404b4e95819617bc0664b178a162c5a749c53b0a72171a743c03d043e3a1c6f04e9183f2391629a816d1c893a3e012806c9d1b1cbc3bd4e8b8a6a1cba744c41907d93a061ea8e8081ab00bc0d040cf81aa006c0674e878dce1b6c742c1f501013a0e23385c699ff193431d845b19fe171a739c537041639ca740c141012539fe32385608f331b8436c86cd0dca1e6273ec00b0129378e01d816d010a378c6f74e7b8f0639e637386db0105384e1eb8e129cef0e741d585649ceb378c0f44e738b2a1592723c3d71c8d39c622684788e971d2c371807e9cdf10840784e6d80160242735c04904120222734c66b095503ae07380eb0069399e37d86eb0125399604c8dd503d1398e011806e9cc305b40f44df187ba37c272fc05700693976314854a9cb307dc72c4e5b883a0dda72cc21f1cae1b9c04a4e578e2614cc10f872f002607a272ac5330e5d394e37887849c97392c0f44e5180aa01b2727c6f10f0a37f2725c71b0ea5391e0278df49c8b08a40f44e3f889a1d4a71ec16f006938ee26e84fe9c03380415d4e359bb2114408480110de138ce02281d300d938c617381ec9c5f02bc0894e2d806e01fa712c5330de1388602780929c2f0f6c1bc4e13809e08a404a4e0d809e02526e0c53303d5251605780cc9227000404a47c1843e025a3d7c533043e07aa3d6c2231bc11ea60a087310f4f002404947a3801602623ccc095001607a23c1c21f1bc11dfe10f80948ef307cc645460587b238321b7c36306dd103e2fc840e882317e420845f38be61812209c5f90825197e2fa865e8cb717d432d46638bea198a32ec5f50cb90a2613b82888ed70c9c6e0476180ae244a3a2c3dd128902ae3a280aa8e771d1439d473d8f461d8238dc73d0e351c3e39e870e8dfb1cf437e46ef8e7a1bba397c7a90e5d00563d480148e131ea438447638f061daa3a8c7830ec51d3e3d787ac8e9b1dfc3e046f18f4e1bc2399c7a70ef116ae3cc85aa87371d441cd472f8e9e0e6a378c74d07350a76399829c8d971cbc14e40ab8de202aa00ac6cb0029382603d81489bc30f446f047298bfe1ca211ac5fd0469371e03d8e1295cb0b34572411580f60452088c07b0221045e03d8116823301ec08c437f86ce0dfa1bbc36706ed19d62fe867494ef0b2c53b42f384fe0bca33bc5fd0ced044e03d811287db0da41f6408f80f2023a044c079011119ee2fe867a8a2b17fc28a4dc38bfe371a28cc5ff0a3114462ff8510921717fc6e145138bfe144a28bc5ff0a2d0df61b3837c86f30d9c1bc44e786d6139a0b9c28102e5023603c808c811701e404544298c0210a22dcc5b91215381e355889c90c70cac43140d78cfa035a5a9c0791c111e3e2f98b528efb1e3c3be4e058a1e0702700c28f019537261ed83b888b7117422d493587b224d23c8c77f0f2136fe32c857680ab014c02a82ba834f07f404240778eae1b6c03f407580ea005c03b419f834e00740cf4d7185b6032a22dc45b0b8d1cd614e87450e691be63d486f88db71ea436d4d618326076a67fc369077133e649789470d0a24fa30fc61f0cf133de5258a410d0a291a66fc4c908f5337614280d0920f13344834ccb808e049405780d2996b03841a38146991f00940d04c6f89d215223c3c7870f521d5a623c46f14b51da63d18768986b06c41184be589a6122a382c73d0e09272629f853d0b8d27064e08d9f07aa336a4e0c3cb078e) (ReplayFast.packedGroup 6 0xe561ca8092908321044c5847512953a9e3c3854a9cf7194c2b3495d801a0252429c1f51cf52106420847108e62572420c84108de214a436c493092e21b23f8c7f30fe200d2414c043105137c62ef860a97f3400c24d48f78dde1e023e0c1b503b11d860218f231d4d14f66c2853d193233543b08ff511ee3644260813f0f8123de7f9900f1b0a14f464c8cd51fea407c3b08fcf18aa1d1409c83871af63ffc3e0c3df0eae1d5436d86e51ef914f666a8d851fea407c7f98bf717f20ef4814845f025a1f0409c813f1b8e364401880b70a7a37c23e0cd851fea407c66a876111ee354c3e086ed0dca15fc3aa821f048e409480b83dea0533f3c62a8d851fea407c0208cd50ec223dc6a98d0902763d341098d2d204f087c0e38f2ea04b11641de83511b32192c26781370915407e80f8d8ca0470a4c6eb501f9b0a23dc6a9900d0eaa1b9480f87c119a940860918082a03f36148068fcf18aa335409f8d910eaa1b9447b8d531dfe1e0c6bd501b826203323b0ccd511ee354c10f901b0ec2326280ec045051607540ce47619f9e31540208d85079607c47a68d8d201a1d541c386e51af604c404b808f027e1d8280dc8f703ea354a80cc1371ff9405e2608d90a02b05b46f74e9980763a62328c6510b8d404e210850f05750d7e092835e9f8b0f547e25011843e3cb63bf8f2d04893ff60248ffca01f23dc2d249c98b8e27241b58f5ca01b131c1ef500b876216427fec213011d241e1de89069fe7167c47bcd8511ee3ff272dc3d91cb515de2bb80949fe310747e648f79b0a33541e58ff319323fc43ab87550db61b9447b8d8d0246402a47bcd8519aa0f2c47b8ff19b0a0f7c6c284c11b223bfc7f848f799aa3fcc3ab87550db61b9447b87550dca1d5c36d8d851fe632641e581f1010200048064ff39b0a3fcc04d804100e2015c7f84ff9876200d247bcd8519323fe4696804b19aa0f2c5fb8bf9201a01340008eb511ee01fc07b811b023a342414980af08be045c7178feb06860aea806cead0126364409c813b08b234240948e2ea01701fc00080931d5a04e409d8d911a121194804c1271c5d11fe23f80d2991f0b8c4904793802e323a2bbc6ed0f2215da38dc5750e361e4a803c05706f5401626e8510a0071e043778092a0031b843668e909fe736147f98ffd872631527f9c1d31b0a097c1358ff31fea3ff47ffc4c11dfe36427fecd2d07be1d5c36d8ff9193201047fdc1310111042e228813b02153fe601d8ff783f202027fac3cb19a93fce6c28ff1870e35ea7f7c1f519311d863b08d90812304ec0b487010dfe1be4372809701220e5400481089fdb0a4c0ce4feb839e05bc0ce4fe989f613e42e34fe789723f961e383de9fc70f241ef4fe188a2047c0844fdf83ee14cc1ef8fdd8f0e1522784c44d0e661b9425e8ead027e0134784454f87760ecc2a7848c9fb7087c4164fd98406020279ac397040a15226fdc6490ac516a66fd808287f30eec79a43f387f216a41f9441181ba10427ebc46f0baa0fe27eac2c50be53abe02c8eae9fa70ad40ef4fd18f521b627e7c3931b093f3622c83d909553f2e017801d01a137261b38dc89f9309b47ca4fc7823a3de2761c0171d853f160a08e209f87275c1b689da9f83194c32884fc9f7f04d40674fbd8b9e17ca7ddc47f0bce19527dcc4a7069619ea660cfb9197a13bc6604fb989e613c466a4f4d877a3d322cec20b1ec1038e13e82830b39037e07180df00693ede01e80809f430f2c04a4f9f9f3e3e846274fb58c9612223d4cdd90dca0f543d44fb38b263d827d8c57f1f5f071c12240e981d200d27d6c5ff0bfa16427d5c04f01213ea63078f690c5a3e9e3a787ba9f4b124c2084fa38796025a04cc05107a202627d0c391071635d27cfc38d070e0e4c62646d38da61ed27cec52315612cc62918b309f371cdc3d54f998bfe17f42c34dd78096032a398cdd70e613e5e5dc8de1180d3c5e02580cf019a09f478b4f959f2a2bf42958b649f2b14b42938af49f2701540394889809e222243fc66b10fd3e463d381089f1f048422881089bf737ec23c4f8d88a211ea247c44d078e1cba244c4890742123a736c1f7043e091c38f871d0e261b947368f049f17047410180829ef71b6c3728f7b00fd3e2601e8f429de301047784f878cb212727c2c76707bd3e0e07d8f81851a032a7bfc6e10dda3df60408f7b8002024a0f6c53303d93de601e807e8607005c011845f025a045c047830309153dde0fe89d09de30efc7784f7580e610d41bc4835851220d407a456b903606722b1c563074615aa7b9c57d037a144a7b8c1b103b1045623281148c3700d441881b70575186630c861b07713dbe19a865c9edb005c01281a49ba700ec2788dd292ff18544bf4f6b8baa11d43164f698c1e19727b3c5d5059227127b2c57b0cf53d8e2e786871ea73d4c2f94f618a6e159a7afc6170cf13d7622c83dd07713d6e01d820501013d66000807e9eaf08240474f3589a63cd27aac3ed1d253bd677a8e2e9ea739041a94f51899e39a27a7c0471e9b04cc0474f4b87f610047494f4988ca3d1e0928e2e9e8b00dc7a1c12300fd39a61ee8e689c631c4c36d853303fa1cbc040844b000a38c408b4f419bb6384a79fc6ef0eb53cf671a87549e7307ec79c4f3b8276024a79cc53309e2152478c870f8e1e1e32257c66b095d)) (q (ReplayFast.packedGroup 6 0x3c9a7f5c27d04fe0c827f2c28304fe045a073c0e701c2375a471c4c111c53e96057812700960a4c0694e8388d23a0a7c1c4c11fc93e061e4900c91ff194c1dd840311fd3dd61d08f63876615a27a9c7571fcd3d3e7c2807e9e7310642e34f37803e00cc0ce4f278516067a1d5c39d075615a2771c5ad0b76140a6dfc60101da0aea087c31d021e0c8a1e9c3d31b7d3b862f285029dab1c5438581849d7b3e2475bc767201915be1cb856e906b0b0c41a4e67823e399a72bc1f71cad3aae1148ebc86070ef41814e7b80ae3dd26e9c2051ba5378e0fa8de28217047c08548418236210213dc0431f0502ae13d80aa8f5f07dc3d748e9877e23a2720c2c5203d38f60228fea8b3b0cc42ce497f866225fa20bc461082d37961de8f4e9bbb0ef480c4d498756159a53ac293033d292e5398a4b0d1a29d2659c3bb1cf5320e114813f1d792fe60948eaa95cb1c346f649a58ca623fa4d0c6cd03d92676226849a8adf113425c856f1fce235c24e499789763e1a4c9c0ff1f01262e2f684fc92f703f475a488d911a161a4b4c045202d242e26e890a92cb1b647c4494f80963fb24a0c129128124c61008ee29237116477048ff88be04bc24648e984320232465c0451bc9230e75880728ec303f43b048a3a01a1d9c81048719daa37d2423c3d9077120863aa86e50eae1c4c10f8f270efd1fd61e5875720191e5605d80348edb013c756476b889a11ea3a1c16d09e63cda3a0c6d50f5618b239fc36913251cd610b85688c7300e431c465f81023adc36c465b894e19e231cc1c91e71166e1ea8f088b1f04fc1ea84bd089a2fe22c4c3d501250d4e023808e866f087c6ee877e866b163c1d58588865b0efc0474305815e0442174c36700b638f20f0c6130c59056e24a841082ab056c4d081e102aa0cdc4d2415583c2056c4d08639066a24c403d82e912360c14179884706860552174c33512620cb40f0867d00f60ba430a873f0e6e1ee44bf859d0cba12442b6835311d204f44388347131605421a9c1e10cfa0cd449882e90e861e84659815b1342078c4cb88cb0d56097c18a899d11fe2b942e885f2866f1a644cb433583c201e41ae8c8285d30c9c1a9897b05d2056c4d08163066a211c4748319047e232a174c15b1342078433e83270ed60d4c47f897b062e058c423415b83c2056c17489310d4e265a174c2e912f60cdc0b28820866f0ba44bd815b00f605743ca8870866b05940ae8821196a21c2174c15b0e56246c19381e10cfa1a8419a8353133a1d0c2e5829b8f4217ca0adc29b11d2056c498862703c2166c36286c30c120cdc16382c9114620840d8825305d10cde2cd897b053623a40ad8931066e08ec0ae88c28b370a6c47489a502b624c4196860f03c219f426883351c1221c41a9873f0f721974801856d093208cc4b2823b085610c44a78f6313390d4e0f083350cfa01e41a9429b934a056c498832d03c219f403c829b066a166c1a9c3530476320a2cdc1e10cfa1d0c3d089970d6e26742e585f2866b0b2c164899d087a208214dc1e102b6189c361897b12622694307867d066a0a6c1648821087610d44a789651b9a3e943b287aa866b25ec19a815b12620cdc11d87f500f2059404e806b10410cde0f0815b0c4e1b0c4bd89a512620cb433e8337129e0d4c4d2860f03c219f43a0874f1b990cde1da83ad085a10ec19b433582b60ed41d683350b9617544ce894f085a10ec21b833789561db219ac8a302b624c412082c7066a26744d2832d03c219f403d83530e7e1ee4801899709221adc0a4897b092e21c219ac9a502b624c419681e10cfa3d4a0adc9a50bea078433e815b11d20cd42cd82bd05ba0b6c16882d912d2267441088ff114621c42e585f304ee06a406c873482b7269430781e10cfa01ec42c833b1146056c35c8257133a08cc11785cb059a15b415a85f30f3a1ee432e865b066e12447fa415b8676056c12a87f482b70edc1d6815b0465166e4d28997066a183c0f0867d00f61af435c897b133a172c2cd88a3059a17cc3ce87b90cbe124424b849310e2259419e80ed02a1166e0f086b9133a19f4134814d04423dbc3de87a10be60b3c41082e9036a166a174c1df00d61fd20f0c01900520ba40ee89a103c2269433f8681133a25ec40d88a7887a229a0f0c2e901ae078416c833f06c20ba406b81e104ce1fd20f0c72b05d207744d080d712621a344cb899d03c2206c12f831c82ab055443842e985d232ce03c8c8381461fd2192c43b01950ba617488cb0fea09944cb42e983e20edc1d2807b00f232cc2b48d4919060ba447481e312360bfc30e82f311fe0be415083251262248415f899d06a6174472042e999660e941db81f10aca01e46a48c8305d209643fa4c8383ea07cc6414d4983e20edc1d28cb30ad215940158019034a068440d82ff133a246c0f188e904a608cc2be859a996707c403c802b003232cc44f8d48996707e40fd8cb29a9301e46a481fd1905230e4618870a04b0d04117501f8ba20a2265ac07b19693f562e88fd4a02f074c0d0500f8f723da2801c6830c1e197a720ce411fa93ffe2eb89c49c5b0f2c444c8891c593fd60a8887090bf050442f4ff38e9e1e7a75ec3d71d7a39122bbc3d70aed3f3e1f7836e9efb192c245498b856a08e22cec6150cbd0e562ca859c82130e54084476d9c121db24a5c3150919) (ReplayFast.packedGroup 6 0x1b643728dd90f521e9c6108eff18012ed608e8bb5098e114479283ef2256448c5b9512b87222eaa792c4790b521ddc0f881f90dc62ea47a290f316e516fe10885bf16f13c8609c827f05062e2c5c6813f023211945cf45c585520ab413f828302223c847f245bf8b7e09fc0cd8bc1071e444c5ba45bf8b7e0e342e28b7b17262fbc5f981231c5917161c68b9317822fbc5f9807b223217145f38f250db11716091902100fe07c401d90f3179d16fe5d5838f0b8616fc2d985c516e62e9c021807b0702397c86c421196f20844895512d824a2f22895c131008e0cb25f9c27f050604e409d813f17822f7c5f9512984fe0a0c5e48bdf184143ce0e990f2a24f194c7f5512587763a6a890c66b09a21b1272fc28105060d9c72f511986ce0a0414180431cbd444e201912297bf119408c40e3808e04cc0714bdd825e44625bccbdf16f20e3c5ee4bdf829a44845ee911300ae0e045ef5123808603f4836512186ce2f7c1c08bdc9053015c414511f8bae078288ec7271389446e10c832ca233117c7f2511788b20fe288ac0870145444e02188309e7b047c79e505f8dfe059a178c0af05e2417a823c207208d3ade75b8f448a27138428951118bda171a6d7cdaf097a36d21fdc41907f5443e08e8d04a21b0ea4246510b808e3fea1fdc0b707f54426258842b096943b687686dca20f1664883447d8ee211f2328c3bb0ca1441e3238562a20b02bc82f510388a2047c66f5101800a3c02718c11b015e38c2559c659156543fe285871a80ef01dc7c150fd89960f7a763ce350edd1c6e29a871b1d8d43ee0fd81fd18f53b7e45f817b11991e1e3c38ede9ff708347fd50f983f63c6287bc38d070634ca84ac38d212943d61c683831b412e3e5c78b8d05753b861b5839f0762159c7708564a1e7011486250f187321272877c5b702e543b63a3836ea1d7159c2b185390a053aa609a8ea8a1d307e45ed50d3823a048c86943f988060fe2328c653213118fe31f86509a6f07f469b48e3898e238a71cc4c91b5116d62da8e38a1cf3e1404050e5871a0e0c0fc8d32987b048c08e8c3c97b3048c5ec50e39e42045a870c31301a10fee1fd83eca1bf116449a50dd83a2073415d47a782761e9c7f04fb588063ed2448c3ef1121060e1428182a1b7015c039860b089143665d68baf0b8d435e1d9848ca14714d485150d582763f82869c1f919dd43460fc8d46a19f03f481c4d3783f234da866c653077615a27c3c3d708ae05047c3454f8ca6153a865c1d32193015c70c4ec580e23b1403a50c7867e16321a1c343029d430e11590c2a14700f485150c584fa0a040ce50c3845a0aea845c27d211539a62688e68a183012c14990a7129e00bc0b88e1101a542fe1ae826ea17b195c67b86870d122972827c38d209d42ee23583b8a173189c18e4fed840e3fb285bc22907a542d61ea86f0a1670e446335075a0ea1b82858c025003a01ba857c05706f942b6757842706fd42ae3488a66a15300bc00e80d2a14f081c53a46c78bf617f4363501383fa24b2336c3db0d921b14304866d1d5e0de4809837aa14b3abc30250a387ae428611487998f32020273ec0810dc21b6436686e51cfa3c0284fc22d0cda0cd247dc40111f542760918cdea137047409e904299bf18a466f4f13a12204f4789509988be04bc2455039852640e203bc11d00ed1dae25e876aa12f04d42444fb5826a3ed24c3c04b130d12be26884aea0a300f47ec90510dc142561c18da2a127117c08c5091823a3b32847c28b05c9272607e89c8a11b03f42018448a1170b4415d5089880a0a640685087851e033a842c50114c9420e34e8234a0ff072478c4e4f86c614cc727505787fa41fa4e4c40320ad190e2268e548c6f18dc32189c8a103143c1bf507f8162105a83ec17109cd26f629989bca0f707c46f2506b809241aa83cc3bd0266123282dc02f03493b460928ed09e27059c0548f12a07f414c3a440fb81f6416a746c4571d1a40fa83bc31303453bee1588efaa0eb12cc2a650738e223c12838c7131e0141be13e8281034541b6141827d01a141ae1098ffaa0d314a4535506784fa0a042d985c309fa068a07bc04301ee02b4066428d81f60a347df50658a1640d2831c1d5039e0aea830c2e703dd417e0938116a0bb038415d505b851e375a730c53303f63982481c9031fa940d629a90348d8712a43615059805e067282bc2931f7d41561c6838317fd414e2598de8a0630e34818505189663b6a822c4512089413e1c18bfca09b13dc3fb504b896a10cc258494b999604941de845f12963792824c213052604c4190504785260c72822c11f08f125ae100853312d5410e1a884c302d141060578741824e033227ac4f50e8140de109894e9e7b3cf4806496b92d640da498c22103ee24c24b5c96b1cc140fe09e8457093540f6407871ea07702bc09280cca07302bc0938dd69e2b113425e8f1492633b1c4b58930a06f13dc1008548a06b08842ba503387060e4462d50318706327a817c1fb02da14cc6fe870f1bd93f761a882489da73f747c1419b88be3b4a0c7c19b031d035600d80d4a05b09f414081a4a0571144090847aa0530e841d985668a9f0eec2b1854f0ad1407e25384a9088540662ff837ea02f083c6594ec782da3b1a801c1231ce135261ce8d489feb115c3784edd889a14d476e4fed83a2)))) (q (q (ReplayFast.packedGroup 6 0x58c0ae80831f462e2a1c7c31f0e3e1b6c048823b05560aa411780e301460a7c1b08a25071e038c048835102c6020c5d2431f812208ec07180a305560aa41178a2d063e024411d82490b490e3e0488351049202446158bbd07030f2c41083de863f024411d824901c6028c15582a9045e09f45108a09043605d451682470b3e15b413f8a23064e19f418f8a270d4a1adc3588a33145e28c4307865d1c821c9c3de431f8cfa15b4048823b01c6028c13f8a23048e0c9c504827d14420aa41568163098e1d344e9814f063219ac5188a330bae3ea2124c0e3012208ec1c0863904920c7c370857f01460e3c1228a2d141215542dc8a290a3e28aa1c7c221071d1d36123815d13c91a5610a831c863f21741c080910476020c74c8831023604745ee8a7b042a2efa124c09101c6150431c82490cfa19242c9831f0ada21741c0823b04fe09f40518a19147628dc5168a6d042a184c2eb8ba90c563a643d586db0f721d5c7b78f8314de19ac5db431f8476028c10f8a2c84930924048823b05520a7c18f4249812208ec154829f06c20e042d988310dc21b6c2bf875712d60f2c34a8725177a0d44124852d0a562c2c2aa8b408d2b20c436d875712d60f2c1e185370c720e04048858d0cae2ef4370874d0afe132c1a886950a5a09224b5c3df201a132c61248e9823a214a418c85d070220c4048485d81c6024431c82a9053e08ec4748361174a0d4411d80a310ba2e2a18fc36104fe09f43298135063d23a647480e30c72024411d896b13cf087c5c5496b814628b2474c0e3070202442c98ba3079208844748b9b201a1d642bf8791048a149481a48e981c602442c98ba3044218e411d8bdd11d2130488b8b9e91d323a426780a3144d23a65c682a9055a2e7c0a5813d09a62b12418c23b01063a6408d8bd9042a29ea31cc2ab012208ec154822e871f087c5dd438181c60e041c68b92870307d404840e3871e010407183bf1061038e1c7863908f2038c5e7838117a5038e02085c30b660a0413e821301c518e631c83bf071e0104418c2190262023a31cc38f08f2024431c8bf717ce14cc1e28bab03e605b410f8bf300a2399231cc0910c720e04603463992d60e0410f8bac871f02444f3883104320e3c5bb8b7b17122dcc10f896a871f279c5ba883104320e3c31c8bf6906320c414f82ab012208ec4f381d70b8616cc13e8b7916ee07cc4fa8a0b02f6285c474850496f320c414f82ab012208ec4f381d7038a2dd61c78bce91d3011c47441c5838a07cc4fa4a7b85520a7c13f827d06360c84324836093c709f44f149e78092024411d82ab053e0a0413e821313c7077c0ce48779baa398242ec21f144920c6048823b0149038e27e81a481232de404880e3071a2eaa23cc07913c5059e5b9838f1755038e071816702760474716883110ba11e47bc8b7a90bb07c4879885d03fa2f6a42ec20521d1216e3ab8f7b0ea920c60718167023a020c23c83cb02761b643728093009a0aa41568103028e010c140828310b620c4132887710f200d2418c7cf0f9620c242dc85d10b620c223cc1670276038c08e86d907961b94049804d1e1e1ea47168b7f0c0a2e1a0b3c0e302ce014453d89e7071211e45ba49e794f6059c02880e30796279c36c86e5170a024a4f3c9e70106046c2e24b8582ce0e045f944798796171408d80830db21b6c372875701263ab409c8479201a44a253dc16701c607c41c481fd171243cc874416782ce29ec09385c493cf2f347ad8bbf0f9b081c879447984fe0a0c8494167820e059c23c8bcc82cf059c5e0847980f644620b3c28104fa059c23c84f72232006403d8bbf03a6068a23cc1552231059e2e185b309f9041e8278be681c7170c2d9810702ce01e407184790136010472f8b710f9a01340288831180e2f4c282904d17cd1f3603c80411cbe1b941e5827f0506024c75681390f9a2f0c5ef8c048f9b0f2c372809302723ab41b289e70f992dc610490f293cf09fc1418119089611943788533185111e6083816716e204940838a7a81c7038c0b381070eaa279c23c8b718b8a29ee1c98b7488f311e489649e782ce041c3e681250b891f3603c80411cbe2f0c1c08bc081c7038c0b3c10704fe2e34790819b00f60f2c5cd87cd07963c3c7108b9522322dc2083c3cb020e059c5cd85bf98420f2c2df49e38082397a0b3c16710cb026c0208ffa88f30f2c806416782760f2c0238393170a131c08f845118421bfc3b7816708f203cc1f7906c8f9b1b942dfc7552019041e0718106873708346f241e581362d4a083cba105520ab4081814702760f2c13f81e52226027c5b887cd13ce388408382119caa1b9a0f2c13505520ab408181470276273404f81e504ca2a0a0f2d0f314f607ec5c8409196f20aa415682110b7e040c0a38bb51716278c889813b07962e6c2638091041e216c88c8b9507022e4a048c451027609fc048810b10ca1bec375839b03ca025a048c1f108a2047c09d827f04fa079c0f18e3501221dbc1a690b908f5278e5da8b8b02760f2c15482ad0556040c0a3827f013e2dc43e689e71c421bbc10789e303ce078c4f282390a6e16546598b9b08a21d4a600c38117552ed65da820f17df04d48934bb5823a2ed41e5813b1c5a2fbc03f8c010db22e14610c6e51bb21e9a5f7c001000600f47338bee98030f2c08e8ea500fe) (q (ReplayFast.packedGroup 6 0x1a2c4ef49f1947e1a2c51c49eb93d61a2c4f849ef93ba28f408289ee92ab276434589dc909f32240f98c7e8a9f0e941db8568892b32b408e8d1883670e7c1d88568832b0eac24a8f63096101a618583070ac609a40d98069032a076a0d9c0c706160c1c2b1826907560abc0d98309065a255416a81b50386153c54e884f039e312c1bd83610b2637145538b549b8b34a46c78d4f192a08847014a9d860e0c2416a830b0ac60abc1348aaf109e01ac54e8c20955f1af41b04aa7a1ca40c254ec30b060e213c035856304d20abc16a83610d7a27a2427c3070616158c35ac2690d6921265578a9d08de2a9a197c3a5073e06ba175c3b7076206ba14dc32f05d5062e14d87b080cf0b540ec8e0f00d2019c0cb818b02aa149c428884f006905564248155006935ae1d3900a982b275c2e789dc96c30b347de4b559436149c50b4b4b8a2a2bca5a4c4c11b012ba65558b6094ab0e748864a5394a611c42398b4a94a72d2423a8b54949b13041c049f389720e024f4c11b149a305224bcae908ea2bc224ac39d074212c2249ca53092a27cc24989e8892b125424b8a549aaf0cf40a541bb867606ec8454c8b80b60f6c8404c7982de0682625c6b910352e361eb85311719310e0888304985715144ef4c298746435a208c4990821294e5308a53093227aa5b1d0af06f20f6c28346bf8bf617f435f4af987720dac5b14af795ee14842968af8984b2ad47ce8a8e96cf159c8148f5482230cf40884b6586ee01725b1c3ed0c4a171a57ec5fd067e422a57dc33b0bfe06f48454af796ce149457e41118222051a555c51d15552a9655289b895e72bcc28e852b0a4e2bea579caf30a42149457b4af395e614b45b14b6196c214845b24aab8a4e2d9a088d0e302212a860dc8aa0954b14a4456498f931e37145b24aa1837e1e52526c47508e6293253fc56709f929f653e8a7f154212645554a7f892e12545524a7d94fe29f42498a86984330544ec846f13ad30564ef8a5108e2297a603c37b08511e560628794835f06cc0d747bb8c260cc47b487bb03ee3bca11bc1b1046d301609d87a920bd300621c89d897cb01f40514bb787aa2eda5efc6ef0ed9197e01e865e80271c4c72a822100263c125eec13f172106be0d7803497b704d42a74b77852638f237ac3631db9061e2668459083a181449a8fcd00b21bd20bfc187000a05fa5a3cb471a42072c6214b47838e072462545bb8b8216ec2354039807241fa5a2c5ad0b76141257ac03302e617042dd84e52175263e4c78af50a362be24c7c5290a462d821a9c13106a525de15782a103ad25ae22683d5009e3962387d0f90e1e37a24b1c9631ad50d0e1ea8123176d02ce4a0819b025202cc1a148ed823a23b24b1c38d1aad23b63d486d91f8d1e1e3c38fe2910707ec7224353877e08641a9463392d604847e8462f824a3a722d3c62f0b4e18ca437c33d029d21b6436898f12c61264437486d90da25dc24a888291a3322c63c48ab91a222ac11e88ec96872d145a18b77168d2f660528e0a97a73ab479f8f82968b195c5a24b3b8d0e2cea5e7c04b21112f361c69032978707cc80a44e789f2139a505c2dd14152efe0578ef494630efc51843fb88ce0fea5dec09118292eee0018ece97730ecc77b4bb79e12163c36c8f58976b00f47524bad88ca04e408946f187aa1b94378800d1d592eae09083d7027638d436c8f430002000c733487f87ba21fa19bc001000a0cda5d4c15d048d2e9e09280888f4f1d5c3d38754974b04ec53f44e782e214342734ba380fa029a5d0c2170ac92e7e446822e972b161c446861e9727088c37b4b9187ae3c1a5c6c1fd214102ce02c80b306f203b46e34b8b8036398a158c2b1045d2e2630e82f2970f142c29883cf0ae92e1683b81a096ff16041a4867696f317947138504803b009400e8070968b2d0c5bb8b44846f0d1c11b4b778d0e2dda5a2c67f16892dde3468b6e967719fc3428b3a96eb00f487680848e9700f43a5836e96e713c463d4b4189de13cc640425384a63dc2243c45f0252121a3bbd00302463bbc3bb80010dc63d0a178c46905e12c2e3238be494f70f742c8858b0cd61692524c203043e39f2423c46500f60d9c4234a3b9baa07ba51bc2191e991e9e37c86e50f4d28c610c8a2b8c923eca514c20320421b8436f84b30ee639741cc909c927307dc10f8e5d207a24e2512c3511cd9288e0958ffc89c706e42718514944304ec7874a0b8d721c9244fc04b113d279e33f8a488a7342f453044e78a72139a4f1d0710dcd26a61dd86471f6525ae090807e90bb01247ab483189a63df22c4c04f0b1120860488bea8f7b087c37b438f85560a7c0ef838e8e9b00146f7465d8806033a31cc3dd13510e3e140827d0092085c0ce431f83ea428a124c53707763d720b3c77f1f621bb2071c2ab053e0a044f1409181c6024418f89e7049202441c78bb90406059c3ab86db01063e2c08d85c5174d059e1c78f83176e059c6008bac82cf3bfc0b3438f8122087c18fc24901c6024418f81f703ea2e8218fc0e3012208ec12480a305560aa41178a09043605d413e8a21145a0c7c1c7867d0c72289c35b86b1145e28c42e582c5858a39044b9879f0be518e6048823b01c6028c504827f144609f4510829f098e130431c8a25061e08945188a33223e3e9c2ce46398e3a1b9438f86db01c6) (ReplayFast.packedGroup 6 0x2bec612418b8cfa135c0c5859d0baa0d5c30981e10f621eac3d087370f720a6c35486bd0cfa056c1668acd0c362db2166c67d05990d5e26b81d70d521af41ab835d02b60bd430a85ff211606fc455461596622cca2cec6bd05ea0c2c59a86bd0cfa1aec39b87b90b3a0c2c35486bd16dd16761858615053625fc2ce81030922355c56746bb8316135c35e867d02b60c2c3ce8b6116d50b3616685f283171af421c830b16a21af421c82f5165e135c35e843902b62d3c33e82cd0b96062c0f044d783ae1af421c84d715d5075e24a835d00d20c1c18482d5032e031405d84d303ae01ac35d41d783ae0cbc047849289af0bd418584d68d772abc249461b92fe167408184911aad135e35486bd0cfa134457384d7020604146ab8aba89af2c044bf86150e761ed47b58afe892b01a4149863109a60a4c05d80c506ba0c1c16a8495151603f40eb87d50fae06ba24ac29306ba0c1c07e80a7168e27d20adc43d02b5124e42781f503f234820adc0c706120c2c07e815b14aa21220adc0bb06120bd4088815a860b30f46184271a21e32520adc61b02b609f4185830700d217b42fd8a0b018e02ec149843509ae03f41848489018a0bd416a83050d760e741d283a1095a125436a832d013e124c57e8939035e09c236ac0690526140224ac39d092a31a40448d8b13b60e146d346bb861617b450585fb060e09f45b385008d470cfc33c461b82b609f4185830700d217b42fd8a0b018e02ec149843509ae0c2424480c505aa0cec30d807900f60e944b78841196a12545b3886d168a1a8c33c463186a6140230dc33b0376186a26bc36b073e2d9c282415b84fa0c2c17a830900d217b4063829302b5103e6a081f91951056e21a8a0b0bf61aec54f8aa9156e2a6c55185d504f2184c2fc83e107ea1d743a887650daa1ecc0ad84d70c622a0c4f885411aae38ec2488ab106e6103a49cc33f0d460d8235dca9f155211bc55b4069818e01a2272c04509c916de024808889db1a2c50a4497823e2e92238c533127101a64ec806906ba099c136881b1f2901a624b830706120314276808f13b22bc414980bb06160b5403485b70a5611c22dbc06b065e075a034c30706120314276808f07420e7414985b700d20b545298a9106c21aec07e81db1f29125e276830706120314047839d13b22bc418582d504fa125c07e843313b6293a529c33d067e0d5c54e4a4f979a3e7a4edc37706f217fc05283551d5d1ede1d0839d067a0cfc25a44ed93b22bc4149806906120c2c16a8a8b09da125c21e8fc90f6d13b614984ed00d2294c03484ed05262d024eccaf1018a02ec2768069060e0c2417a830b0112276c6218a4f14fa27647e18545023e31da527cc711932047c6158a7c93b70c24578830b13b6293c23a8a6895e303f457885b715e60e4462f4af3871a2bc62db8d8101fa0e4c6284a8d951a3632468c1f711a12bb66b381f31a7d2abe020808895231af42d24a8d89e234a2528cff303c113b6528829309da2a2e035826703b513b652884ed1f922f9452847b79f2a1af43db4a5186122944276812313b6149c4ee4a7d943a274423a8a1094a313b41838b5503fa16dc034829321a1284e309829b1f360782276c30b061210f453e89e9086a16dc034830705ea0a4c5288a13142e28745068a11142a17e41f085d304f2184c1b68fd71a5236343ae84ed0da9294614980c50b6e01a4868820514a129f652a80fd174529561ae881a94a72dcc64c4a51852602ec1838309011216dc03482f51a8e31fc6218cef023a3dda424c0a513d1125e529884888e311c424b847308de2a2a238caed15e211c45484a3f8d161a0458f49f19d06441224bc497151927be09d885a91570a5c05d80c5060e0bd4185827d0bfe2bec84581b913d627bc312873f154222ac0a649ef876e3fe24f5c3b5075e00d24ecca5106da29a24bbc0411e991ede1b085a5055e07647ca45b781fa16da3cac1f511a11ad60d7908b06aa07622dbc5c100d20b5413e8293087a134c35a85b706160c242e0843914aa0b5417a843d099a09f405d82930866134c3db86b506aa0a5c6148795056e2bcc7ca8aa11eca0e7c1d78af88f2b27c484546b58d6a0d541348dcb15d11ad64bb83608b830c2418580c7091116de2d28f9489cb073c63c41c5852605cc3ca406981fa01a20cac0450f2601c204ec9d913dd01a618583070ac60c24063829317b628fc04e806913d209b44f5406980d22bf41858307032a43bc84541958ac61af47ba83ab0389027604e80c7060e2f6c0348afd06163dd41d585630d7a06540e2c33d153906562198a3f004a0c2c18383ab06f210f4034856321161ad42db8b4a813b28fc17a830b060e3dd488280c717b60a4c1a9806915fa0eac184809d211618045e58b9d124e04746ab8a7d1845027601283ab067a0cec1aa8977032a05cc772809d0b8213940e28c070b22124c6de8d45092a378c6b641c5986232240e28c7e953b2f8c26a4a3f80d228fc18583070a9e06cc3ca82f5018e0a5c05d8afd04fa2a747ba83ab0ac60acc1ab833b0b4614dc02e85910c4a0dd42868ed8953b0c2c1838563189601a416a80c721162abc300843e947f0c1c034830b0ac60d54134908b189627c62ff8af280d30c1c1858563189601a42a781b315422bca4f5c353014d27a64f48c2093b327ac4f8810513b2))) (q (q (ReplayFast.packedGroup 6 0x1ece094845f12822efc0a7449d893a087432b858c8f571cc47e2479d8f521dba203c1cb13ed0ffe1d9840707fd143e02d850f06f51da602b88ca8ecb14dc2ca90168e9b07d43a68e848ebb18f42e346f384ee0cac6f380ee8c3f0b743924413867e187a1f0c34720b903be2eb828881d303bc07440f581b60f8420986f301e91d4614980d08e7b14d41e787528e770aac154829f055a2e3c08f8b9a8e37048c08e8bc88def14c41eb87528d7b129404886bc8b8707e485145b3845200ec0fc8798894b20842528eff209d12960488c11055a0aa40a7809110422ec409f85b30f9a12922d9c1670b8616cc5ea850309e62b2a35dcddb0b11170633583f389a221ea19bc11d0276273211cc2ab053e077c833416782ce0cdc0fa823909490cde19b8bbd0472059c0fb84a4866f0cdc0488b9717aa04c474e43378472059c04881f317c108e60b38239066e02445ea81f906a62e5a19bc23902ce2ef404881fb17a908e60b381f121e617020b3c5c101221aec19b8bb107ae059c5cb847916e22ff45ea822921fd059e0488bb10b821aec19b87cd17aa3a4436686e102ce3d6c5de416781221aec5d8822907ae0cdc2e087cd17aa1c6c28482a902ce0aac11c85b3053e166439283f28dab3a446ea8e128d7b0e445c046bb82ce16e60488c1a89ff12f44ce44a9944e28bc3428a3287e70fcc28e8521160e155459343f396062ca42aa852716490cde0488be102ce306c19b81c31762088c1eb8f2d048a000402780510e3e2e045fe86db08f202045cb4337894a0cdc0b3809103962e041f9859e866f129404881670b3e059c60d81670b720aac154822104622b4457185550a3a2b820b3c1670b810cce6f4881d0efd059e048816709522ef42e182ab066e11e428a85b3053e2f8404d859716e21c9427f8bd509e2298c50b8a6704be148c1994167866e13b423c8041050209f40488bfd02b601441e881671e5a070c109819c82cf056c0b38bd48d6b202c30dc68710050cde19b84ed81222ec219bc4ed0c3616f410f8091066e2ff402883d10f063cb437383f30db61c4c5de91011fb10cde276861b0b7a024415582a9047608bc19b46a99baa3e8219bc21f0dee2f540228e5f117608545de833709de2faa30dc5bd09da02440ad882d170113b627685c181222e041c88bea89db12a425284ed0b7b02445cb44ed977a14cc5de80911ba61f345ea43379bd21e143c686e50e221b8c19b8fd889af087c6f4903d048912a62ca84a581222f821f9c091050209f40e181c717aa01144ac819c8667280c4ff851b13f90cb6290899e860b02445c0415b843e2ec2062c21f10ee1e0a04ec4a9069603b433c85bd085101a619980d90e59019e14980c500d20c1c184809d01fa027c03340bb8b1619da04ec32d0a01019e26b806702b60c1c18482f50616031406380bb01120c141ae89e9094a310c1f9811118ea027465744a58bfa309c60784cb0927297452f867f14c10fce16a830b05ea0c24183815b00ce135c06280bb060a0d7406389e907e60a4c62190d306120bd418584a50f8e1f2435a43f393a213b4621811d1a350c16183830901fa031404482930176031c26b806702b60bd418589e91886124c50889d1143a283450d84ed0b9e0c140f087b10e7a0e441f944ed943a13b450d44a5894a25544ef44d780ce1702252c9e913ae273c4ef8c1513ba27540f08ff316c10d5e0fb81fd19090bae1b5850283af00f4252836e838b189439f406780ce01a40eb81970a01019e16a806900ce075c0cb8357060e0bd41859029220a0c2c184830708720b54034806703ae065c1ab84752052352405d80c5038a0cbc52984d515fa10cc0a384b4838b0c2c18382d500d2019c0eb819706ae352405d80c50ace3d841db83b109be0bac485843301fa2d940e2435784d223c20ebc1d70a5a0d5a24ac4652209075e0eb82f5061202ec088829300d217b4183830b0a0243ac183830b20523524184806908720a4c24a8067074a0e7c54e8afd1542135a24acc29196614020ebc1d700ce0c1c18482f505aa095c062849513f2078c4fb46158cfe281a1abc0690bda0d5c26e82930a0510461cf85670a090d5e1ab81d700ce056c183830905ea0b540628af70822125613680fd06c2029c2198de5092a023a2cec26d06c1135e0ad8af6892b1edc26a4475985232ca208ca2f03c628f21abc2d500ce0b3412b815b14d5075e0ad83070612075c544852d152d0b3619d825506c1095e19d825706c1075e0ad83070616075c56e852d1639075e0ad8307059a075c58c835708662c421abc15b060e0b5403382f51612184c23a8411067a0d5c1b04411963e2b0c14d87390ed2104223ac22506af09b450d41d7860e0bd40eb852d15a5075e16685d508ea0c1c17a82d50c2614b456d835715be19fc0eb8f6b0f561cdc3dc861a86af089413689f4859b10e41838ad508720c1c0ad852d161d075e5698a131571062e807879c80cf019c0c586bd0872056c18581d716d611d45a741d780ce062c35e8439060e0bd418581d715f60b3423a852116990b3635e852116d1075e0eb847516362cac0f18b3483af2c3459181e3165d019e35e830706120bd454d8a9500ce078c54c406786120d7435e815b156a2bec7ce8a8f036202ec033418b8d7a0c2417a818b1536062c0eb84950d7a056c18481e31532) (ReplayFast.packedGroup 6 0xd9c1b58111017609043ca88a70a2215ec28a8a8b135a270c4e38683119624fa4d6c52d0f29232e15789ac914f14b44d747958482172405d811115161e544d78ad1136222a433f82d9044a26d23cac36b06ce1e54288489786d60d9c4ca872911491e561b583670e5215ec45888b50cfe22e2120c5c902220dac1b387950a221ca428a8f730af6209415182af124209041b088970a5624ca120c81b003e00cc0d18a8b114e232c4d188f5048234740bd890e91972a2c341852b134d229e45a868311711e562fd85c902ce1f3440d80bb1516007c01889b10f2a26d434088a68f2b02ec4d885c907620e7c4658937120615a43ca87fa9197206c545801f00621a3c453c8a71301145e1d8836b074e0d9c28b45c9817604441b5836713561ca428a82a3055e232c5528af306c224ea05dc5c915fe2c0c58085c915ba2bfc5818ab70a1204444cd89b912760b6405d88210f9902ee54583b1073e0e9c2b389bb032619fc77181d9137e0abc0d880ba95bb0ec41d38f9915b92ade55b89b89607232c16e893a95ff17245818aff0a4a22b2583c51f11592c0e2e48af31603146c4dc4af395e626e257fc2e111952bce1a68a8b06d2180c3438aa9133626fc2af85fd0c2e3b844108fe895d717f430b873e8b9317245758af3036622741964afd927e146c4994af3842a2bca077c2bf01dd2bce2e48af306592bee1d883a715f327dc16c82570b210cb628e832c95e7044457585c907620e7c703856905c2076415782530c1617842d68e070a122a2c1cf801f0062168c6b586791236147443d843d156225f2578c51d12a12bae2e485250a3a22922e4c5550b922b8c292852111612b9e0f1892293bb352c45ec1f5192117262e48ae71be2154428483b1074e22f42c88a8b06ce293c29081d51386271c34189dd127d22f60cb84fb0aa215541b583691c4627dc18e45c995ce37c42aa811115160d9c2e48d251a962bac2c081f3117a087c6664aeb8a120ec41d3859104a60b641a88521127d17260888ae70aaa14242e48581070e353469381f3117a087c66745c987620e9c2e4859095cf04442d148e581f62392569cad311692b8e1b58033003e15ac570c5df0a052b761b3836b0a222fa45fd850b13552b56019801f142d2b3e4dc89ab156f148c45648cb87620e7c49087250bbe1582088ca8b07620e9c465811117f616547cc411186ce2fa42fe85fb057217fc1d783a70062142c4d789b50cfe1a1c32c89b1126e2fd417c8311022224aa465c20f07620e7c1b58ab702ce16543e685691196140c2ef8ad504d62b3a568cad113612b3e1cf801f011a0d9c1b5851115ba2b3c56fc8db0a42233a56ac20f07620e7c55b81670f9a15a41b585030bbe0d9c2ca8511149e3bc41b38ad515ba2b3e0fc8ace95bb0d9c69383871a492b5646d88cf0a46221a465c20f156e059c3e685950066007c55d856b11952b3e64883871925232e545802714aa232c136836706d614445678ad10a4a2b4e44b868d11612b464d7868d126d2b3e4d8852511692b364e1852311692b0e7588e3295770d9c55cc1d3149d2ade410884e956b26fc4dc868712752ac626484cb1b012aa64dd89b90d1a24ea551c09f0ffd2a8630b89bf0d0e26e254fc9bf0d0626ea54ec06110652a6e09f8ea29533070c4a74a979afe0e346d24a9587a207a2548c2d913b92a3e10088cc95170d9c5478da5071a2a2a547c38315170d9c6bf83871b112a261d783a7209529f6394889694d306d428c478b9dae24a215bc5ff05660adc2fe878a94cf0e7c00f808d061a022a531c4c70ef1213e1d8839f041e213a52ac367149d294e2f284fc8213003c0058dd90dca0422524c04301362e9a330c2a50cc128f63aa86e5146708a47d14a2f80f6117c8924a179be215aa084c13b021102de14180b71fd1284e0de8e1b0b0d27fe2ff89fe942311847f44a0d88c63fa220bc8fb082d282e6aa821f19ad281e2fd843e93ff17ec57b4517855e145444644e18a2a145c270867307ba163243fc22d10fd27e61ea844d1cb10f861b1875285bf0b7c1f049f785b209a411242d58bbe13f207dc8f50d1a23ca03ad01d005e03ea00ec1d5008a01d400e82d5033927d6070834b094e052c40a819b09a927c62e5868b0be5277619d89dc8d5f1abc30f49e98b4e277e369828893bb093c1b0481190221e7a481c5df1415234648189c48ec73abc1bf44158bc2187a14ec5f9053a1d8c20a47a79bce3ffa3cac26d0d4e387c10c85a4837b161c0de858c8eff138c28a836b00691de61e587a707bd07a6101821f149214cc002800103d237543bf45db843e04fc797447591a21e543bc8c80888f11042ed844687c306c41f043ff8ca632cc1ff847488bb117424649db807607e44ecc3cb21cd275e5ab8b590d1a2cda4eac50d200d273e52f8a5d0d1a29024b7cf851d3125667c28fd892ab087c70143778c0217fc1bb490b84063f6a478cb5d16be1a3459e48bb854a0a840a748ab85be0b84223487ba1c2033243bc1311ff921b60fd88cc909f1f342b348498a6607ec2a448418f9a08540d9482d842a227a40ec43d00e5190631a86410e7d1f3631e864f0e7d1f1e0fc8eaa8c23130c7c345d389e63c622d5c0e5180d136e2e9861109b616aa3dbc1d3003a01d4060819c8d5314c41e581fd04521e6400280010d523c023dac5311ba5)) (q (ReplayFast.packedGroup 6 0x266c484843112da05ec45687290789113e69686291a510f161b989aa87130d9c6bd86291aed097e05d869315161a3c29e86291a52097c546897d114a02ec00f802709b210f40e4806d18a103ee54580bb01f60e2434983c50a7a18a469484f110d90f162a188d487132a2c3468627059a02ec55488db0a7a18a40fd8d2881f702ec019801f01f62c445c240fb8066007c07d8df1109903ee545868d0c4e0b3405d8aa911b626b445780fb047e2aec70e4295907e02ec5458033003e0f1414a831706320e2422781a50bca390c5508654889f02ec18c813114fa235414387d686af34b40fb835687130a5441f80bb063200cc18b83c51516007c0ce8b79164a29f41c48033003e0674447854b11490e261cf801f011a090c57983579a3a026c1c44295878a20fc16680bb15162adc55489c30a7a141414a83570bb207c40ba8033003e0c4c1808213170a243c49284e91c820c9c2a687230f121cdc3b983511a9e321423d902b089d0d5e4e1836b06ce064c39489a30a362b4214aca8b13861a1c4e580bb059a2aa446e8295115e03ec55d835703c624940958d22852b02ec1b58033003e0a540d045059516270c34389cb01760b34554853d073e007c3df88dd106a03ec11f8a7d011a2154135809b116a0e241b5817702f2243c4d185ed0a0921560fd8d1c906b02ec1cf801f0b0229f404682590b411efe54582cd155202ec4038087110917661328806878b20fc1e287bf062621542ec80bb0d26268c1b583670e5214744d845d9921e02ec34989a30bb222d40bd8d29106a2a2c21e84c9131920d64198857085a25d406d8a9d1069215e00f803110f51a4e1b5869290ab02ec1b582d50066007c40d81a31376097e12f8b0e8f7f00cc00f87bf15aa213640d81a48f7f0f1446e883f0176150a349c5df0a09152e0be88571a590f1641f80bb151600cc00f85dd0caa187418b8319109a1efc0d28693078a23342a1c13114f90f1618b83190066007c2ee87bf034a0d9c2a588fd121222fc21e853d1c0e29f42a18813111e04ac5798ceb1a4a34a46938159078a3cf22a5c317063200cc00f85dd0f7e069415f85d910aa215c46a88c11c0e221c5798d29051214cc391854b0e6e1e244bf87731f19215e1b38a7d02fa04ac6928ceb1a52114466f876f0dca288465e48558a7a34b40be88d48f7f0dac27e46938bba02ec32a8617107e0c5c488831911be00cc3018a8b003e1a4c4df87bf0a7a381c3b8856b117243ec0bb812b19d63e34694484d95622a2a41fc2cd01762a2c41f8b29109a214445b868f0d12215442b85dd0c2e195245bc84d10a222dc40d883c916f211400f8031050a032c426843d10a1213659482cd107e2a2c019801f004e00c4346868710aa215c4268617116e149c0aa4b29859a20fc545836b06d22ca459788510d0e215c42685fd16552cbe166883f16520dac1b485fb109a2cae0b3863e96532a2c1d7839f09162154246868d086e2142593c9b9137e19fc4dd435786ae3fbc6a94a7da1f629f2591c3b1074e2c7e19d90c691270e7c00f808b04c2023a28bc33b045d0b3605d85170a7a0b345338893061a2c8c18683090a7a299c1348f3721f61f5a449c0bb0a2e14f444982cd14ce00cc00f8b1f04c609a458881a121f62c9646d88870a52233258fc0bb0a2e14f444982cd14ce2a2c58f8b2386ae1f5a58fc307061e007c0188803100e19fc40580cb05b6089258ec4a710292c2600f8031019610e4069489391260c3430f85e10062007c40d80d29127187c2ef82dd1242206c1668a67017600cc00f81a511262c2487d853c9613299c4dd899b0066007c0d2854514fb32640fc8d2c91270b343eb488b86d60d9c53e45178ffe0b3605d8b09061a0c4417b83091116224c16c8361059a169428b489381762c4479b88930b4a2c3258dc8b50a56268a449c53d1aa634b40e388ac911709b4133825516223cdc5868d2d15e6221c44981e311152c3646a899b0a8a26ea584c0bb003e00c45848b0d04da099c5888aa51036187c2f080d2954b2a944cd4b1186d600cc00f8501052b13f414a819c961b2c245868b0f16220d8416685178a2e2c6642088ee96230dac1b382a305b214545674b0f81761692586c81b05ba2484190833906c12c2605d826100620c3c183801f161213644dd80cb151610f46f589b9067e19fc4df4b0980620c3c13083071516007c06580d3087637ac19f8b0396062c244c8867f13192c26342868b13952c0e4e189c70d0226221c4c3671a4a349c1c48c3e9603007c01880d095ff0dac1b3857d1b852bce76f817702f2240256ecadd13961a244c64add8d1e1a0c4c84ab78d1e1a444e142418482270c348898c94170ec41cf836b0ace158410a8ae0935b271c34189c2846b0d2c11a48cb9516090434686831f72271a420ca0b045208846614795915a0b6449d45c98d1624ba120c68d0d1e2622088c6251fd2210205dc1110176172412087950ab21544465836b0066007c1b389af133e236c28887290afa22c40d088f302f208f468e48cb8b921e540b380bb022226b429488cb0bfa1f3253ec57b0a21232e2a8855902ce2a2c55b868714fa232c4548add1ad6168a56ec2d90066007c18581a504a52ade1b58367136a1ca445c4a7d86d60d9c53e8936935b15440b38995119717fc3e648a78a5614b44cf47958b92) (ReplayFast.packedGroup 6 0x226c394851d12a509e61b6808c82ab007c018843d1c9902ee32b809d011a2a2c05d8437127624a41fa8ed6813b0234545834d013a195c34180bb089e2a7c21b83f501bb257c1b689a2813b027406e89c315160d340aa852d15a505564e18a8b06d60d9c39480fb8a422b4206ec09d01ba0fd44dd40dd813a03664d1808d06da257c2f0860b16350276545868f052a027406c80dd15ba03ec5bf85ad0c160ca206ec0d9052a0274046843702aa11ec57f81ad08620d242c08b7f1f7219ec2d68621092210f430580dd06560a7444d89531032252413c8916853b0db445289951046259c48e8279858e06ac06d837304f20a7223dc155064f0b34046415595160dac1b483671be2177c412843d07ea2a7c4ab88ad105626ac2188e230baa0b1c2fb81ab12da247c06d8279064e1cb439189c51036242206cc295013a2a2c04680d902aa10dc23d847f153e0fd40d6447f811a0ec41d383671f7211fc41283f50b1511fe166857b08fe0db4246c8a50a4a265223fcaf112a511ee0468df1035a11ec2d6860a835b269c1b6896082ab2a2c347808d02aa2a2c07d832915b9036614a809d15161a3c06c8add01f606b4194c32912fa0fd623f848c86532284445851f130106b6545868f011a05566f8860b12fa17841b6894c81b30a5404e808d06d60d9c1fa815503e212340d984370a32206c394843d01b2151487a40d992a223ac43989951202208c19485f7035a09dc15f8f6701b2379a28cc295013a023400f802706ce10f40398bcc891b37c457143f5813a21e421e81591055055614a809d011a00cc00f802700620fd441d847f02aa0db421b884287eb0a5404e808d086e0fd46f8848d094f1fac251c36d0fed1236143826b010e06cc2d2447f8aaa0b521fac01f004e207452a4325919a0db4463425991d60db447340dd90e60db4435409d95161a341a6885115520904227809d10fa0c9412c89230c4220541a28b7f094619dc47289710af6037456881ad07ea236c1c4880287eb0d3422783450c422aa434682f305fa04ac48682bf0de6200c0bb828715a50966545868d151611fc1fa8a8b069a2aa440182590b450fd61a683f5155111fe227834d155216041fac8e510060e240f188da8713099488a432595162aa41b583670bee17e456889710af6146425182af0cf50276545844f04820d34554834b1196129c7b2858115a223940d6834b094e2a2c3468b1d124609e4465858116420d9c04e8f650f1e25c419289f515161a344ad85d5035a09e441782c901b61b2c3af83f508da1352192c0c3019220bc53b890d01b61e9a14ac11b003e00c41c4829510360c9214ac295071111ee1a5865a8713046c00f8031019a0d9c07e8a4e852b2a2c346829504810d5e1b6897c859b266c1b68956852b10e40af882e81772b744a389430d0224ba046c0bb103602ec046811b04bf007c018832501a503ee4dd868f130902ee04682cd01762a2c1ab829501f62aa44e1853d04be0c644cf854511b61364401425f8a46090207dc357011a11ec14a892301f600c408d83af022e2a2c12f869b10fa04145e08aeb0bd2148a14ac29506ae2a2c34680fb011a046c16680bb155209044458ad10a36268c18c8b0886af03ec018808d02360ebc23d8117059a02ec545836b127e0d5c55489430a7a222c314868b15a224bc24688690696129c33c85ad09fa2bf21abc2cd127e0a56046811b003e00c41c4835681f70b345458295127e251c33f89430a8603ec16682950a8624fc54589470cfe250c0be808d0236007c018847e8a872a2c1668295127e251c33f838912850a56545844f052a1a1c4df81670a860dac1b4863f1f8217fc4d3851b1369150e1c480fa852b2a2c22782cd02fa023408d80bb052a148e08d8b0888f7023408d82cd01762a2c00f803108f605f42a18523089d150e54582cd08f605f4046811b0176007c018893f128e19fc4a185238c3a0bfc7dd80d282fb05f467c447b859a2a2c1b583691c4611ec2918241127e17244a14523811a046c00f803105fe179c069447b811a046c23d8d22891b245408d83af073e0414682848d02a610e440b45058a66014478d447b875e00c408b8b1d0225113e4d6868d0d0e272a1c4c0bb011a046c1668a8b073e007c18a82930712023c53e868711890e2613e85e915d60e7c00f83150526023c53e88de86af034c20180fa86a317f430b81670e7d03ee046811b003e00c406985e7059a02ec54586551612185c0be80fb125d0a561cf801f062a0a4c047829484bf046c00f803102fa26242fe861704be059c39f85e70bd2034a18cc36b13150b561b582d4852b29f446d425f8d2226e20bec17d13221a1c4c4417d8d221a244e3417b92fa1a444cf40fb8d0a251a046c08d026a20fa046c83f059a00cc00f80fb02f6250c18b8319011a0694721893a811b0b340bd894301760c64462831711f20e7c00f8b7914fa24cc046817d06ad05ee16680bb151605ec2808933151a18a429e893a82f705ec54580bb0c4e0b34554893f0cfe251c44589370a462b4c55d85a482f702ec1b582d5017605ec40d8033003e2e1448c81a482f70b3449d40fb907e02ec545829501f60c4c12f817b040e0d4470e425f81f62a2c05d868d0c4e0b34554825f1c3a0994401425f86a22a2a0bdca8b0176113c1c4868f06d60d9c349825f130a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4404582691515022e301808b058e05f41878aeb0d220a22134c26901160b0406180c10fce19f416587eb0fbe3ef42e7881086a30b1c2ee835110061fcc545808b0d221f9a1a8c645058d0cc604587e6861f022c163817d15d6059c4c2428982ce24ea134c08b0066007c01380310fce1f240b187f0849f022c3f382c70d121ffc0d4c3511015022e16384c90f9206a41cf801f01160be418787e30fae093c198826906c20cec0f187da84d30c3c18582a705b21f3479b8474849f132401883af058e0be408b81a9073e007c045829f05520d84325828883530b1c134823b058e023435e824f0bce2bac40581a90a1e1fca28cc5dd15d5143e26482c706162c22264c311058d093e12787ea8933179c575448d86d60da45678aa50bfe122c2f28e3689170dac1b3802d0a21093e3ff82c706d622641f7833107ea200c12785290fed0fd604683f5094d06a654582c70d0a06a44014331858e09a635987fe849f1f4c12787ff058e09a435985a2849f1f4c163836b06ce093c39486b315f5093e3e9802d1646093c16c82c70d3a0d82127c3b106d60e9c1b38269049e0cc223fc9bf0ae226aa162c5cd05890b1e1638a55003e009c038447b8d720b54499444f8ba20b12016c3b1003e00b401383a700620d9c0de877f0b0d10461d8836b161a065c2f68410882b0dac1b4827d22210d5e2fd85fd0d810d361108229198d0d261b5836714d10b1e16387fe86631ca42c542c7858e201a152c2a51fa50ca61b4836701da10a2167c2cf0be50b762eb85cb12190b1e16e836b06ce1ca40b386570762007c01383a706ce1fec52a806f058e0ca416f85910fb615c484a832b9afa0e1c6c343298ff6195c1b48027074e0d9c3e78a890b561fbc1b98499064f35e41c68d9e858f17ec16342f5865a225c29389ae85bb01841b583670e52202c34f82dc858300cc00f802700620b0216ec7fb058f148440142c18fce1fc40b287c4857b03641b4836701da10a426886c280d3018403489ca853b0ec41cf836b052a177c0c98a7e85370384437429586d62b82088c2ad022103d619f80f48213047408442898e361cea13cc2c3138909de1b2873c84c70efc39a425b80ae2d8a11bc3db13a908c616e8938838b133486f41b3808e40ea0d6c251046d06ae35e882083531774357417987b6143a0bbc33f21050186313806082ab047478941538d8e19b2088c2a5215904161d18bb881b70f2487e409d86d60d9c394406180c2036c4dc80db013a14b4456409d81b20274046836704ce096c53388d51546074c553409d81b201a44df833f013a0d84296879481b7018406c806906d60d9c06d89f70e52271c29089b481b7018406d888b020a22c429088a8820b222c2968525135d036e0308069138e14b445c406181b201a404682dd01b610dc03083f5035a089413684a680c3036c21b80d900d202341b3810502aa06b44b089111be22094218843d117226d44bc883705820182082c0d905ba24e408281311125041606c80db05ba24e42fd808d04761af44278105022210dc04f82d5094d044600f80271039041621b808d1be2099c25340db81b2105406d80d905ba01a44df89390bf6023411d86bd109e00cc1938693040e37c44a740fb86ae253206dc0d905ba0fd407d8111044a27dc08280da82230fd40b385fb01b201a404683b1075e06b448885e105ea0712082c1c301b22a2c1d7839f0066007c0138031044a098c13681b303421fc43ef87f70fae0c240bc8545091613246a340fb81b20fd4034808d01f60fbc1b681ad13ee222c24640fb81b201a430f828507ea0b740468033003e0d9c2f081ad044a27dc13181a311362bcc87b40db84da1f4a06cc069013a251c06c893b07ea222c499851d126d036604e893f151601a44a38aa9111603ea05dc55503261402034c09d1516195c05d8b03164e036433f893f02a62a2c33f811100d20ce400f803106c20bdc6b84069951619fc486860f0bea0ebc1b5803106ce248c198811102ee0c34428811700d222c416c872915f6095c1b089af11e60cf42b8887d020a33f410f8cba80d319842eb82c1035623cc0d4806906c20cf443e829b223a1ce2034c27705420b6c4178fff0e4601a406d872c83570b0413b833b15fe095c4d782db035620bc7ff87230e6e1cb414d80db81b621f46ff897082ef2a2c33f89230222198448683310bae09dc30785f506d20d9c46d827911e60cec57f8257135e0a8c15e82d905b605dc11888b1105e1c8c2b681ab0f72198c396849101b610a44b84279951619fc57388da82ef0af416c828902ee22c20a9c0bb013a2a2c06c867f127e195c593830905a22a2c33f885102220d84330833d00ce21f40a9882e822309b440140f587620ebc15983390389036604e8943151602ec32b8b2701ea036408840f581ea26c405d8acc822302744a18a8b0176195c593816707620ebc1b482d904d207642d2836105660ce408840f5817602744a18a8b0cae2c9c1b583670a2a036640382af0546167205dca8b0176036413c80f502ab10dc0aa40f59516036413c843712ae02341b38909086210f44b6882b059a0b0c6f88825115a26ac030c06106e603d213cc9bb0d02261206cc3f501b20fd405d8a8b0d0209e44be843702aa10f421b8b0084f32a2c34080bb04f20a5420a894c852b10dc1b583670a56) (q (ReplayFast.packedGroup 6 0x10b4555417d80c205f4046417f8bd6057a0bec665005905ee030836717d20e1c5f64165878a25b207dc99b160e26aa06ec0510b1d03660d8858a819312c477d8428818f0dac52940c182ca209a04ec5fb0bba1cfa034c3af074e199c25540618182022c04e8061018e01a406c823104da26ea063c0c10bba031c04e801f004e182c0398a54818f0274060843b0192031c06e855f0ab20b3206ec08b00d203641308230818f032406083b1073e031c2ee85df0ad1032604e80c10192037406c85dd018d0376060843b00c217ec1b5836902fa171c16a85dd01b903262d680c781820b8c392809d86ce030482785fb06d60da40138bcd0c0e171c30680c70c82032470c80c1052a05d42a08367179a19f4045839f013a064c0cb806b053a3ecc34f8903212a03bc4e589b1128620cc2b8815911ea06b444040ef811603ec0778911120a204c2b8815911c206b443040ef8bae03bc369862a81f723e440b85d70586277c31540c986ce030482785fb018e19040bd808b07620e7c2b483890ac1031e06085fb06ce413c1b583690c0e171c5e6817b011600cc00f802721ea13f40bf80c70d3e19943348b0d0a22021c051825d0496143a063c36b01820d9c30384fd179a18240bd808b076200cc00f83a704b21adc35c825f0146167c04381e1013a01ac2c88253034a03243c580fb02ca031a12fc367179a022c013826b1c3109660bf836b01820d9c30384fd21ea2f340bd808b003e009c016848b161a4254043847f0146098412e824b0d8a01cc21c825882ff0d9c5e6808b06d6030430384fd21ea009c3558697005a122c84a847f02fe028c70c825109de23aa0bfc08b013608cc477417b82f6097c060417b86ce293c06085fb04fa0dac1b482d702f6219c490417b82f605fc07e808b0146007c013836700e60974143841121e905fe0bf80c10bf609f41b583690bc6171c1d8839f00661f342b48ee3032e253a0bfc0c10bf609f41b583690bc6171c1d883af0f9a0c1c17d80d90c4a1a7c505417b873e007c0478219003e0e7c04781f1050a009c018836701fa01cc06681c303220fbc87a90f709de05fc6fc8f108183057c0bd81a90182093e045826504d6166458842418256446a060c0c103c3009c1b38e19179903060af836720aa030420a81971dc503060af80c106ce022c5e6806b09d2007c01880d101960fbc08d835306ce1d2c81840c182f606a40af836b1c2214041b387290182022c1d88369074e2f342cf806b039e1644222844909a20ac421441a9818626e20bdc15f0182022c1b58a8b00d217940bd8ab502fa06a413382d906c20acc3e684fc83530304545817b156a05f4246806882fb0a7c15481a882f7057c06080690bca093a0afc36b06ce229c19682f5112e1ca429388b0818f09a440c40c1818226e406080c386d60d9c2968521115a1ca44d540c182ce0304353806107ea222c23a89b10a42270a060c16701821a9406c849908ea0af40be40c1861e059c253817b01820b7406183190596031c46888fc818f129c06080c3018e058c41e40c782ce129c0bd830f0182030c18c82cb06621e7c4b982dd1389030e25380c702be26240b280c3105d057e18780c105ba059c253817b059617cc063830f0182059c25385fd06d60da43cf8973057a17ac2e38ee302ea03bc47e80c302ca204a063c30f01820b740b384a702f62a2c34c836b06d2031c1b681e10be203ec1448b2d1c4611bc1988a5102bd0786253830f01820b740b3817b03c21ec439387a104820afc4e2424191fa2434165833083c3059c253817b061e0304063888b05fa2a2c34c82dd0b4e07842a0824106262434290890486270e7c1d7848501de25cc3cf808b06ce0e0c1c88c5d1faa1124491806b06022c4217ec46f09462622120c1750a01031e4ad888b0a42254a060c30f02ce129c0bd82410182031c064831312b60b2c2e582fc86270a242e782cb05fb17cc3cf874f06260bf40af43138c2618ac0fb83130649057e48b836d1239031e2538319057a03061878167094e05ec2fe888b082a183406083190596172c0af84a306621e7c3a78dcd0c5a11cc063884282bf132440f815f108913262e582cb06621e7c3a7862d08e6059440643199312058c42840c1894e0c3c18c80c11312059441743198bfa1054306816702f60b2c2e585f30f3e1d3c315854106310c3e0b384a702f62a2c34c830f1385090612084a7927e222c29089368483129c0b28241105e222c4d7808b06ce2f340358525116109060b3817b15161324120450f80e607060e08eb089930dac1b382bd1c2216641a8c383071a356215ec52d06a109060b3817b02ba2a2c34c888b087e0af4290887482f7090457584990bca05ec1b6894d0d22256a253c9891116128e290898088eb179457543f5914e0d4644582f486632a2c34c89f1061f148444589b0858f059c34f851901b10b060c9856683531af411d836082fb0a244ad408b8ffe05f404582c103521fac3ff8167058e179c575833102fa1ad454542c1886e0fd2144c36d133d06a61f7817d011a022c144843d0352129a144c08b051210c40d4817d094602320d4c33102fa2a2c30d87ff058e17940d4428987de1ffc0be83f5088909a61b68822849f0dac44a417d81160b1c35887fe81170d44045824f0fe5022e545808b058e1ffc35588028117) (ReplayFast.packedGroup 6 0x53a16ec48f1ea50b5626381231e9d0b3e1d98638859b14cc0fd8dce859730fc2788c54858f13c43ab880f109105fe028817e858704c4835829300d6033a160d0871e2d0ac61ee82b0857b118c0d641bb842a29d2029c02500a606ec0ce42b988ca39a2158c4630a7e06b214ec16b20c10a5615c82b3028e24aa144c5371cfd09e60f88f4c80d30ef4034426d808228da134c1330ec1097e7a5848484b318a4753900c84a7131c1c0424f813608340958aae836703cc0d9424b80363c8a0d9c3ef036509261ee8f99048b37dc0d64231841e158a075c595041e18f47b0401f803e03aa074c01f01d106be00f81ae81bf007c06f41e1803e3a7a0e0c01f0491063e00f818e837f007c30c41b9803e3b020dac01f0af1066600f8198835b007c1dc4035803e00d2033c2b500ce38f20d4c6db0e261d320c9c4e30b2105fe3988e8082fb03f40d9417b8eae1d5438986e510e105963898bc282bf0fac7f44159841a3d3209bc4591ea1044e41680ef129d043604f89d081f706840cf81710bde171a077c1b51c35032622b814109421dec3c086f90dde04340048e80818f04cc6f2845f018302bc0238ed102262efc0a780e105f6032a05dc6830d0e29c2046c05107a2399c0018ea481173cfc5ee406187762692019c01f037206fc01a4031a0d22992016cf951c362bda013c11d1cf2288200fc02d06d60d9c013872903860184046808b06d2293c035801f0d4e1a7c352869905ea112405d85eb026e388c18e401f80c200b4045802704d60d9c060838717d2293c035836b0e52059c04683b1075e00cc00f83a70062031c35582e10c0e1cfc31280c901f6167c2c8825302b203bc0d241598066064444f40fb81920184046802d018e1aac1d883af02ce0d9c060838717d2181c39f8625149e009c1cf856905f60e7c1d88569011601ac00f803101df0c0406540c980c2023401680c70d560ec41d7816706ce03041c38be90c0e1cfc312860d0d72022c013826b1a96293c035836b0e5219f416a80bb052a15042c9813702ea03ec07782ef1286237461a823f11e9031e1b3806101820e1c5f4802d06d6009c39481c302ce023417a80c90c82031a064c02703860dac1b3872905ea032409bc5ed032e0baa064c02d06d60d9c013872903860bd403080c1070e2fa40458a4f00d6059c046867d07620ebc00f80310196034408d83ef080638442028d770a82164c39f82eb098e03ec306862502ea3e0417b875701de11f2060c0c1004f009c1b38e19149d0306064802d018215042cf813703e201846a68bed02ce02341d883af06d60e9c1b381c30e5202ec17a86ab0d720b1c2c8821d0c0e091439f871f0c4a1c4c6e040c1826e01841b38d75005a0234045836b0a7a164c2aa8d870a22142c4ca8a4f02be14ac35c86b7115224dc4c0806b018104de03080c91a9a0d9c6ba802d011a0dac09b853d0b26361c288850b119e0564454852d048626bc35c893682b30d9c0308d7506d6023401681370a7a164c2888d870a16293c5f681670c8226c41cf83b10ad219f4045806b02b226bc35c82c7052a26d40ba81970c1e03ba0acc36700c235d4046802d026e14f42c98d870a160dac288808b149e01ac4138bed02ce19044d8839f076215a433e85cb059e1e7c4b9874f02b2140c2f6827912090566030808d0c8226c433e83691fd21834315413780c203246a6836706d6150409b8b1105aa1ca40fb8ade826f01840648d4d026e00b42a0859f17da0d9c6ba8167011a022c1d883af06d600cc00f83a7034206940e1872905a60bd435586b9058e178c2c8873f149e06c4312806b06820aec0ac851d119e15144d8415980c202340168541112e208c23d837302b2259c439841f065104de2a080610a02349c2788a8e81930d9c0308d75005a0234045836b0066007c13285970b32093c1358d870a2214f40d0850b1a4e13c44ca4069826e20c2016c1a9019201a4030808d01160ec41d7801f004e00c41b385fb0c0e182421e84310d421ab439f8a4f091600b4312807301f605940d881ad068238aa07ac037013b048c54d406980d2018404680c3019202740d486070e7e05ec33480f50d8905ee1b5836700d2030c064809d00c202340d486070e7e05f428880fb149e007c013817b02fe01cc14e819316320184045836704ba074c04d8b0d14fa2c5c6bd417f811600cc013806b038105ee03480c30192018404681a90c0e1cfc0be8367149e022c00f802702f63ac40398251186905ee1b38a4f004e06c470c40c980c20d9c5f3838717d5030e3008a06813b030c39f809d0bca057a061c36900c202341b58641074e01a404583af003e009c1b385ad0c2e293c27e802d0916030c220807301f605940d682510191059623f88ee81f701841b3832a81870d9c527808b00d603ea034c06906ce01840b28be702f60dac00f8027086e10e40af8a4f00e617ac70881930e7d01a61b3806102ca030c5f3817b011a35d44dc85e1085a1cfc0348d79098226120b2c08b06d60d9c0b2843b149e01ac0bf817d0a222bda0bfc17b00c20594410843b02fe1cfa0b2c367149e0e1c0b2419380c202341d8839f06d618d42b385610326140a0b2c01f004e01cc1cf817b00c202341d8836b17d6101439f81651c22140c31a82c082cb01845f5817b080a1cfc00f802700e605f41a481651336))) (q (q (ReplayFast.packedGroup 6 0x77a1dcc34b068e163206ccdcb01b10dae651836b194906061ed818084eb027c13a43af87fa3fa21b7ceaf02f23b2470b428f805606720c1c04b20b60dba056c04b004600bc05690dd033a0a3c15d90c31c090606007820b0302060c0e9809e874f0aec75784211d7e03c21b7c04b1bae3db4069842f06f109ce20e84b484630e4c1c68c58837f07447578198830716541168f1d067e09ba0c0c595045a3c7419f8272821b36fc7578e16801f0d4c00740858c9e15a201cc67f0f75003e01c81811a4e003c0c080390722310201cc181001e033401c8c5b072235d2040ce831d3500e60c081bf192606fc0c08081145e340c08e81bf030202043b28d4d03fe003c6278349010a1b842bf870d007206043b28d4d05123f746c44081830202040df8c92807313a401c4081801e02040c081bf1a9a313c0ff892d0dc21b6436686e5199e013c6ef4081837e060464981bf0302003c62781f9030206fc0078081039216546678d81125a1b6436f8773030636240868d031b022ac4084902b1ba2189c2748230821b048c1078127021902060c081bf0076020436c86e5199e013c1dc41bf8302003c0df81e7872230ba0dfc181001e1d0c0df8349086231220dfc00f03f2165404f820f1431060e3028059083a14dc43f82b9028e12ba0c0c181001e06fa0c0c1810726003c0c1838d188a1ef461941838eca003c0c181bf87260e3461f40f5809e03d20c1c00f03060e4c1c68c50830706040c181f9088d060e1c9800f071a30ca0c0c393001e0e3461640c987961b94399849d1f45003e007826d082211ec007c4111dfe0324208800f0082015c0df40c988220f6c02b83ae801f10ec1d38411087a003c6708ca31a1e23b477f8da8801f10f421d83a7082203240078ced197e23b477f8d3c801f3bfc2798123007a0f6c7a186e10db21b7436f870d1bb21d1c381836f07de060465c8ce31d9a12f402190c9001e05540e1818283033d0c36c8dd90dc21c342cd8d11027604247c7804301fa432405481c303060342064c43d08760d8c1d3841107b6015c29b8c7d18e631b401f84f3219220a477f81c3050e028c1288ca51c2e166c2c683d5097a102438386571d1a163c064800b03ce06020b9c17308e510f620883db00ae14dc41480a30b2a11cc38c823702e510ee1a983a71a4e10441ed83a719263604667803b1e8610ec77f8d828877166c36c42198e021bfc37c86e51f2106fe1df8079043206fa1d7c4731dca401a1d3c43d04da104421e83bf00f2010402b821908763bfc0dfc5371b920f6c1d38569037e0eba23ec1ff13b110f6208843d08f71d9423ac0a3105110f61c684111dfe10f46358cbd19a2334c091803b098e0f1c7a7443d871a10f2239c043071110f62088eff0122015c21e8d8b192a34a45f882371c2e1064239811b04e2010c07e80af05e23cc2239c03b09820f2c7a7443d87960f6c02b84c71c2e102421e8123176e34ac01d8f4e887b0f6c64b859b0eaa3e0a21cc42f1c2d10de6018a6317891046066843d082234cc66d8d59038e07cc21b84391fba28c46d2443982da07cc38f87091bda35d221bc0cd1a66071c4aa8c9e882310f4066847b08ea104403c83bf008210ec51b841503e610da20ac3cb1ab616fc679441188220e3420a44378872070421b4439887210dc0f0838d098e1de46804437871a0f2c6a584371af110f60668ef108e634cc64f816d03f21d946ce8d750246408427986e11ba21c340e1804301fa092c21e4473819a11cc23dc38d199911ce066847308eb0e346924473819a11cc3b281f9088e10e2239cef1019a118e8188c90888f00ec04086db0fe910f601d8b75030a0fbc66e443b8082090221cc38d1aed10de0e385da875f0ebc23583e7191510c60ff803d1d321b8438685d2882f322c15d44158f7a352a208c38d19210f1670d833483b3074c0228053158502d602a80b5006906be0d781d88657085479340cd8656165429b9017019902167db80850076349a1b3c2171bc90cae06683c506560d9c1fac0a516a50f16195826d06d90cae1e2832b019a0e0c1c38ccf11d22fe468143eb827a04fc65c4291880a0a4406843b99d5a360a1b9c3f722110926158824886d712ec655412198be0e446c040cd870e03341c18d80819b0dc452781210772010c02883d1070e0e0c0468d0301fa02bc09181272072033469383ef00763bbc7518bad1b0504861b88a4f02420e1c778836a82430e1c09083728227138c08943c5870e0dce1c18d4c82430ee41a9836d070e04847438d8082430ee41a9836d02423a1c1c38d2703fe0dca090c3b906a60db41c38371149e0e0c4298121219e340a1dcc383070e333a1d8c06b088d0e9e77183a6875f11ac57a83eb00690e9e2dd846b0b62140a1cfc1dd01ae35847b0438b816202bc235438980f602bc01a4373838e01441e8901086db0e1c1b5c3712062324a1b4cb9f0b150d9e1c3838b185d0d261a48c49038e31021a4c1cb0392347a1a0c66f20ae3fa2198c2af1c362232196c53b11f50cae1b88a4e8653081c86043259c2242a218cc2ef0c490c4e854894e861f105c2e343078ca604d410a829306420c8c19c82f28603117c094894101c32efc0a780e120710bf610a90cc85d7085417542898776164c14442bd8a760af2019c0330efd0bd60fe88a285d7164c6fd42e1803e) (ReplayFast.packedGroup 6 0x37244d984a684871f543f287d101ae090c4b140198a6e003c10a8085015a06640df80e3014200641ed817906ee077c0c08dc904b700ac4a74019842a28ac29b82a705460a8414581811b92006401587d50fca08bc0ce86d10ff2258c4008e490aa21ff20ccc553033214dc1ed800f015a038c12d8085042a253c012860483330f6c2a9800f077e15741d084fb010a0a3c20e85c1001e02b407183db0a6e02141628c8b014e077c10a8725091e258c1528198858b0ee433984b4854b0f6c7cc87630b0a1042147c0ad0aba003c10a828b063a0a841ed85370aa613ec04284e720ae388c208428189f6085427383db0a6e096c2b38249061608f6025828e837f2f64007418188c22832075c2d9065502f652190ab14ad02b6042800f09ce0f6c29b823b0b2a06ac7cc80ad01d639cc7f484fb084609240108378815b003c042823b035602f41ed85370b2a3e640568fed03024292056c3a5001e021411d81ab017a0f6c29b85951f320604056835b214902b60c083db0a6e16547cc823b0356003c10a80ad037d02f61ed85370b2a3e6403c83bf1d360ac45088e72810b003c10a80bd1456135404240d987b60ddc1b7408586a60364042800f042a02f451583db0a6e038c11e85690c7a0c2c3518281033d08f600780d9010a085405e8a2b07b614dc11e863d0aa21a8c58f8410847b003c10a80bd1456021406c80e307b614dc11e837f1d36104c14984a105030b64152423d81b202840078215017a3d84515808509f6187c27481750ada046c17b830905023a6c209839f01620b1455884cb06d61d2c1f7817908920b6c7078257047a11ea1cfca6114ba285451c8a5f0926172c3dd896285032004140844f0fb90dfe014829308710a06367880481b302141ed8537047616541aa835b03563e641b74085801e085405e8a2b09aa021206bc0d71c92128a058c8e31b5d02160078215017a02c404280d9145608c2042c00f042a139c29b807b1d3610c4233846901c63a0c7f4808481c70854140829f0556077c4a740d98162003c10a80bd14560f6c29b80d90aca15a4327863d07da038c74d846b07ce322c23f8e0f033e1e4c18b837f1d3a15ec050838b99ee42f429c869114e5038e00c802b0f2e068441c8f5e81b3003c0588215017a28ac1ed837701b218f4025855101c63fa41cf8e9b07ce0f9421f8c8f088103661ed8377001e13ec0588215017a28ac7b0816701b23a6c1a98293063a188c40a80a71fd20e2c05d83e5130e1c9206cc0190056285c3e140b186a6003c1ed85370b2a3e6411d81ab017a39cc0758fe901620f6c29b85951f3208ec0d5800f042a060413a81bf21ba0ed421280d8837f0f6c29b85951f3208ec0d5800f042a06040df827487db206c305819e82df05bc26284bf03ea32b211ec4a9047a28fc50e43af891a286a1d3ca2706eb28540f18a3885cb297428d8a58854b20e415281df1b9606c42c842c5858a12ec2628d64858b35b425f8d628333280450c823d1459060e62483911a9905be0fa836a81cb3abc78682ba817b0efc1d0800f042a05d429b8293095e02f40b385930b2a154c2ab84d5014e06ec44f843109320a9441c816f05760b6418e8815085e0b14471836b1a2e36d46c488ed19d102f6007804b0742085427383db0a6e3e6405e864f0c7a157444f902d005e171c20c80d987fa0fb205ec00f042a158c1ed85371f320a4c0258179074e038c05e8b1f04b6253c012837901b23f2c16d80e5057503661ed800f042a14dc2b183a70096038c05e825b129e00941bc83bf014e10b4535852d140102f60c1800f042a158c1d3804b01c605e427d829309ce0f6c29b831d017a20e406c87f91c1e066405880bf1c46112436084d48333003c27d804b074a139c1ed853703321d4417286c9102a161c1ba88aa85cb135436083fd1c4502f60078293042a0c740c18563074e012c071817907b614dc7cc80bd129e00941bc82e5086a10cc3648815204a1632172c29300961d4421683af05ca0bbc21085b4874f05e400783db0a6e3e641df83a5042a08ec0c081ab015a06fc4a7802506f209d41ad810d057603947374183801e0e842578293042a060c190832306720e9c2ca85530376227c17982a505b205bc2da43a7801e0854149818306420e941d084af0096139c1ed85370ac60e9c27d81bd05d202c47114183801e0a4c10a83db0aba060a1d3c3db0a6e3e640078293042a3fac19183a704b612821d3c00f042a0a4c191832106723fac056835b02920e9a257c3db024e40245df8fe506ee22ec086415f80d6112201ac3db00ae10ec0228e5f006a057c74d44ab9be239ea039ceb107b6015c21d804500e6385c0c680e920c502061ed8057087601ec72f8080894f1f540a687d1047a1f62250c4a10871128e6f888008873012c0698dd702f2383c0ce8025087102f605e84a18036416212dc83905b20362040c07b010101be02b806f086a096a24eca4514d61a1c537449982f21fe2247ca6d14d61a34522448d941e1a3450e448b87b63e641dc810d82f2043223fc3e707ca110a118c2312166362205dca4b0176279c523447b940a185450142c594ae29741628a34888f1014067443d91e22cec5ad8683167110ee300901888630f6c15b442fa17a292a11fca41144e08fc50a403180622802208c1bd045e163206cc2a501b2)) (q (ReplayFast.packedGroup 6 0x430c0c7841b021e03c2074ceb10c123e4a039c2f3208d01be007807306ce003c10a80730776033400c806f0a6e15a454b80e901463d8448180d7020203ac2c0814a8203003c27d84f90032033408040eb81d600640668151917a07d481840e98a6e033400c806f00e60eec0078569152e13ec27c8f610072028c07441018142116a074c0e9017617f422d879b036901ce1a9807281b3356420a8cc480e7003c10a8072815b14dc2b08b43073a161c20881bd0a2a0a842d7872480e701cc29b83ab0ac600e40378019001e033405680d9102a15ec0808af90375040634a881b09aa02c44e78a9681b3033400c83ab001e13942a7804502a204040a6881b01b10546066801909aa02c454b8a4114c21a0c52f414d8a6e069442c8192820314dc06a87930066145c2c84073801e085403940d989aa02c42498a9680e702b4007803900de006408085fd00e6104c19f813d01b208bc7b0814b836a27dc253413d808a0a8c0e780fd1ca101ce066800f003213ec40a8073152e035c1d7816f09aa273a080c0cd003201bc056800f09f600e454b80d701d203ac0b784d5092503ae50d8a1d0cfe287a074c0451be21c942b581011d1d036670d8537073a154c1b440738e4a187c03940d79ab202fe1c68d4a817303bc57c40ad80de028a01ac3e90069028682a8be8810b14dc1ce8553142501ce145831c80df006400780cd0a6e165410583951a92158c1dd8f9909f60cc4509881500721354058806f00e60204089858a8103003c105822b04aa0762039c9d7152d01be40d861f063900e600c8a4e806b03a4214401980323bfc0374019801e01bc0228019145e00d401c82ad05520aac04884a51cbe30445e38bb102b60544117885e807300643298073006a00640078039042a26a201cc3db00de015c21d800f008a006427385370ada085417e8ddd196613ec255845b224a00ac0a680a3203a201440087d506c208942e58339101200e43f04073806a0f6c03780570876003c0228019145e0eec23684e70a6e15b410a82fd0ca637745158cb309f612ac22d91250292028c3f287d5100220144318e490b96258c7d486d10b022022037c0190102070403c80b9014201bc14f82a9055602440d58b8102b6077c117840680df01cc00c8081038201e405c80a1001e0f6c0e0802108760eec29b821505fa28ac14080ad00dd01ce00780190102070405c80bf010a01e405083bb08da14dc2a0821505fa28ac03940bf80f202840b387fc810b0f6c00c80810382008421d8029001e139c326808481730f6c00c80810382008421d80290776003c273823b1ce60e540d584fb010b18ec18740818032003c29b808102ce08546594081801e00643b284e707b614dc040859305123e640424081801e0064040876507b614dc10a8ddd1966029c056806f054e095c7d6406f8a6e1d9417e84fb042a32cc273845b00de449412b84a6815b198441c82d91b962be2040c019145e003c01a8081055a0a7c15482ab071e02440d58b8118222f1c0a581df014e072c09e89e0810300d400c800f09ce02042c982890c8e0d5c042c0a509f6116c3fe9124810300d400c846d001e139c29b8541042a0bf43298ddd09f6029c040845b00e64492040c2a705660362039c175048620143f280d7032e1f742eb82bf13d100d600c83bb001e0f6c29b85951ce63e6401a406f89ce0a7c168845b047a449201ac00f09f60eec27383db0a6e08ec1ca81ab0c7633fc22d8fe911f600a4744401980323bfc007803505d6006410a84d5016201bc07580730376074c5488361144e0ce41ba40738a6e003c01a806f00e6006475981ba80e73a74188826280df003c01a82eb0162135400c80ad010a074c1ed805700de011410a902d0876139c8038e17010201ca042c00f03a6015c10a806b1c2e02e41f38085017e155c74d80791d6902fe02b800f0a6e15941df8eb48173003c0228215205a0f6c02b843b09ce0664042c00f0a6e098c05140738ac601cc2be823f12c501be0078019008a085401a902d05d6139c1ed853710360fb40cf81a50b62193c03781bf04c60a1a040c64f0c7a3ce2039c5630af610f201ac0191dfe003c00c8073042a28ac1ed853709aa00d404081d3032e07540c6836105520ce419f8b1f0aa20c8427d83db00ae10ec02285371c2e10647f4862513d602e405f90da810300d4042833d06760ce4007821500e628ac05884fb09aa139c00c804501020572058c0b10996130c71c415d82ba2b1456481e315790576071838d07d6338c09d8d1081c7038c669813b1a0d038e09f813d196d021600782150032011486283db00ae10ec0bc88c2806b003c10a80731456135400c8057008a02b40e98197031a02140718035005201e470480a30fe21f2c0ae87e481c718f4177831c810b003c0e980e3039e07541ed808481c701140b384791306397a056d0c90031021602b843b01c901ce007801900e6011402b884b0aba0e841ed843b0a6e05e40728e1708323fa4338831880e7006400782a10546011402b884b074a0f6c21d80728033003c0568019010a038c20e8c8b03be06ea0dfc5371f32158c0ccc64f0eb9038e0078019010a08541458f6d0c0900660568085001e08541ed8199145606fc07180a100320a04147822506c20acc19e841d030212d2147c215145614dc15382d90302) (ReplayFast.packedGroup 6 0x318401881c3070643246cf40bb807e071c38740b99a7232844b78d5e816f0eec329820f202e40a412f40b5881214241be40b18dea2592056c20f005902865fc8cb6810b08cc5164081807611f2039c6bb125901c67e288f71f0d00d61d48b94805b2fbc016401b803600d2037c3d907e501b61dd8b0a80cf0f6408840538b2e427a01cc403212d00ce0258750806307dc26b402d826a0ffa015c0450f6d00760078a7a80330abc270400f819a006400781070c920072007c0cd0032041c00e800f005a00ac1888e9c8057033400c8107003a194c01680cd0032041c00e800f00620f740298039008a00ac01981cf00da156418580b6806700ac02280330ab2155c042402b8abe15440378067005640741b040678a6e13e427d85510aba0922029c03107ba00b40668019020e007400785370b2a082c58f8f99007201140e980810616162c271819c806301c40668019020e0074007802d0062293c022805300ce073c03685590c7a0c4418582f90d4606940a6802f0752045c26a80b101b2054450a4071819a0064083801d001e00b40188a4f008a014c03381cf050e01b610a830b0159019e029800f019a0064083801d005a00c452780330ab201c2029c0cd001e0064083801d005a293c2a8806f0142014c31e807280a7033400c8107003a1544016806f1ebe00c4050855f001e293c0228067014604f40368e1b00a60cd2018c02d019a0064083801d001e082c01c81d3006201c6185819e8063003c0e980450416165401680cd0032041c00e806f1ebe0c2c0ce84e3066a0284040402d86a6033400c8107003a194c0668019152e003c0668019020e0074016803100e2155c0f081dd016a03ac5d740b58aae14dc1ee81ad08c20af42ac864f0b8e044c83e408587ba14dc0cf81a10bd20adc0158171057a0912038c00f007202d40e781d5019a0064083801d005a00c41ee8071010a14dc7cc8a970146043c24e40b5801e00640168071007200ce10a8032810b248444e832a80e300b400c800f0b2a082c01c81d312d2067c271881b131d00c600780711c1600b41df8e731d3a033400c8107003a00c444e8085090612040af80a4810b0064527800f00e2382c01880cd0032041c00e8e9d005a13540248217113a193c31e8317034a05c4042407180e2033400c81070ca60072038c00f042a01c40668019020e0074018889d016a0bfc14384d501622a5c1c58581074d02d626a8019001e0334083801d006201c45278045005a0694271889d050e02c454b82e50179021603580a10b8e0ec41f1844880e3021426a80b100e102b673b8537034a138c1b44085803200c4007802d0b2a082c0668107003a22740898ae88063003c01680cd0032041c00e80310ab2067c04283171d390216007802d019a0064083801d0062156404280b5149d00c629b800f005a02b404280cd0032041c00e8a4f014600c4022881b12423b0c171806c815b0efc5d04033808a14dc73b856501aa1e4c1d284e500660da2042c02d019a0064083801d001e14dc2ca820b1ce609bc73b80d50f260e941df822d1ebe161c13a8045006500b60668019020e007400785370aa200b41ee808501de162c0d88ab906d1021600780cd0032041c00e855f0a6e15442ae84f909f600b412d824880e7154429b8f5f00e60eb4509407380e63fa2016c019019a041c00e802d0aa2194c26a80b106a601c60518a5a805b033400c8107003a157c2a8800f0072074c137822d0456157c2a881d31de2012c08389ff1d623ad4012819d103600b200ec019001e14dc00e83dd00e202142c9866b163e284c0568410810b003c29b80b9010a040205cc00f010a0e54038801d07ba006429b80bb0aaa03c407489b3014602e425340bb8a6e08542b34085801e006400e83dd00e200e404280bb0ab602b41df8537014606540898af8817708542b140b793ee0532042c00f003a006404285fd068102b62ca820b0ac501c600e80710b264482038c00f0a6e01c408080ad0ab6003c01c80df039e075406680190a6e01c41318595003a028c54b80b7017617f4087c6731d62015475a40b7801e00e406f81cf015a165429b8071008a00741ee80190bf6206c34a81a5204a138c85880b70b21037e00780710a6e037c080c2150ad1037e29b80ad0b2a003c038803904c6156c05a40b78ce63ac205ac0a3032902b600780710ac6082c29b8561074a00741ee8f9904c600e40568673008a02d40ea818920c6015406f8eb4816b011405b40ad801e158c1058019019a02b454b4071801e007400c80cd016a154c0788a9701d201c46f881970fda1cac34a40f183c2003c27d84f907ba0064066853700f207040d682b108c2060486c80eb886e2ffa038c0b50aa616540078039008a03a401080a300e103a6007801d07ba00640668537035a02840c040b781463b1205ac00f003a0f7400c85371f320d04509401d801e085400e406f855e0cfc19d83c4803b003c03785930ac63ecc1d285371a923e6400c8331010a19947f4803900e60072033c0671d6101ce02281d5031a02d4831401d801e00e4039806f0b2614dc6a48f990ac600647d98331077e028c0228071003a0152039c00f00de164c29b8d491f3200e40e980450ac600647d980850cca3fa419883a506ba42fc1158073016e03a40e990bf04560d74758908f00aa)))) (q (q (ReplayFast.packedGroup 6 0xf247f18a630eae1d5461c87130dca065409580951466314c005813920c2045207fc0df03560e4c07f8c5683330e8476840ff9866298c61c80ff187e003c62a83cb041a14cc0fd825918b2165c28082cb162903fe1048c330256288c2db83a3001e31542998387189a0f2c8068755032a03fc6294195889a1bc207fc4651c5e40e419480ff04d6122a06fc0df032a0e4c0cc8c3e833b00ec8008ff6833300ec0cc8c5707920b520ccc00f18aa065e7ad86db0eae1b8425984f11e6a40320cac0df013e131c0918197032a30cc29a8bab18723e9481c81271801065e1c98c3318ae0f2c00782f518a906561e48eb681cf30cc3548c5480d70a4c09882c3062500be109804102620a4c835889f033e00bc03580ca80eb0a4c03a9009177e38f407382ba81c303848044193870e356a0c7ce250db2069a0c6c20303ad062677f8c968307169400785a2830313a43a54085908202120bfceff1ab9035627780d482df0a5c2234161870e3282075c22307ae14d40fa81a90f321b9c07541558dde0262043c003010e04066b3838d1aa503de09480f6810f000c4b18087020203a46a741018006258c043838d0201044e204814c820303a46b14087810e000c0808113071a01a66618bd3001a01a2090c3931889044e663813f07aa35341b1844d022610240908d690306053602b8e168243331c37b86ef069a025a089c13f07aa14cc78a41018202000c05e41018006021c6a68d5906c6331c09f83cd089a084478740cd8ece3d6a05ec387017d01ce2ff837c80d314cc16e4003800601cc03480e91b31029e8138cd480d3000c03483f5000601cc03480bd01be029c1018a19019a086a06fc393185902f60438073017901a603489c9000503360518301022503261c08c6a80d3037c00180cd00e6021c4bb81f100d2052407180c9108208cc56340c9829a0ea41d9844b09820f1c1ef875501920482034c97703e2117c0a6810108be01a20a6c3bd00f20f1c260838707be057c3ab8dc9101e14bc2a483811981040666c808b1b35037e039810101bd044e0a480e313d90406100820318f503360398ccf00e6000c043810107aa3774066407b80f62502080cd27040204fc1ea9026819b07a4649408b8982022a039c38d0006021c039810107ea377469f81131a260404672897703e2087c0b680cd1d2d044e063810199ca329c4768d1302020c0469f4101994e04fc1ea81ff0cbe3dfc0058ae480e704040a68101014a000c5a981f7010e040409f807280f7117c03d804b02522efc170407383ce01cc0894101800605846ee8087000605540804161810e000c0aa8ce907aa04fc6a184f7043e414c126415d814627b20adc4f7207e3c4207bce2f177e03dc0a74155939205541de84ef0a02134c325909902920fac56540f589de3b6c10f809d86661e1400590728007021c001809d1b0a33541c38d7b1b1a12e41e3844d027e022c6cb83db07be1d540ad86f0813b000c04e838d1b55022e0458fe2813b0e3404e40eb800237d204ec003010e33941ea813f01d6027410f80970dd61df427f840920d602940988ffd073a03d46d0805706f103d614980fd2072375c68980a9023e05fa04ecca7007a0272075c0870006339409f83d51a7e3394576821f02da025c066ce530dcd027667283d5194e028c07a809d18c601444148da08007021c06680eb00062d241c08cd080070334001808702ba3f9c3ab844d078e07dc72a821311a5057e1c08ccc82bb021c066844d078e27cc090415b8a5e0322090c501198226643d240eb871a033607580cd189e3604043896b199d0336075812101d603340a6c391186d0336066808681d7021c0758ccf02223602075c003010e03ac670813f029a084c0fb821f15822c141fb83471e1505366708d3b09ee34ec09ec1c7006103ae09e8003010e053425e8213089a07dc58984ef00ae0d8c3d283c306f210ac07540d986c603620a6c0cd205e32fa06cc0d917b903361ea80cc827b021c09e8ce11b3a01441ea84ef066504f6043844d027a270466d813f1cae087c0a5c6e7012d04f604383cd019b11347274007870e3242001c003071a0332001c0cd010e000c64a8fe70eaa052c6354003819a021c0a68203078e2d247c189590eae000c00386db0df242440418e311a09033609e80cd02ab028c07740cd9a4e0334649413d82b6021c09e905109de0d8c651844d18da0f543d2413d808a324c6c08203204212f409e86d90dbe0fbc6ec87031f4a0a4c0aa8d02817b324c05e8cce82b7021c090815b0722044a0adcc93189e333c0a8c3d501e9053610183c71145052e226853313f2003485a4113822630ba09ec44d024612f42d44113817a30da088c3d5089a27e4005800d0a6607dc10f8e4a820f0f5404e4101995633a405ec3d503d1006e017801a810f02f4043838d1aa103c61e581e8810f02f408380bd020203c405e808702223774263811281d70b0c86440878a02043c5328111098e044c0758b15010e2ab40ab816102c62b2c53c829b167d044e1c68d8a82230e341c08cd2821f13c42778d2a820f0e346c840f1817a03c4080c38d0726314a078c0bd070e0e3423a8d7881df13bc84240eb83e225da074c4d31f69037e051821b1431036637786f681ab00f410190751fb1033627881c700761c3a05ecdb11aca360c2778ce30722) (q (ReplayFast.packedGroup 6 0x7fc37086d90afe1b9405f40cd990a022c64b4075871a002c0018ef1070e003c03a8c9b1afa34bc77f81cb1b2501d61e580cd034e01d206dc00b0982132c6bf8eff1b2901d606683870796000c048800b17a2349402b8eff1a56130409f8f8310b601d409186591a5202dc69840cd8016000c7788c7b0016000c77880cd193a132c003805707963bfc64b813f0cb2036c03ac7590eaa1e4439990f100e9033600580031de2001c1e580cd192a40343aa81150311033600580031de2001c77f80cd192e07c464140cd80060244064c3bb035502d6001800f2129029e260808080a704ec7514003871a014c005853d014e3264064823b070e35ec05a8d2d1dfe36440018f830eb61c1484d90cf1a110326029800b1aa60e1c6bd80b5219634b205ac05300160e1c6bd8eff1b22130402980a71932276c66a40a780a6002c05a83871af6029c77f8d9119aa04fc0458d97029a102407f81de814f014c05a800b070e35ec6968eff1b221c8466a813f0116365c0a6840901fe36344bb81f1014d02d60058053070e35ec0f18d5280a70e3402980c9016a0e1c005823b00fa11d466640c9816a0334064800b2196330a066c0c900163bfc05a8cbd00a6033466940c9836a02d602980f1016902fe1118ba9172102d6029807d017e002c0518829016902fe00580bf03a602d4864800a817f0e3405f80b500a60f2c68e8f5b0db61d5c87e89631eb61b6c3ab87b5032e3e0c6aa8d4f039e354205fc38d017e032405a800b094a014c08781d51a55043e005805700e60f2c7ad86db0eae43f437084b300761ed427889d90a9a3e0c25b86271b2a364c0a681790b2e10841ac81528193002c77f80b4817f014c03e8a7c816b0e1c05f80b5071a014c1c38d7903aa07f402940b5816a0e3400581d300a60e1c1e586a90a6607f46be815703ba228c70a8d770c4e133429580c91afe132c57789fb04ca2b5a064c5970cd62b6c50082610d8902d602983871a6e0e1c0ab838d059a349203ac573016a127a034c12700e9014e1c6805300d20324087872102be06b42608f830eae2934668844d042614cc0fb8fdf1caa096446488d319b21adc29388d8835b3774087415f99a637741298d8a821f043c39084c1149a33047ef410f9a56043c09e8cd2819301a40298c9709820322034c05302be06b40f480690016026c3b48387038107a66ee81ad835a07a4034cd5100d2353a0f4c00b070e07040f1c09b105107060058ccd1aee093c10841ad801601041c381c11aa206b468e82791a963e0c26084f11da61d543c3839919861ccc6aa813f0226126a0e0c1e50015057e0058c8502be074c1c390c91921057e0298c7b0382325a015c09b1e3e082401540bd87de01ae109806a80a70e3400581e303d2014c77f84c7017a0e1c0af41e383c62194005421194c60e1c6804053870e002c77f8d76803308b400c805284033bfc81841e9920e078a0f3c1d3026a0ca20f1c00b1dfe40c400340ff81fe3f9a066c0cd1f0507762a4815787961e3425986e30eb23dfc041815707bd041681081050f31072e26089da820b001473a400b871a0e4c0e5838d072607740058c33079604140f48c2c820b0e341c98c33001607740828a4d18a504161c6839303c62dec082818683c70e341c98c51098e0e4c0ee838d00160e0461941e18b3e021a04ec21f013a37a20cfc213206e04c41498171064a067a0eec38d072631541c981e303ba07820f1c393071a002c0078c33185a03ac62b41e1871a003c62b800b044230fc5e181f30e221c741c68faf0015077e6ee8d8c83bb0e34005823b17b1076620e8993082d0396302805b002e008c1ec8377092a049c176899301c9075e4d08748839f19ac0ca41c588b20f7414a84cf026e1d142cb866b084e108c0a38637067a1b12096c459077606540e283f9080604b2060c047024a0d7c04483a1018106b61e583c7199106ae2cc8647220e134c2b390290d7e121426f832c825b08d448d41218a0e007a073c4511c49024e0fc816d1cea3eda005c1210726002c62880e7077a06ac61983cb035a003c62a809318a63e0c5e987570eaa00344078533059a3fd461f8c39025a2172049c387189a024c0828c388127003c62a8387189a04ec04982cd1bba30fa049c3cb0f0a1b94049804d0c0906b61c98c3318ae06b40e78c52835b0e4c0058c5101ce0e1c62681ab020a06b20e7c13f098228f47f140e78726039c0e5c3871899039e1c981ab00163144073800f18aa30b4619809f039607f40e78c5303ab13045e9800113b1073e1e58b7d038a10740ca84030272322c09b834b18b23afc16090fd0236216a0e5c00f18aa30fc16585010076081453289d90b2e132c62c40e798ae30b40738c33079223fc61c813b023a216c7c1818718a5039e61680e718ad07061638f82837f14d485b41bd823a27ba0ddc9e3012906d61c38ccc820b04b422f83fb077a0f6420e84cd108e0c0c4938ef9020906b61de807907b2107422c8295038a06540d6893d06961d8c0a382b50a2506c609d8eb91dcd02de2cc84d3016d06a632b8195899a3fc2039c60100e5002e0058120822b1b9409f81150329069e29a85b2834b14c411481fb02da392c0068e6482571b94114895d1db904562b78fa281ff235c1e384b91339037e20e84d1087d002e06f80ff072630cc1148535098e) (ReplayFast.packedGroup 6 0x21941308153047a04fc1ea83630c861b9c3bd8ead1e1e13fc02681610812385a067c03504e2092411f844d07aa0a2c1b18e55027e0f54373877b1e1e13fc0898462806b100c07b803503222d4c0238159014a100c09980fd019e37945a983150912134c26c419184e208fc145826f02ba0bcc231415da1920a1c414403582ba2d4c0238159014a021c33e813301fa100c0678de504d20644169831520f21f0401a415d880603dc0a4819b04e20bbc0ae42f386c61412177c2ef08c643240e98b410a022b2a177c371206103de06380f704e10bae54a822c826f04dc12642db822203c20d0c05107a207dc3c182db013a1b9c0e184e90e2606840b58f0283b704fc82140038a02000c0ed89fc85cb0d0c11242e382a6026c12442e182da3c0a16ec4ef09e203fa16dc1f720210b66314854685ab0d8c78d42d1851e06f40ff88ed03e5071e29982bc838b071c0af4137848a04dc0ab41b78722054a062c193018a06d209bc0c5019903b62328ee5003a06dc076402783aa009c1164119851608bc743825a81db0fdc812811880330f7409b874501da051c1dc8019076e0e8c0e242cd8dce1c4c3d742cb814a41ac06d42c780aa11ca157c85304590a760528b5302a506ee08f812304dd066e09d82ae80f701ec14e819a800b1b5412f400187ae08a45c681fd000a00040dd42c59d4a0752161d0cd1e962f6a0e6c22f0f6a03fa02ec1cd00b90b0675c8e208363047c0d842bf823e04ec7639044857b3ccc3738f3a81c3049c07041a587ae0692095c3d7025500d61d9803480530f3c832401b8052006a07dd06f01f50ad61ee82c4855b0f5c15642b39476025a157c13f03590ab61148df31105019e03382ba8557088c3d682a99dd22e1a07bc45f01ed05960b286e68007000c1a442a780060d32152c003081d0a8e0018aec8543000c60b429f800636da14dc00317050a5e0018c18852b000c607428f800632a2145c003194d0a260018c0c8503000c60442798006307a13ac003182509c60018c2e84df000c639426d800632aa132c0031839098e0018bb284c3000c631425f800634fa12dc0031b4109660018db084af000c6dc425580063532129c0031ad109360018d628493000c6514245800636aa121c003181509060018da8847f000c652423d8006318211ac003189d08be0018d84845b000c6ba422b80063602112c0031b05086e0018d88842f000c667421180062fb20ffc0031b0d07ce0018db283d3000c63241e3800636b20efc0031b7507760018d6483ab000c68141cb800632e20e0c0031a2506f60018d14836b000c67641ad800634420d5c0031a1d069e0018d16832f000c61d4193800634320c4c00319e905ee0018da282c3000c62d415f800634ca0abc0031b39054e0018c5e822b000c633410f8006312207fc0031a4d03c60018d3c81d7000c68f40db80063102066c0031a7502fe0018c7c8173000c6a040b580062f5a053c003192502860018c868123000c5cc408b8006339a042c00319c502060018cbe80ff000c67040778006336a03ac003186d01160018c6c8083000c672400b800633a2003ccc70007002c0038003001e0e3466b400b808201f4022823b01460e341c38007001620a46664045871a01d40038045001501d61c6807500820f240038cd1197a00ec16a4075871a002c03a8007008b330c0e990c9008901d61c68041000e002c65e803b008a3bfc66980770141011600381b480830e340038c6b06a6000a003c04500fa0104005800700ae25ea003c387000e000c00780b4808b000c1a9800b008a08ec0038003001e11d40b04045800e002c001800f008a3bc41c68d54808b001c0208003001e002c64681d321920582003c38d000e01041e58081008a01f4042807f00ea0242042c007008a01f40518081070e000c007800b046602140c184d3144e13040458a0913ba3bfc0758d508117010410a8002808b001c0058041008a000c06680a701163e045318755022a02e477f82411a0d02e60058041008a054c001408b800e0e1c0058d771a9e3bfc0458d8a814f000c1b380408103000c0078840800f0e3400380030082002c778808100fe024400383cb045201d2048c38700163e047c18d771dfe362a040c387000602441dd8041041606ac06d80070016074c1e583df037a43245fc8d0080ff002c09190cf04e101d63ab87550db61b94489807e800f0e3400580031de2001c8658041870e0f2c001800f001601d404080a7017e03c4020807d014620a405c40418102029c1c6804081e3000c00784c7098236f2020c003001e002c6c78c9b14c601041208d0a814f0e3403a8081017e03c407f8003001e34bc0538d9281ff01f405183870006003c00588291abd03c61c680810006003c005826d193502fe04083870006003c0058eff016b02d46be408180ea002c05f807d014620a405f810f00ea0e1c1e580f10102349475e8d3481e30e1c1e58d4b1d7a064a05fc38d021e01d400580bf019a03c40ab8eff0116362c26380fe82af002c0208387000635dc0a9c2410421043e1c6815300ea0f2c0d383870016349468e8eff021d054e1c680750006002c13680cd8016001c77f80cc821f022c69540ff87960f7c0f9817a81e3000c0058d4f190a298c020824119e102fe001800b18f634a40208a63048233aa040c0811d32))) (q (q (ReplayFast.packedGroup 6 0x34400182390b8e10145e782990196383c06981830346253c186823114a6177c24740d1a0ae00f411d81b70d7a3d0c2e386df080a1dcc06582312206033e1c881968197181c06f40b380b2007400a80b3003101660218015003a00640c38391047a23b40cb4043801e005403e801900860f041ed837702f2032c232841d108e396c30282b90b06005c02c84b5028a033c13c86bd1452090a067d057015e06e415d8ebf0521032e00a8019003a010c059c3db036e3e2436c859b072208f2021c12908be2efc2e2894108060f6c1bb81790166043475f8195203e0b5c32e401d803a010c046c00f045d010e00e8019029a1024864882900ae03f477f83db002a010c07181490a8201f40518eb501fe0b7412e8501040a2afa021ceff17f20b94115401d8032005400e814d08123bfc1ed800f04b20d0c476824517f2070200ec01500320074013cbe5105100762a0801902f208dc02b90c910523bfc00a81d304ba140427781730292066c0fe8abe8033293c065822d002a009c115808d03aa0064007807d078203f4021821102ce013400e40278196005400c800f0a7a2fe4089802704060952065c38301960e440b040cb802a0e0c00c800f04b601f402180fd01960c9c06781571f12048c37086df09661dcc06880d70146080c06e84d109de03540c6846f07de2e2c43d8a1481a3003c12d8597152e13bc66f839905b1033e1c180150032003c12d80cb064e2fe426681931f8e1b8436c86cd0212033c06b82031e05033e20180fd008601f42cb908d103603445c582870495032e07e804311da064c0578bf902ae1ddc1f78740810f33ec4768d728037251407c87b28033003c5278015003209f4141804301fa129489180cb07de046c00d8bf717ce080c5f988b2803712943a58f790db21b9427780ec8033006c00c80e70029006e527801b0032005403e80a30706096c06b81571452035427780dd010e06342688c468037006400a807d0146033c4e480ee8033293c00c801b002a01f407e8211045a044c1e0822b011a01340ea4113802a08bc5fc8027040a079c07f4019949e005400d801900fa0f0487a905501fa01f4026838302ae064c0dd813b08a2089c29981fd1bf900662668403149e03f45fc908d003203de40d8fbe8037293c07e80430036005400ec01d045a0894115808d0eee07541f79040803b00741b1803d21ea0e0c1938157024611340c7401b949e03a409a840301fa3aa4146816f00361c9422240ed843e3e5a073c22f05d6095206ec15714522a5a067c07d02320402026d057024e05bc0dc401d87a2270200ac00f009a0054053806704aa08bc00e80ff05ba04f200ed06b003a0292033c22f044a04fc12a806701d2289410d406b844a031c033c1110455013600a80a700ce0134483822b00d6075408f80ff045e04c4106850105ba07ec549406b9e9205140a180af024a03fc0238821042208bc106824f1326023c11a82bb0a0207ec19782dd03922b62033c015014e0134410806704120f74098910b10ee0a4c1d18329019e099c128826b03a2107c18d858d0b160d146e54067904208447a48145028643740cf404d808e08bc11283d5009a03fc4328235009e1db437387710e26019c0ea839b045612f40d88e67208a03cc05483ef2035019e023812502da07ec0f6820d05ce0664047404d844a0f541048de50456113401582350eda1b9c37c8e550022435443b81d500630e840704015801e0054033804d072201ac07b8eff21ea01ac0738eff120e0d4409b84ef018a03740e2803081bb04ec228836307a20372035c1750596007677f83dd042601ac43b802f16ee0e841d18e1b003a0da42c0837281cf039c07680f7814a0984001c4ef000503b605781250b8a011c07e80cb1e92051423280af024a045c02383dd04f60bec04783a301da0adc16340e782ea433c16540678722019a067c047041a04c404783a30742442c149819f04ce09ac18d8323056a2e22055cebf1c01019e02680150156019c432826080cf241c1b1886502a6065c27780670b2e045488187750ede12cc16c839701cd019e4328197027613bc11d86bd0706058420e8c8b120e054c0cb811f0536011c098820d011e0e841d182b51d7e05bc5568a831c5224f403340ab802a01347a4814308ca04945df80af008e08ec35e80ab049e0a6c0ec816081570dc41278bcc809b0e4400a820104e100d61b18e3e802b0e440078035019e013400a823d053a029409f80c10292065c098811f139900562b680150336052405582590382040412283d508ae047c25e87a904323014098876f02d2076c24b90450ed60b241a78257010e1adc35283f1150a2a1c0c585f281bb14cc0fb821f1cae392c37387a2815700540a4819b015606b40ee8241023e13bc07e8047026205bc540850109fa084c11b81a1064d02ae00a819b01fa011c1b181310156113425e83d50a6604443a981890dfa047c15f88911d9502ae1ea80f50499005609285c501ee0964122844d097a0f54080827505420a5c09280fd008e02bc065828502fa0ff41f78e9502060d8c81c82f104be0a8c2e3803f02da087c11b8f2b1c96096c373805101ba1dc43848015081a102c23b81850156136a07bc0fd02fa0fbc07b81dd2072056c07840f7824a03f402380af00f240e44c981af219204dc0888350809b) (ReplayFast.packedGroup 6 0x6f4000828f024a39aa025c02b000600840de8001051e00fc04d81e9027e12f402782c103663bba01fc00300670444129402b800600041478021037a18bc14f40218006000414780210092040c03c82650b7200ac1e183d107aa05ec0f98eff00960b9c835829310ee04c41099049014a0e8418d835502ee00fc019404b800600ac1ea81f307a205ec00c841d0786008408182650b720004147810b1bb21dbc88181df09a2014c02584ac80a7012403c803f069601bc025c3a110ed00fe49e841d028e04843b1402b8006114401581f3003200fc0f4804f1dce1b9c73380111ca900fe001802b03e6006477f817b00a20d940e3402b8006047c0108001051e00ac0f4879d017a39c2015c003023e0084000828f009e1eac00888770006000414783bf1e3614cc14f40218042000c05c802b053e13dc00e81f30282040c000828f0292047c0988501150100ae001800106a60a3a00ec021000602e401f801909ee00dc02381fb005606f408f813b0262014c38a801d0095014e0988003017207ec27b82e104a608343188a9280971c5438b870b0df62eec7f0402b8032000c05c81fb02da00fc27b803708ca00ac7688ccb05ce0a1476a81ec8057006400180b903f605b4232803707de3b440ff82e703ae3c42014c03707ae08a401486e71dda3d22014c229003214c401b87131cc211940238f491da202bc0928145028609fc17381ef03d605ac0f88389011203944c98029219e253c02e80a4805302d407f815f00aa0e1406d40198096014c12d8019038200a41308385045d00660018019053d00a6025805304b6000c14f80371dfa1b9c37687130f22015c12f802b0052040202bc1751c8a093c151405380963bfc1308003053e0f5c114804f012a1bb43c885351cb614242ba404d82763ccc0a5404b86a600da021c2290a6a3bac77e403b8006000414780a11c8e1eb400a401988a204ec00c40378002029c012c001004a009e1c88270804b3bfc0009030802b09c477f8462800b013c11185768003000401383d70ada005400280370076054c09683bb099a100c0b0848700a2065c0128234807700dc00a80050002009c2b6803b025a00f61c8822a807700545274037802a00ec01b8197004e14d45d54037802a00ec182829b000a415c000802707ae01f4232809f024608a429a819d020a036c0f8804b05e2049c81c8fa520123fa44e982df01f500ce1ec8272800300cc0008015000a09841178bbd070a00dc12d4025823a009201bc4cd0806030c22c841d0c0a24d40ca844100b60d2c75f4001800200dc0134001804e00ec000801504c100ee0138f411e8900ce0008027802a000c010839103d100560018027002a00cc86481c303a6008402180b88067000c01381ff00064254013c0270066067406680ff1f1202c436c80f10dca3bfc77e815e806700cc013803b219e06aa01dc03b2196005201dc03b0066433c0c9403b81fa048c0198efd0dce1b6c7bc903903a900ce29a8bab002a0f5c01381d32192055c028811d004a08aa013c9c900fa009c02b807302ba00ec01981cc8077009c77f8bf9007606d447680f080772fe40138eff00fa057402b80730f6a00cc12c88ed038100ce0568014804f2fe4013803b0b860b14116402781fe057c5da81b4804b00f402940198452055413b40158032005403e80a31052000c1c1815f02f62e4c06b401981fa006400a807d042a0a4c051802507de2e2c019402580fa028c03e8eb517163db46eb811b0301006601381fd009a006400a803d00b22fe46b780251f1235cc36c8eff0dca3bf46ae4059809a005401e8cfb010e3a940bf404d80320c7c00a4027802a428c00cc015004e000c84a401584aa005408e812303aa2fe4115401580fa028c41482ae800b018c02c8005028201341eb8018800b00540028059009a1b540da401580c6001402c804d011a005201bc0010489005601b83d7002a3f1422b86330dde08ac29a83e0802b06ac00a81d4811b001402684030166000404681c08167001403e8135013e052419b408d877604d4183865308b90016002806380b2006e1c88224800b01640268063080604fc00d858900961b9c36d806120260012031c08d052a090c02c8037009e01343b686e70dd21b6c36b82f1125a07c436a80cd01c23e9481c8467080a03cc2e3806302e22a62046c15100b101ee226899680b3013429a8229047a04fc79587c70dce036c36d8713046a23b47c4819700f6054a00ac3d70a6a0054709404d809a008201cc65300710136001805903c60134001804f03e6100c03e82d10cbe006c02582a480b301340018037009e041c0f9404d800607a2012c0251e85010e27987e8804b04ac36c40239e56378412c8eff04b5008600181fe803b1d1c7e74019823a222200bc3d517be00d200ac6ef0069000e00a801d0006005c11a808d1216095200bc019003a000c00b8235083a322c00a807d001e0844410808d00420f041158f450db21b7c37287730046075409d91031f56086c10e8597059e39a2011c465220a01341768ebe804310746458403099a073c0ca86731d7e03dc2214017802a000c00b8225011a1db437386db2025005e00e823500070074001800f07220982001c043003a005403e809f001e00641ed837702f201641e080b320ae396c302850d0046005c01080250562)) (q (ReplayFast.packedGroup 6 0x74c0008383219201da006c0170002003404080150dc2004443280830089005e000886503fa011200ac00109660034040853303a6219402281fd18de429a009c4ef042d00460008865008a098c276811d0246072c03f845f040e01a2006c00d0002219402286e11eb5003600084b3042e13dc424400997f2072a002c0011dfe0d8c03f8085011607e476e86d91f6d000e03a80018006000400840038002004c002800d0006002412081e31dfe0aac0ab4001803a006c0068019002e004c0018001051e00541388531044615dc32b8195070a118a00ec01b001a005c009800300023bfc14782ab08c5006e0068019002e004c0028003000232c41eb80f4803300040538017920e001400181f3000a0894009800d1bba24c407840138026005c00281dc8027004c00c81e5002e001411e8017000a006a00bc0170033000400e8001000a08fc0538eff004d005e4838013800600240f1801300120004124401380120044126824f035604ec004800504823bfc0ab800d04520aa404c40118012005c0a940058032004c11d801100be000c004800507ea078a00cc021000b0044009800d0a62001432c823b0922007a009c00100260064053402180060004147401987220042009c0130022005e004803c80270044027800d0006100c4a5839b04aa094c00c81888023004400480010026054c115824d05c620a41c181568027004c023801107aa1244006800316a6031c00b809b04a6062412a853108ae0d8c397877b0c2203a44b1401782b2043a009c3d5001a000c0048001051e0924138853117f209bc053845706c61cbc3bd861101d209b2008c011001a000c0048001051e092413880a717f2005c13740118476002414e823b092200342a08067027e00445fc8012802312440a48011001a000c00481e3002e06aa008c23b001a000c2a089c901d2168411980110041004e006800905020a2400181e307aa004c5ee80d90dce114c22a880f013a26f427584f4804300341ea80030172094c27b809c803f000c2a081e0803314c416a401788ae0362009cbdd0446005a006c00d0002000c009828f05160064050801f02ca00ea00fc001047e000c1478019014205945ee40158002013c02880148033000400c801d88c600041b6401982ea002400082490122000c14785bd041e02dc136801904de00e4016812d096e057411f807104e100660018001051e08a400080910b7a002412480b704da083c001828f07ae0fec3288061099a1004215823f1d2604fc00b90cd1c42140c13884dd215d004e1a98003001a0024122829f00261b9c389907b1c89004e00982610006384c14f4013801209140098259027e0794001829f001a05d41518eaa802700244838244801b004c0068001051600246ee8244801b0d4c00080a70006003400c80a1046600940008003051e08a40048249047e04fc5ee89e50dda05243c8845f025e06fc036826c80330d4c00085bd0012092410580c904da0034001828f0a6a08a405383d70706118c3b48271009e38342bb801700390036001800106a60a3c11485bd00120924051820b019209b404f800d08c63bfc00c823e803b06a411f40199e56005e375877d0dda1e441eb8659098604fc87883d28027097c0008353017d00461118ac6801b0f5c2858042801300040048037047e113400b83d7001a3a2c0008009006e08fc09f801707ae3a82006c00100120d8c0534009802601e4023835302620834885808f01360e840068009015e045c7a38bbf05ce00440a780470026442c04d8131003a0022008c139002e0f5c00f816b045214d41594009802e004400481b5032e013c1564011802e0f5c13081c10032013c08f82591cce3aec77780a9136d0036009910b01360d4c00b83d7001a00440e08261045e013c1b185350579004600b800903aa005c009910b0012026c067400d8026011c098820d011e0e8400e80e08013002400683d700220022009c01700520f5c009802100a60084009802900460b6c0188a228047004c0108029002e24c403540218026006406080a5002e00a411183d706a6096401185350dde00d4117401380420064009802106a60962010c131002e00a429880030466004c11183d7004206b40fb84711e5202740d3871d09d21344123802b014a3bfc01780c48057274c0b18a26802700a400b83d7089a2f7437383530056004c0e0402b80060d4c248801700522f74375877d07ae050403d81e0805300a41a98100805300a4015801d03b900ae00b8029024a02bc248844d027e03040d280a501d603f48114029802e14d415383d700420622004c4510a620f5c15e86f700121bf486a4021809a0034008c0111ccd0076014801780060004147801706a60a7a00bc003003a07cc01081bd00020a3c299802b049e07a400b81fe8057000c00e803303e5007600e8003004206f401583d503e600fc0248252807f000c01583d503e60f440bd8eff00320004147823b043e07dc11980a504262822015c003004206f4000828f005600fc0f9804b04a6014e10f84651e923b4409c82e7059a025a025c003004206f401f81f30093000c000828f04121194024807904ca16e47a480af024a29245df814303d207fc1c2817b05d202aa01fc02b000600840de8001051e1244025811b007e00c442e404b8056012c01f80030042) (ReplayFast.packedGroup 3 0x280030722000410b4005800e000400280a3042e0e0c4148076800f000400580070012085c0cf80fd026241ac43b806502de0e74714838306f601da005c00700121402003c0010012010410b800b000a001c01780bb0101002e000800900260102004c001000a085c1a98001001e08cc003808b044214d402280a303ea024c5048215010100160008865008a00240068041001e085c00880810706001403b40098002098c2768865001a010400880b70016194c10780090776003c0458403026a00b4161815d12363b8c03b9005010a19d42858ab2801300044328045023a0022008c001042e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27367 : (runProg 6 (evenMask 217) (s27367,get4 s27367 0) p27367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4038 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z4795 u8 8) u56 56),Z1108,Z1108⟩,⟨(R u108 Z2155 108),Z6578,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4248,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5067,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,Z6956,Z2371,Z2371⟩,Z3267⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1534 94),(R Z5414 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z7353 u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3470⟩,⟨⟨Z906,Z4656,Z906,Z906⟩,⟨(R u36 Z1819 36),(R Z5998 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2841,(R (R Z7742 u98 98) u104 104),Z2841,Z2841⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4098,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1152 21),(R Z4813 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2205 108),Z6654,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4288,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1379 91),Z5165,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2408,Z7007,Z2408,Z2408⟩,Z3296⟩,⟨⟨Z680,Z4502,Z680,Z680⟩,⟨(R u94 Z1551 94),Z5529,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z7506,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3550⟩,⟨⟨Z932,Z4686,Z932,Z932⟩,⟨(R u101 Z1891 101),Z6090,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2909 u104 104),(R Z7773 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1206,(R Z4852 u8 8),Z1206,Z1206⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6798 u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3195⟩,⟨⟨(R u74 Z497 74),Z4324,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1396 27),(R Z5218 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u16 Z2444 16),(R Z7092 u71 71),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3312⟩,⟨⟨Z739,Z4546,Z739,Z739⟩,⟨(R u91 Z1590 91),Z5740,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R Z7544 u104 104),Z2753,Z2753⟩,Z3615⟩,⟨⟨Z985,Z4722,Z985,Z985⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6254 u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u121 Z2942 121),Z3891⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4204,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1241,(R Z4888 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2313 101),(R Z6858 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3236⟩,⟨⟨(R u91 Z544 91),Z4372,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z5334,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2525 121),(R (R Z7146 u71 71) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3378⟩,⟨⟨(R u16 Z790 16),Z4620,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1657 u80 80),(R Z5853 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2800,Z7659,Z2800,Z2800⟩,Z3710⟩,⟨⟨(R Z1041 u116 116),(R Z4768 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u57 Z2067 57),(R Z6462 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2975 121),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4046 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1133,(R Z4799 u8 8),Z1133,Z1133⟩,⟨Z2170,(R Z6605 u104 104),Z2170,Z2170⟩,(R u108 Z3097 108)⟩,⟨⟨Z294,Z4258,Z294,Z294⟩,⟨(R Z1331 u10 10),Z5073,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2378,Z6976,Z2378,Z2378⟩,Z3274⟩,⟨⟨(R Z640 u5 5),(R Z4456 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1538 94),Z5451,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2594,(R Z7359 u98 98),Z2594,Z2594⟩,Z3489⟩,⟨⟨Z910,Z4664,Z910,Z910⟩,⟨(R u36 Z1825 36),Z6018,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2854,(R (R Z7747 u98 98) u104 104),Z2854,Z2854⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4106 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1164 21),(R Z4820 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,Z3172⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨(R u91 Z1383 91),(R Z5174 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R Z7014 u104 104),Z2427,Z2427⟩,Z3300⟩,⟨⟨(R u74 Z704 74),Z4520,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1558 27),Z5578,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2662 52),(R Z7525 u98 98),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3569⟩,⟨⟨(R u27 Z941 27),(R Z4694 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R Z6114 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),(R Z7803 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4857 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6821 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u74 Z504 74),Z4343,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1400 27),Z5251,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u16 Z2451 16),(R Z7113 u71 71),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3316⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4592,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),Z5796,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7565,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3639⟩,⟨⟨(R u52 Z1005 52),Z4730,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1961 37),Z6270,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z181,Z4212,Z181,Z181⟩,⟨Z1245,(R Z4892 u8 8),Z1245,Z1245⟩,⟨(R u101 Z2322 101),Z6869,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3241⟩,⟨⟨(R u91 Z554 91),Z4398,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1467 21),Z5383,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2541,(R (R Z7151 u71 71) u104 104),Z2541,Z2541⟩,Z3385⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4630,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5864 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,(R Z7665 u104 104),Z2804,Z2804⟩,Z3719⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4776 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6536 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121),(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4058,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,(R Z4804 u8 8),Z1137,Z1137⟩,⟨(R Z2193 u44 44),(R Z6610 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4266,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u74 Z1349 74),Z5086,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2382,(R Z6992 u98 98),Z2382,Z2382⟩,Z3283⟩,⟨⟨Z665,Z4468,Z665,Z665⟩,⟨(R u94 Z1542 94),Z5485,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2641 u116 116),(R Z7372 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3517⟩,⟨⟨Z920,Z4672,Z920,Z920⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6046,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2858,(R Z7760 u98 98),Z2858,Z2858⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),(R Z4824 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2255 108),Z6725,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4304,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),(R Z5183 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,Z7029,Z2432,Z2432⟩,Z3304⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4530,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1566 27),(R Z5698 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),(R Z7530 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z6138 u71 71) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2933 121),(R Z7809 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨(R u37 Z2285 37),(R Z6842 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u74 Z509 74),(R Z4354 u56 56),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1421 91),Z5313,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2467 108),(R (R Z7131 u71 71) u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3337⟩,⟨⟨(R Z776 u71 71),Z4600,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u16 Z1626 16),(R Z5812 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2790,(R Z7647 u98 98),Z2790,Z2790⟩,Z3666⟩,⟨⟨Z1026,(R Z4753 u8 8),Z1026,Z1026⟩,⟨(R u37 Z1971 37),(R Z6364 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57),(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4230,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1250,(R Z4901 u8 8),Z1250,Z1250⟩,⟨Z2342,(R Z6922 u98 98),Z2342,Z2342⟩,Z3252⟩,⟨⟨Z560,Z4410,Z560,Z560⟩,⟨(R u94 Z1483 94),Z5401,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 Z2554 52),(R Z7333 u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3410⟩,⟨⟨(R u65 Z866 65),Z4640,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨Z2824,Z7677,Z2824,Z2824⟩,Z3743⟩,⟨⟨Z1095,(R Z4782 u8 8),Z1095,Z1095⟩,⟨Z2134,(R Z6548 u98 98),Z2134,Z2134⟩,Z2998,(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1141 94),(R (R Z4809 u8 8) u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2198 108),(R Z6620 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z326 u5 5),Z4278,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u74 Z1353 74),(R Z5111 u56 56),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2401,(R Z6998 u98 98),Z2401,Z2401⟩,Z3292⟩,⟨⟨Z670,Z4486,Z670,Z670⟩,⟨(R u94 Z1546 94),(R Z5503 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2646,Z7383,Z2646,Z2646⟩,Z3524⟩,⟨⟨Z925,(R Z4679 u56 56),Z925,Z925⟩,⟨(R u37 Z1885 37),(R Z6072 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2900,(R Z7767 u98 98),Z2900,Z2900⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4126,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4842 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2262 108),(R Z6769 u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u94 Z3188 94)⟩,⟨⟨(R u74 Z486 74),Z4312,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1392 91),Z5193,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,(R (R Z7060 u71 71) u104 104),Z2437,Z2437⟩,Z3308⟩,⟨⟨Z724,(R Z4538 u56 56),Z724,Z724⟩,⟨(R u91 Z1580 91),Z5735,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2732 101),Z7537,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩,⟨⟨(R u91 Z977 91),(R Z4712 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R Z6158 u71 71),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2938 121),(R Z7816 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4190,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1237,(R Z4884 u8 8),Z1237,Z1237⟩,⟨(R u101 Z2304 101),(R Z6847 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨(R u27 Z518 27),Z4359,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5321,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z7136 u71 71) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨(R u16 Z783 16),Z4610,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1641,(R Z5848 u56 56),Z1641,Z1641⟩,⟨Z2794,(R Z7652 u104 104),Z2794,Z2794⟩,Z3694⟩,⟨⟨(R Z1037 u116 116),(R Z4761 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1995 101),Z6378,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2955 57),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4240 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5043 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6947,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3260⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4428,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u94 Z1530 94),(R Z5408 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2574,Z7338,Z2574,Z2574⟩,Z3443⟩,⟨⟨Z896,Z4648,Z896,Z896⟩,⟨(R Z1813 u100 100),Z5982,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2834,(R Z7736 u98 98),Z2834,Z2834⟩,Z3750⟩,⟨⟨(R u21 Z1101 21),(R Z4787 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6560 u98 98),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4030 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4040 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R Z4796 u8 8),Z1111,Z1111⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6580,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,Z3052⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4250,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5069 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,Z6958,Z2374,Z2374⟩,Z3268⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u94 Z1535 94),Z5426,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7354 u98 98) u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3472⟩,⟨⟨Z907,(R Z4658 u56 56),Z907,Z907⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6000 u104 104),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2843,(R (R Z7743 u98 98) u104 104),Z2843,Z2843⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R Z4814 u8 8),Z1158,Z1158⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4290,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1380 91),(R Z5168 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,(R Z7010 u104 104),Z2414,Z2414⟩,Z3297⟩,⟨⟨(R u16 Z686 16),Z4504,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1552 94),(R Z5555 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2656 52),Z7509,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3563⟩,⟨⟨Z933,Z4688,Z933,Z933⟩,⟨(R u101 Z1892 101),Z6094,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7774 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4156,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1212,(R Z4853 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2272 108),Z6800,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3196⟩,⟨⟨(R u74 Z498 74),Z4326,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1397 27),Z5219,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u16 Z2445 16),(R (R Z7108 u71 71) u98 98),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3313⟩,⟨⟨Z763,Z4548,Z763,Z763⟩,⟨(R u91 Z1591 91),(R Z5747 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2760,(R Z7545 u104 104),Z2760,Z2760⟩,Z3616⟩,⟨⟨Z989,Z4724,Z989,Z989⟩,⟨Z1958,Z6258,Z1958,Z1958⟩,(R u121 Z2943 121),(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4206,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1242,(R Z4889 u8 8),Z1242,Z1242⟩,⟨(R u101 Z2316 101),(R Z6860 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3237⟩,⟨⟨(R u91 Z546 91),Z4378,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z5335,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),(R (R Z7147 u71 71) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩,⟨⟨(R u16 Z793 16),Z4622,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2801,(R Z7661 u104 104),Z2801,Z2801⟩,Z3713⟩,⟨⟨(R u21 Z1044 21),(R Z4769 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2093 121),Z6489,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2976 121),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4048 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,(R Z4800 u8 8),Z1134,Z1134⟩,⟨Z2181,(R Z6606 u104 104),Z2181,Z2181⟩,(R Z3100 u116 116)⟩,⟨⟨Z295,Z4260,Z295,Z295⟩,⟨(R u94 Z1344 94),Z5079,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2379,Z6979,Z2379,Z2379⟩,Z3276⟩,⟨⟨(R Z642 u5 5),Z4458,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1539 94),Z5461,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u52 Z2600 52),(R Z7360 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3491⟩,⟨⟨Z911,Z4666,Z911,Z911⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6030 u71 71),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2855,(R Z7754 u98 98),Z2855,Z2855⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R Z4821 u8 8),Z1181,Z1181⟩,⟨(R u108 Z2250 108),Z6706,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z429 u10 10),(R Z4298 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1384 91),Z5177,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z7015 u104 104),Z2429,Z2429⟩,Z3301⟩,⟨⟨(R u94 Z705 94),Z4522,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1559 27),(R Z5582 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 (R u36 Z2663 36) 52),(R Z7526 u98 98),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,Z3570⟩,⟨⟨(R u27 Z945 27),(R Z4696 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R (R Z6130 u71 71) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),(R Z7805 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4174 u56 56),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1230,(R Z4858 u8 8),Z1230,Z1230⟩,⟨Z2276,Z6823,Z2276,Z2276⟩,(R u94 Z3200 94)⟩,⟨⟨(R u74 Z506 74),Z4346,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1401 27),(R Z5299 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2455 16),(R Z7117 u71 71),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3319⟩,⟨⟨(R Z773 u80 80),Z4594,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z5805,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7643 u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3641⟩,⟨⟨(R u52 Z1008 52),Z4732,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1962 37),Z6272,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2947 57),(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z184,Z4220,Z184,Z184⟩,⟨Z1246,(R (R Z4898 u8 8) u56 56),Z1246,Z1246⟩,⟨Z2325,(R (R Z6891 u71 71) u98 98),Z2325,Z2325⟩,Z3245⟩,⟨⟨(R u91 Z555 91),Z4400,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1470 u30 30),(R Z5386 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2547,(R Z7310 u98 98),Z2547,Z2547⟩,Z3386⟩,⟨⟨Z830,(R Z4634 u56 56),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,(R Z7666 u104 104),Z2805,Z2805⟩,Z3722⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4777 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R (R Z6538 u98 98) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2980 121),(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4072,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u94 Z1138 94),(R Z4805 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2194 u44 44),(R Z6617 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4268,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z5096,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2388,(R (R Z6993 u98 98) u104 104),Z2388,Z2388⟩,(R Z3285 u56 56)⟩,⟨⟨Z666,Z4470,Z666,Z666⟩,⟨(R u94 Z1543 94),(R Z5490 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R Z2642 u116 116),(R Z7374 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3519⟩,⟨⟨Z922,Z4674,Z922,Z922⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6062 u98 98),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2887,(R Z7761 u98 98),Z2887,Z2887⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4825 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2256 108),(R (R Z6738 u71 71) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u65 Z443 65),Z4306,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z5186,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,Z7035,Z2433,Z2433⟩,Z3305⟩,⟨⟨(R u74 Z715 74),Z4532,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1570 27),(R Z5702 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7531 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3578⟩,⟨⟨(R u91 Z970 91),Z4706,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R (R Z6140 u71 71) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),(R Z7810 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1234,(R Z4876 u8 8),Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R Z6843 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u74 Z510 74),(R Z4355 u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1422 91),Z5315,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2473 108),(R (R Z7132 u71 71) u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3339⟩,⟨⟨(R u16 Z778 16),Z4604,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1628 u30 30),Z5829,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2791,(R Z7649 u98 98),Z2791,Z2791⟩,Z3670⟩,⟨⟨Z1027,(R Z4754 u8 8),Z1027,Z1027⟩,⟨(R u37 Z1972 37),Z6366,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2951 57),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4232,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1251,(R Z4902 u8 8),Z1251,Z1251⟩,⟨Z2345,(R Z6924 u104 104),Z2345,Z2345⟩,Z3257⟩,⟨⟨Z565,Z4412,Z565,Z565⟩,⟨(R Z1499 u85 85),Z5403,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2557 52),Z7334,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3432⟩,⟨⟨(R Z878 u85 85),Z4642,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u36 Z1773 36),(R Z5958 u71 71),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2827 u56 56),Z7679,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3746⟩,⟨⟨(R u21 Z1096 21),(R Z4783 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6550 u98 98),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u85 85),(R Z4810 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2200 108),(R Z6622 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z391,Z4280,Z391,Z391⟩,⟨(R u27 Z1365 27),(R Z5134 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2404,(R Z6999 u98 98),Z2404,Z2404⟩,Z3293⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨(R u94 Z1547 94),(R Z5504 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u52 Z2649 52),Z7387,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3525⟩,⟨⟨Z929,(R Z4680 u56 56),Z929,Z929⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6078,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7768 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R (R Z4845 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u108 Z2265 108),(R Z6771 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3192⟩,⟨⟨(R u74 Z488 74),Z4314,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1393 91),(R Z5204 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R Z7066 u71 71),Z2438,Z2438⟩,Z3309⟩,⟨⟨(R u16 Z726 16),(R Z4540 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1584 91),Z5736,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2734 101),(R Z7540 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3596⟩,⟨⟨(R u91 Z979 91),(R Z4716 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1939 101),(R Z6162 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2939 121),(R Z7817 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z4885 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u101 Z2307 101),(R Z6848 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3232⟩,⟨⟨(R u27 Z522 27),Z4360,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),(R Z5323 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),(R (R Z7137 u71 71) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩,⟨⟨(R u16 Z784 16),Z4612,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1643 94),Z5850,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2795,Z7654,Z2795,Z2795⟩,Z3696⟩,⟨⟨(R Z1038 u116 116),(R Z4762 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1996 101),Z6390,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2956 57),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4242,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5058,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),(R Z6949 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3262⟩,⟨⟨(R u74 Z605 74),Z4434,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1531 94),Z5409,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2585,Z7340,Z2585,Z2585⟩,Z3446⟩,⟨⟨Z898,Z4650,Z898,Z898⟩,⟨(R Z1814 u100 100),(R Z5990 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2837,(R Z7738 u98 98),Z2837,Z2837⟩,Z3752⟩,⟨⟨(R u21 Z1102 21),(R Z4792 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2144 108),(R Z6564 u98 98),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4032 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z4797 u8 8),Z1114,Z1114⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6582,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4254,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1307,Z5070,Z1307,Z1307⟩,⟨Z2376,(R Z6972 u98 98),Z2376,Z2376⟩,Z3270⟩,⟨⟨Z621,Z4452,Z621,Z621⟩,⟨(R u94 Z1536 94),(R Z5427 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2592 u98 98),(R Z7356 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3475⟩,⟨⟨Z908,(R Z4660 u56 56),Z908,Z908⟩,⟨(R u36 Z1822 36),Z6006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2850,(R (R Z7745 u98 98) u104 104),Z2850,Z2850⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1160 21),(R Z4815 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2211,Z6670,Z2211,Z2211⟩,Z3155⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4292,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1381 91),Z5171,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,(R Z7011 u104 104),Z2415,Z2415⟩,Z3298⟩,⟨⟨(R u74 Z702 74),Z4508,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u52 (R u36 Z2657 36) 52),(R Z7522 u98 98),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3564⟩,⟨⟨Z934,Z4690,Z934,Z934⟩,⟨(R u101 Z1893 101),Z6098,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7775 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4855 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6819 u98 98),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u74 Z499 74),Z4328,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1398 27),Z5228,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,(R Z7109 u71 71),Z2449,Z2449⟩,Z3314⟩,⟨⟨Z766,Z4550,Z766,Z766⟩,⟨(R u91 Z1592 91),(R Z5748 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,Z7552,Z2771,Z2771⟩,Z3620⟩,⟨⟨Z1001,Z4726,Z1001,Z1001⟩,⟨(R u37 Z1959 37),Z6260,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2944 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z173,Z4207,Z173,Z173⟩,⟨Z1243,(R (R Z4890 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u101 Z2317 101),(R Z6861 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3239⟩,⟨⟨(R u91 Z548 91),Z4380,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,Z5341,Z1446,Z1446⟩,⟨(R u121 Z2532 121),(R (R Z7149 u71 71) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3382⟩,⟨⟨(R u16 Z796 16),Z4626,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5857 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2802,(R Z7662 u104 104),Z2802,Z2802⟩,Z3716⟩,⟨⟨(R u21 Z1046 21),(R Z4770 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2096 121),Z6491,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2977 121),(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4052,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u94 Z1135 94),(R Z4801 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2188,(R Z6607 u104 104),Z2188,Z2188⟩,Z3105⟩,⟨⟨Z296,Z4262,Z296,Z296⟩,⟨(R u94 (R u74 Z1345 74) 94),Z5081,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2380,Z6980,Z2380,Z2380⟩,Z3277⟩,⟨⟨(R Z644 u5 5),Z4460,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u94 Z1540 94),(R Z5477 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2632,(R Z7362 u104 104),Z2632,Z2632⟩,Z3495⟩,⟨⟨Z913,Z4668,Z913,Z913⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6038,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2856,(R Z7756 u98 98),Z2856,Z2856⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,(R (R Z4822 u8 8) u56 56),Z1183,Z1183⟩,⟨(R u108 Z2252 108),(R Z6721 u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4300 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),(R Z5179 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z7022,Z2430,Z2430⟩,Z3302⟩,⟨⟨Z706,Z4526,Z706,Z706⟩,⟨(R u27 Z1560 27),Z5602,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z7528 u98 98),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3572⟩,⟨⟨(R u27 Z954 27),Z4698,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),(R Z6134 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2931 121),(R Z7806 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4176 u56 56),Z88,Z88⟩,⟨Z1231,(R Z4869 u8 8),Z1231,Z1231⟩,⟨(R u37 Z2278 37),(R Z6839 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨(R u74 Z507 74),Z4348,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1403 27),(R Z5307 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2462 108),(R (R Z7128 u71 71) u98 98),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3326⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4596,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1606,(R Z5807 u56 56),Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7644 u98 98) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3661⟩,⟨⟨Z1016,(R Z4751 u8 8),Z1016,Z1016⟩,⟨(R u37 Z1969 37),Z6282,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2948 57),(R Z3983 u8 8)⟩⟩,⟨⟨⟨Z188,Z4222,Z188,Z188⟩,⟨Z1247,(R (R Z4899 u8 8) u56 56),Z1247,Z1247⟩,⟨Z2329,(R (R Z6893 u71 71) u104 104),Z2329,Z2329⟩,Z3246⟩,⟨⟨(R u91 Z557 91),(R Z4406 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1476 94),Z5388,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2548,(R Z7312 u104 104),Z2548,Z2548⟩,Z3388⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4636 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u36 Z1726 36),(R Z5870 u56 56),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2806,Z7673,Z2806,Z2806⟩,Z3724⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4780 u8 8) u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2112,(R (R Z6540 u98 98) u104 104),Z2112,Z2112⟩,(R u121 Z2981 121),(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u94 Z1139 94),(R Z4806 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2195 u44 44),(R Z6618 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4270,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u94 Z1351 94),(R Z5098 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2389,(R Z6995 u98 98),Z2389,Z2389⟩,(R Z3289 u56 56)⟩,⟨⟨Z668,Z4472,Z668,Z668⟩,⟨(R u94 Z1544 94),(R Z5495 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R Z2644 u116 116),(R Z7375 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3521⟩,⟨⟨Z923,Z4676,Z923,Z923⟩,⟨(R u37 Z1879 37),Z6066,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2889,(R Z7762 u98 98),Z2889,Z2889⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4831 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2259 108),(R Z6739 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3186⟩,⟨⟨(R u65 Z447 65),Z4308,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),(R Z5187 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,(R Z7056 u71 71),Z2434,Z2434⟩,Z3306⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4534,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1571 27),(R Z5703 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7533,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3579⟩,⟨⟨(R u91 Z971 91),Z4708,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R Z6146 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2935 121),(R Z7811 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4184,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,(R Z4882 u8 8),Z1235,Z1235⟩,⟨(R u37 Z2290 37),(R Z6845 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3205⟩,⟨⟨(R u74 Z511 74),(R Z4356 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1423 91),Z5318,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7134 u71 71) u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3341⟩,⟨⟨(R u16 Z780 16),(R Z4606 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1634 94),Z5841,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2792,(R Z7650 u98 98),Z2792,Z2792⟩,Z3689⟩,⟨⟨Z1029,(R Z4756 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1973 37),(R Z6370 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2952 57),(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4236,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1253,(R Z4903 u8 8),Z1253,Z1253⟩,⟨Z2348,Z6926,Z2348,Z2348⟩,Z3258⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4416,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1527 94),(R Z5404 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2558,(R Z7335 u104 104),Z2558,Z2558⟩,Z3433⟩,⟨⟨Z883,Z4644,Z883,Z883⟩,⟨Z1811,Z5966,Z1811,Z1811⟩,⟨(R Z2829 u56 56),(R (R Z7733 u98 98) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3747⟩,⟨⟨(R u21 Z1098 21),(R Z4784 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6552 u98 98),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4026 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R Z4811 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2201 108),(R Z6624 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4282,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1377 27),Z5159,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,(R Z7000 u98 98),Z2406,Z2406⟩,Z3294⟩,⟨⟨(R u16 Z673 16),Z4492,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1548 94),Z5506,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 (R u36 Z2650 36) 52),(R Z7502 u98 98),(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,Z3545⟩,⟨⟨Z930,Z4682,Z930,Z930⟩,⟨(R u101 Z1889 101),Z6080,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2907 u116 116),(R Z7770 u104 104),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,(R Z4846 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2268 108),Z6773,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u74 Z491 74),Z4316,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1394,Z5215,Z1394,Z1394⟩,⟨(R u16 Z2439 16),(R (R Z7085 u71 71) u98 98),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3310⟩,⟨⟨(R u16 Z728 16),Z4542,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1585 91),Z5737,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2738 101),(R Z7541 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R u91 Z980 91),(R Z4718 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),(R Z6166 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2940 121),Z7835,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3883⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4196,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1239,(R Z4886 u8 8),Z1239,Z1239⟩,⟨(R u101 Z2310 101),Z6850,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨(R u27 Z531 27),Z4364,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z5325,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R Z7140 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨(R u16 Z787 16),Z4614,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u94 Z1647 94),Z5851,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2796,Z7657,Z2796,Z2796⟩,Z3707⟩,⟨⟨(R Z1039 u116 116),(R Z4765 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1998 101),(R Z6454 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121),(R Z3998 u8 8)⟩⟩,⟨⟨⟨Z247,Z4244,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5065,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),(R Z6951 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3264⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4444,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u94 Z1532 94),(R Z5412 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7341,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3449⟩,⟨⟨Z901,Z4652,Z901,Z901⟩,⟨(R Z1815 u100 100),(R Z5992 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2839,(R Z7739 u98 98),Z2839,Z2839⟩,Z3754⟩,⟨⟨(R u21 Z1105 21),(R Z4793 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6570 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4034 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4044 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1132 94),(R Z4798 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u74 Z2162 74),Z6590,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u108 Z3090 108)⟩,⟨⟨Z287,Z4256,Z287,Z287⟩,⟨(R (R Z1330 u10 10) u30 30),Z5072,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2377,(R Z6974 u104 104),Z2377,Z2377⟩,Z3271⟩,⟨⟨Z628,(R Z4454 u56 56),Z628,Z628⟩,⟨(R u94 Z1537 94),Z5428,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7357 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3488⟩,⟨⟨Z909,Z4662,Z909,Z909⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6010,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2853,(R (R Z7746 u98 98) u104 104),Z2853,Z2853⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1162 21),(R Z4819 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2214,Z6672,Z2214,Z2214⟩,Z3158⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4294,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1382 91),Z5172,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,(R Z7013 u104 104),Z2418,Z2418⟩,Z3299⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4518,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1554 27),Z5574,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R (R Z7523 u98 98) u104 104),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3566⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R u101 Z1894 101),(R Z6106 u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),Z7782,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4166,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4856 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6820,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3198⟩,⟨⟨(R u74 Z501 74),Z4336,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1399 27),(R Z5231 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u16 Z2450 16),(R (R Z7110 u71 71) u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3315⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4552,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),(R Z5749 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7554,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3635⟩,⟨⟨(R u52 Z1002 52),Z4728,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1960 37),(R Z6262 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121),(R Z3978 u8 8)⟩⟩,⟨⟨⟨Z175,Z4210,Z175,Z175⟩,⟨Z1244,(R Z4891 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2320 101),(R Z6862 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3240⟩,⟨⟨(R u91 Z550 91),Z4388,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,(R Z5359 u56 56),Z1447,Z1447⟩,⟨Z2537,(R (R Z7150 u71 71) u104 104),Z2537,Z2537⟩,Z3384⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4628,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2803,(R Z7664 u104 104),Z2803,Z2803⟩,Z3718⟩,⟨⟨(R u21 Z1051 21),(R Z4772 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2102 121),(R Z6534 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2978 121),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1136 94),(R Z4802 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2191 u44 44),(R Z6608 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z298,Z4264,Z298,Z298⟩,⟨(R u74 Z1347 74),(R Z5084 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2381,Z6981,Z2381,Z2381⟩,Z3280⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨(R u94 Z1541 94),Z5478,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2639,(R Z7371 u104 104),Z2639,Z2639⟩,Z3496⟩,⟨⟨Z918,Z4670,Z918,Z918⟩,⟨(R u36 Z1831 36),Z6040,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2857,(R Z7757 u98 98),Z2857,Z2857⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4823 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2253 108),(R Z6723 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3182 u30 30)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4302,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z7026,Z2431,Z2431⟩,Z3303⟩,⟨⟨(R u94 Z707 94),Z4528,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1565 27),(R Z5676 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2700,(R Z7529 u98 98),Z2700,Z2700⟩,Z3574⟩,⟨⟨(R u91 Z964 91),Z4700,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R Z6136 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),(R Z7807 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4178,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1232,(R Z4870 u8 8),Z1232,Z1232⟩,⟨(R u37 Z2284 37),(R (R Z6840 u98 98) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u74 Z508 74),Z4352,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1404 27),(R Z5308 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2464,(R (R (R Z7129 u71 71) u98 98) u104 104),Z2464,Z2464⟩,Z3331⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4598,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u16 Z1614 16),(R Z5811 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2781,(R Z7646 u98 98),Z2781,Z2781⟩,Z3663⟩,⟨⟨Z1018,(R Z4752 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1970 37),(R Z6362 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4226,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1249,(R (R Z4900 u8 8) u56 56),Z1249,Z1249⟩,⟨Z2341,Z6920,Z2341,Z2341⟩,Z3251⟩,⟨⟨(R u91 Z558 91),(R Z4408 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1477 94),(R Z5399 u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u52 Z2553 52),Z7314,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3390⟩,⟨⟨(R u65 Z859 65),Z4638,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),(R Z5871 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2821,Z7675,Z2821,Z2821⟩,Z3742⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4781 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2117,(R Z6546 u98 98),Z2117,Z2117⟩,(R u121 Z2982 121),(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,(R Z4807 u8 8),Z1140,Z1140⟩,⟨(R u108 Z2197 108),(R Z6619 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4272,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z5099,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2392,(R Z6996 u98 98),Z2392,Z2392⟩,Z3291⟩,⟨⟨Z669,Z4480,Z669,Z669⟩,⟨(R u94 Z1545 94),(R Z5499 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2645 u116 116),(R Z7376 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3522⟩,⟨⟨Z924,(R Z4678 u56 56),Z924,Z924⟩,⟨(R u37 Z1880 37),(R Z6070 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2894,(R Z7766 u98 98),Z2894,Z2894⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u71 71),(R (R Z4834 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2261 108),(R (R Z6740 u71 71) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3187⟩,⟨⟨(R u65 Z450 65),Z4310,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R Z5188 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,(R (R Z7058 u71 71) u98 98),Z2435,Z2435⟩,Z3307⟩,⟨⟨(R u94 Z717 94),Z4536,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1572 27),(R Z5734 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2729 101),Z7536,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨(R u91 Z973 91),(R Z4710 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R Z6150 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2936 121),(R Z7815 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R Z4883 u8 8),Z1236,Z1236⟩,⟨(R u37 Z2291 37),(R Z6846 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211⟩,⟨⟨Z512,Z4358,Z512,Z512⟩,⟨(R u91 Z1424 91),Z5320,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,(R (R Z7135 u71 71) u98 98),Z2488,Z2488⟩,Z3353⟩,⟨⟨(R u16 Z781 16),(R Z4608 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u94 Z1636 94),(R Z5847 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2793,(R Z7651 u98 98),Z2793,Z2793⟩,Z3690⟩,⟨⟨Z1036,(R Z4759 u8 8),Z1036,Z1036⟩,⟨(R u37 Z1974 37),(R Z6372 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2953 57),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4238 u56 56),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4988,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6929,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3259⟩,⟨⟨(R u74 Z593 74),Z4426,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1529 94),Z5405,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2560,Z7337,Z2560,Z2560⟩,Z3441⟩,⟨⟨Z894,Z4646,Z894,Z894⟩,⟨(R Z1812 u100 100),Z5974,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2830 u56 56),(R Z7735 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3749⟩,⟨⟨(R u21 Z1099 21),(R Z4785 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6558 u98 98),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1151 21),(R Z4812 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2203 108),(R Z6626 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4286,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1378 91),(R Z5161 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2407,(R Z7001 u104 104),Z2407,Z2407⟩,Z3295⟩,⟨⟨(R u16 Z675 16),(R Z4500 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1549 94),Z5507,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 Z2651 52),(R Z7504 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3546⟩,⟨⟨Z931,Z4684,Z931,Z931⟩,⟨(R u101 Z1890 101),Z6082,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7771 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,(R Z4847 u8 8),Z1203,Z1203⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6796 u98 98),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u94 Z3194 94)⟩,⟨⟨(R u74 Z492 74),Z4320,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1395 27),Z5216,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2443,(R (R Z7087 u71 71) u104 104),Z2443,Z2443⟩,Z3311⟩,⟨⟨(R u16 Z733 16),Z4544,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1586 91),(R Z5739 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2740 101),(R Z7543 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩,⟨⟨(R u91 Z982 91),(R Z4720 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1941 101),Z6238,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2941 121),Z7836,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3888⟩⟩,⟨⟨⟨Z141,Z4198,Z141,Z141⟩,⟨Z1240,(R Z4887 u8 8),Z1240,Z1240⟩,⟨(R u101 Z2311 101),(R Z6857 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨(R u91 Z541 91),Z4368,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1428 91),Z5326,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R Z7144 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3376⟩,⟨⟨(R u16 Z789 16),Z4616,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1650,Z5852,Z1650,Z1650⟩,⟨Z2797,Z7658,Z2797,Z2797⟩,Z3708⟩,⟨⟨(R Z1040 u116 116),(R Z4766 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6458,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2974 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4246,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5066,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,Z6953,Z2367,Z2367⟩,Z3265⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4446,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u94 Z1533 94),(R Z5413 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2589 u116 116),Z7342,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3469⟩,⟨⟨Z905,Z4654,Z905,Z905⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨Z2840,(R Z7740 u98 98),Z2840,Z2840⟩,Z3756⟩,⟨⟨Z1107,(R Z4794 u8 8),Z1107,Z1107⟩,⟨(R u74 Z2150 74),(R Z6572 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4036 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27367 ok27367)
