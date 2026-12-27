import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 89462576903014139050622984) (lf 1035920282936459304) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129757137707148) (lf 1080989268317077576) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735727) (lf 1152996279988043784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 17985282052) (lf 107212585435160) (lf 17985282052) (lf 17985282052)) (node (lf 132504104607917) (lf 1144040758854008934) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711852233) (lf 1153019920025387016) (lf 16711852233) (lf 16711852233)) (node (lf 8658034805) (lf 6493992588950267789338) (lf 8658034805) (lf 8658034805))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1144046257217454108) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 135800692539428) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 1071953475719970864) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4362313753) (lf 1117002671837872200) (lf 4362313753) (lf 4362313753)) (node (lf 17114325151) (lf 1008911881190768704) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846502) (lf 122052099571763) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 163834346455074) (lf 1035923581471342638) (lf 163834346455074) (lf 163834346455074)) (node (lf 1728595) (lf 1080987070233313366) (lf 1728595) (lf 1728595)) (node (lf 140753663541424) (lf 693631313797922828) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 95668115996806) (lf 136352529252472) (lf 95668115996806) (lf 95668115996806)) (node (lf 417811) (lf 1080990364607496216) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 135799081828364) (lf 8255152219) (lf 8255152219)) (node (lf 17114833147) (lf 1153006175592693786) (lf 17114833147) (lf 17114833147))) (node (node (lf 32437673631771) (lf 138551552737404) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 1117024659587399710) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313297) (lf 990888681219186736) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926620958785) (lf 122052099489860) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 131955623821396) (lf 1597507) (lf 1597507)) (node (lf 1621361843396739112) (lf 1112518865097424988) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1008911879311720512) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685304900) (lf 135798813253640) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1859763) (lf 792710504929165324) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 466995) (lf 837764099160358940) (lf 466995) (lf 466995)) (node (lf 68725718605909) (lf 1071955127001006092) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553884) (lf 90164651655204) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 12953428125) (lf 7822203205952626606120) (lf 12953428125) (lf 12953428125)) (node (lf 15772475619) (lf 120958292295748) (lf 15772475619) (lf 15772475619)) (node (lf 141304224686305) (lf 1153051255569743940) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 131956831780966) (lf 1646665) (lf 1646665)) (node (lf 200118431989860) (lf 8190984947447971807240) (lf 200118431989860) (lf 200118431989860)) (lf 3375413))) (node (node (node (lf 9740205152083657170950) (lf 3539321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381430824) (lf 1135023663994601556) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038163) (lf 74772159815688) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 999876089399001100) (lf 16712114357) (lf 16712114357))) (node (node (lf 954848893111255172) (lf 878300893987373086) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1564839) (lf 8265042150715703230492) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 990876586591281178) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549869) (lf 1153011673150914596) (lf 16980549869) (lf 16980549869))) (node (node (lf 4228112411) (lf 900827140743299136) (lf 4228112411) (lf 4228112411)) (node (lf 8523358271) (lf 8486529186987256873000) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 120952453644339) (lf 134706081079461) (lf 134706081079461)) (node (lf 3416479) (lf 1062970465587003472) (lf 3416479) (lf 3416479))) (node (node (lf 11342766215) (lf 954848892573876252) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 792708305905909768) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 105564660170816) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449747535) (lf 1080990367828721736) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 1071931485487497224) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112710479126669) (lf 13087637648) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030800529) (lf 1144050654458658936) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101141145) (lf 1112473779751305228) (lf 15101141145) (lf 15101141145)) (node (lf 16712114361) (lf 792718201510559770) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 963864888861179934) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 1112511164757819428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881518900173848766) (lf 1062946276331094064) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1297089471254331416) (lf 963886881576763476) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362543153) (lf 1144019870012129344) (lf 4362543153) (lf 4362543153)) (node (lf 8121016421) (lf 129750358917200) (lf 8121016421) (lf 8121016421)) (lf 3408153))) (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686309) (lf 864790094165835828) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 1135039062526099552) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 8781343810401557757964) (lf 1007699) (lf 1007699))) (node (node (lf 113261375897734) (lf 878288798956634136) (lf 113261375897734) (lf 113261375897734)) (node (lf 1466515) (lf 6641539521041959993372) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 135799081926668) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 1071941381092147226) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404368998033204142098) (lf 900827139535339566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953542837) (lf 900814494748966952) (lf 12953542837) (lf 12953542837)) (node (lf 15101321437) (lf 1153018270220443696) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002353) (lf 120952453726276) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773348927599102173218) (lf 131956428505155) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1728707) (lf 1008923975818674262) (lf 1728707) (lf 1728707)) (node (lf 893035) (lf 1153042459476590643) (lf 893035) (lf 893035)) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 7449600047) (lf 1116998270368809024) (lf 7449600047) (lf 7449600047)) (node (lf 14832804051) (lf 16576544819) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 8707655913298387664908) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957907) (lf 878307490923020316) (lf 12147957907) (lf 12147957907)) (node (lf 417831) (lf 1026915283510263836) (lf 417831) (lf 417831)) (node (lf 53332555767837) (lf 1152998479011700748) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 1071946878650187812) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361933) (lf 1135014320561684532) (lf 6241361933) (lf 6241361933)) (node (lf 16980025517) (lf 9297942731852075089960) (lf 16980025517) (lf 16980025517)) (node (lf 7315693667) (lf 129749620391987) (lf 7315693667) (lf 7315693667)) (node (lf 141303956119745) (lf 130849266335814) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 6641602578041397330052) (lf 139654084452478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 139654084264062) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091627) (lf 693629113969360904) (lf 139104396091627) (lf 139104396091627)) (lf 3522869))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381430824) (lf 1144031962760986710) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101255893) (lf 990866690986631176) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 990868890010124300) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519273092) (lf 1008913529518686238) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023591) (lf 9298059818845317169180) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 1062947928685772826) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 1026927930309902400) (lf 10671579287) (lf 10671579287)) (node (lf 4228243487) (lf 9150620980841263448104) (lf 4228243487) (lf 4228243487)) (node (lf 134155788370084) (lf 135804584968262) (lf 134155788370084) (lf 134155788370084)) (node (lf 3383707) (lf 1071978764487606352) (lf 3383707) (lf 3383707))) (node (node (lf 11745419399) (lf 94568604368926) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 1135039060378615872) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 9445525674049088651272) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227973)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 123156846215264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040845519) (lf 1144046260170244168) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 8781641045777941495816) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918828891648401540) (lf 107215269789760) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855234388183685070992) (lf 9150296712871999160344) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1008923978503880856) (lf 1112479277309526028) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523849851) (lf 84667093516314) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 107214867365946) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 1144008873956327454) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1153019921904435236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841377) (lf 8707854091473201627184) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1335331) (lf 131955624009812) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 1035937877001551944) (lf 12953575601) (lf 12953575601)) (node (lf 8121016361) (lf 130849870561360) (lf 8121016361) (lf 8121016361)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 15906250925) (lf 1144013271063314484) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 738667309400621068) (lf 2007267) (lf 2007267))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 97316510998665) (lf 97316510998665)) (node (lf 1387172460461703204) (lf 7379454319987958022172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16846135515) (lf 1112510063635562508) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 8781641055673546145818) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421711769747) (lf 1116999921649516590) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550840493) (lf 1026915284315570216) (lf 12550840493) (lf 12550840493)) (node (lf 140752589668572) (lf 4698177587) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358969569) (lf 140746078945348) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10773348927599102173188) (lf 1144037463741677664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953868501719538221060) (lf 1026943871886327904) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1007723) (lf 1153052358504087662) (lf 1007723) (lf 1007723)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3506547) (lf 10134560903) (lf 10134560903)) (node (lf 12819243183) (lf 1008916277358231624) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 1112466082901360648) (lf 16443482325) (lf 16443482325)) (node (lf 8389566549) (lf 76971183210508) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537345157) (lf 1026927927893983260) (lf 10537345157) (lf 10537345157)) (node (lf 1515699) (lf 1144008873822109724) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 806241100657721370) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599005) (lf 999889283538534436) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361549) (lf 954870335869190202) (lf 10537361549) (lf 10537361549)) (node (lf 1135012671697354924) (lf 8486403086197690269736) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 7852630117) (lf 130849266237491) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171569856) (lf 1071977664975962182) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8412526040113556504708) (lf 810731505474502680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 9150422825756193669166) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 8707556831907562078216) (lf 132507057823917) (lf 132507057823917)) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524493969) (lf 1135030261064368224) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950551) (lf 999873890375589896) (lf 16711950551) (lf 16711950551)) (node (lf 1040503) (lf 1152998479011381260) (lf 1040503) (lf 1040503))) (node (node (lf 5838659603) (lf 1116999920575774750) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 1080981568782778396) (lf 4362543157) (lf 4362543157)) (node (lf 52232909938719) (lf 1153006175592538138) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 990888681219326000) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966841503) (lf 1135014321366990912) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 864790096044884020) (lf 12953575599) (lf 12953575599)) (node (lf 7449927779) (lf 130853897093190) (lf 7449927779) (lf 7449927779)) (node (lf 3227913) (lf 1153052355081388112) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 1026907586123563038) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 9298113886230101524552) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 1062924286098440200) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 136350985748600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513262256791076936) (lf 1080987070099095636) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419347121) (lf 6051225687487578062860) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11745353873) (lf 123158389719136) (lf 11745353873) (lf 11745353873)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 1117015867118911640) (lf 1112485874379390988) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833451) (lf 1153006175592677402) (lf 8523833451) (lf 8523833451))) (node (node (lf 1253513) (lf 125357413204068) (lf 1253513) (lf 1253513)) (node (lf 1531963) (lf 8486511167091189219358) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 135801497763888) (lf 6510338141) (lf 6510338141)) (node (lf 70927023611969) (lf 9445732861622180626480) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 17248559289) (lf 1144024268058640456) (lf 17248559289) (lf 17248559289)) (node (lf 6778593321) (lf 140754065293392) (lf 6778593321) (lf 6778593321)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1035930178541109306) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672045637) (lf 1117024664419237990) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 8707601870102859120652) (lf 2056419) (lf 2056419))) (node (node (lf 10109185075051814371347) (lf 1026927927625547800) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1482917) (lf 9150341751067296202780) (lf 1482917) (lf 1482917)) (node (lf 14967070875) (lf 1062947927746248716) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 792723699739787300) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 981871590655615122) (lf 900827139937992756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980074653) (lf 6641611585233067819048) (lf 16980074653) (lf 16980074653)) (node (lf 7181492323) (lf 12013142084) (lf 7181492323) (lf 7181492323)) (node (lf 141304358772929) (lf 1153042459476590660) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229436579) (lf 1135032463510175844) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883271) (lf 1144037462198173792) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943843) (lf 630578719186059272) (lf 16040943843) (lf 16040943843)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 1135017066924834888) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 98415418048520) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852433461) (lf 1071933684510654476) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295441541) (lf 1135014318951071772) (lf 14295441541) (lf 14295441541)) (node (lf 2023609) (lf 1080966175619760156) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 98416626024474) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 990882084149657636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832345229) (lf 131954483085370) (lf 14832345229) (lf 14832345229)) (node (lf 1135012671294636188) (lf 8265096200508301541416) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6778560549) (lf 140754065293380) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 1153043558988234822) (lf 3162371) (lf 3162371))) (node (node (lf 6912548903) (lf 131951597060120) (lf 6912548903) (lf 6912548903)) (node (lf 647235) (lf 8265042170506912530496) (lf 647235) (lf 647235)) (node (lf 139104127590605) (lf 8117306057544056471560) (lf 139104127590605) (lf 139104127590605)) (lf 3440955))) (node (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030849681) (lf 1117018061578109028) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868569) (lf 1062924286836965384) (lf 16711868569) (lf 16711868569)) (node (lf 2089207) (lf 9445723834631716569100) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 9298185919634883772444) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 98417297113124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 96762392526896) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6509813789) (lf 1008916280780783688) (lf 6509813789) (lf 6509813789)) (node (lf 12819325087) (lf 131953878990906) (lf 12819325087) (lf 12819325087)) (node (lf 6912794663) (lf 120952453726259) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 8781713150650979549278) (lf 3195149) (lf 3195149))) (node (node (lf 3288670245) (lf 94569275457576) (lf 3288670245) (lf 3288670245)) (node (lf 1053962173398220994) (lf 9150593976835685220424) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203907735783) (lf 990866690986786824) (lf 140203907735783) (lf 140203907735783)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 131952670801960) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 990866690986868744) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 17985404941) (lf 107212853870620) (lf 17985404941) (lf 17985404941)) (node (lf 132503030833297) (lf 136355549151352) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295834777) (lf 1153057303420731400) (lf 14295834777) (lf 14295834777)) (node (lf 8658034745) (lf 738675005847797786) (lf 8658034745) (lf 8658034745))) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 774711505487986718) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 990882084149420068) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 1153018270220599344) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6509797401) (lf 1135017070347386952) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 131954281644096) (lf 1581121) (lf 1581121)) (node (lf 135255434215590) (lf 135804584968272) (lf 135255434215590) (lf 135255434215590)) (lf 3391763))) (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 163834346553390) (lf 131953073455150) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525040) (lf 8117261023746805940236) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 113260302041222) (lf 138551552508028) (lf 113260302041222) (lf 113260302041222)) (node (lf 1482931) (lf 1117024659184746520) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 98415686500364) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 990876586591518746) (lf 16980599019) (lf 16980599019))) (node (node (lf 50031738724379) (lf 139651064365182) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845889723) (lf 1135039058096914462) (lf 16845889723) (lf 16845889723)) (node (lf 6510321745) (lf 990890336124108848) (lf 6510321745) (lf 6510321745)) (node (lf 14167680482238152835136) (lf 129749620408388) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 55528088969251) (lf 1135024766928781398) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 1117009267364134996) (lf 565315) (lf 565315)) (node (lf 1621361843262521384) (lf 1071977664975962163) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3227941))) (node (node (node (lf 1351813) (lf 3211631) (lf 1351813) (lf 1351813)) (node (lf 4228259887) (lf 1026926277821235264) (lf 4228259887) (lf 4228259887)) (node (lf 1531287651155091524) (lf 135800021213210) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9224480056518695862450) (lf 792710505600253964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 14161207443) (lf 14161207443)) (node (lf 516153) (lf 900814493943660572) (lf 516153) (lf 516153)) (node (lf 51133398294557) (lf 1071933685114978316) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020088513050675347548) (lf 90165322743844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1946378253) (lf 1035935128759353396) (lf 1946378253) (lf 1946378253)) (node (lf 16980123821) (lf 8412499016312405999656) (lf 16980123821) (lf 16980123821)) (node (lf 15504007331) (lf 120954265763908) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 120952453726278) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 125905424130181) (lf 1144040762276560998) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 1117019162968784998) (lf 44535120453701) (lf 44535120453701)) (node (lf 200119438647402) (lf 8707493781512778776584) (lf 200119438647402) (lf 200119438647402)) (lf 3391797))) (node (node (node (lf 9740205152083657170948) (lf 3187075) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369129474381430824) (lf 1008923973939626070) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134423) (lf 98415418146824) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 1062926485121712140) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519273106) (lf 878307491057238046) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564823) (lf 8412616103305648078876) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 990890334647713818) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549853) (lf 8191345250811324891172) (lf 16980549853) (lf 16980549853))) (node (node (lf 6375596059) (lf 954870336271843392) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 1080989266169593896) (lf 4228341807) (lf 4228341807)) (node (lf 134156258156770) (lf 120958292295750) (lf 134156258156770) (lf 134156258156770)) (node (lf 3514795) (lf 1071977664975962192) (lf 3514795) (lf 3514795))) (node (node (lf 15503532199) (lf 1008892088102420508) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 9298167925027583557696) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 792708306576998408) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3375445) (lf 286727) (lf 286727)) (node (lf 97318121808009) (lf 109962706681928) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 1152996279988125704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112711552868493) (lf 107214061830190) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 1144052853481914492) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950489) (lf 738667308125552652) (lf 16711950489) (lf 16711950489)) (node (lf 17249018041) (lf 792718202181648410) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910025) (lf 1135014319756378152) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 1008900885134966814) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 1062947929356861476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9408965512754617893054) (lf 1071953475720052784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1297089473536049180) (lf 1008922877850550356) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575993) (lf 963880282963492936) (lf 8657575993) (lf 8657575993)) (node (lf 6913040457) (lf 135805524607056) (lf 6913040457) (lf 6913040457)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 900818891184865332) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1144046261780856928) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 9445426597056309575692) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940489) (lf 878294296514854936) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8264852999531353325596) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 990868890009886732) (lf 6107586587) (lf 6107586587)) (node (lf 17114816731) (lf 1153006175592775706) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426501156891) (lf 1008913530592428078) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953542829) (lf 954857690277511208) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490653) (lf 1153019922709741616) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 122052099571780) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10773348921001831055364) (lf 131956429316192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1859779) (lf 1026938374328189014) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 1153042462899437660) (lf 8255299691) (lf 8255299691)) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3359091) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567662002214) (lf 1135012668878323776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 135804450734131) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 8781442889593360089100) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295441555) (lf 900827138327379996) (lf 14295441555) (lf 14295441555)) (node (lf 417815) (lf 131952939335708) (lf 417815) (lf 417815)) (node (lf 68725987057693) (lf 1153057303689166860) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050875) (lf 1153011673150816292) (lf 17249050875) (lf 17249050875))) (node (node (lf 10537361549) (lf 1144021519816441908) (lf 10537361549) (lf 10537361549)) (node (lf 16980025501) (lf 9371729708147047514152) (lf 16980025501) (lf 16980025501)) (node (lf 6778806341) (lf 129754385449028) (lf 6778806341) (lf 6778806341)) (node (lf 141303419248833) (lf 140746078945350) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412526040113757855906) (lf 1135043458626453624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 1135043457082949752) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 693629114103578632) (lf 132507057873069) (lf 132507057873069)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 167130062790696) (lf 1026943870007279712) (lf 167130062790696) (lf 167130062790696)) (node (lf 14430150857) (lf 990890333439754248) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 999876089399083020) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1026927928028200990) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 9371846795140289593372) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 1071941381091909658) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 9445795905419894161444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 1035935129564659776) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 1117024660258488360) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 129754385449030) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424519) (lf 1153043558988234832) (lf 3424519) (lf 3424519))) (node (node (lf 15503581351) (lf 810734804009386014) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 1144046259633373248) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 74771488866312) (lf 1957999) (lf 1957999)) (lf 3260741)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173604) (lf 125355869470820) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1827023) (lf 9372062992111659581512) (lf 1827023) (lf 1827023)) (node (lf 141303419363565) (lf 9445723832432693313544) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828892453732493) (lf 109964250185800) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855301943827497320592) (lf 6420223625954293252120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867253227672) (lf 792710503654096908) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615723) (lf 84667764604954) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253527) (lf 107215270019136) (lf 1253527) (lf 1253527)) (node (lf 16711622825) (lf 8264925058224903012382) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 98418102403120) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 9445723854422925869104) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 131954818515016) (lf 17248559295) (lf 17248559295)) (node (lf 6912811049) (lf 135805658841168) (lf 6912811049) (lf 6912811049)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 900822189719748666) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1080990369707769956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 738667310071709708) (lf 2007219) (lf 2007219))) (node (node (lf 96766755176584) (lf 954870333587488792) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622757) (lf 7822176177757792567324) (lf 12416622757) (lf 12416622757)) (node (lf 14832853147) (lf 999897532962947084) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 9445723842328297963546) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 1135014320159031342) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840477) (lf 131952939434024) (lf 12550840477) (lf 12550840477)) (node (lf 1859683) (lf 12013060164) (lf 1859683) (lf 1859683)) (node (lf 141304358969537) (lf 999920069864292420) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940559313576148996) (lf 131956429127776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 5682227753418909384712) (lf 16040960235) (lf 16040960235)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 1026930675867746376) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 806229004821676040) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 990868890010025996) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147990681) (lf 1035935127148740636) (lf 12147990681) (lf 12147990681)) (node (lf 1564857) (lf 1080959578549895196) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 98416626008090) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 1062939679261245476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 963877535123947578) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671697354908) (lf 1080973873006575656) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315693637) (lf 130853897093188) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506746634698944) (lf 1153042459476590662) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8412526040113757855876) (lf 900803498022076440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899512329) (lf 9371846805035894243374) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091597) (lf 738665110243147784) (lf 139104396091597) (lf 139104396091597)) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030849705) (lf 1144037460319125600) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 999897532694511624) (lf 15101255833) (lf 15101255833)) (node (lf 974951) (lf 8191345237617185357836) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 1135014319085289502) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 8412724189696705167388) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 1112485875990003748) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 1062946276330995760) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 999903581552459926) (lf 1144021520621748288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 131953476337716) (lf 12953575583) (lf 12953575583)) (node (lf 6913024071) (lf 135805658841158) (lf 6913024071) (lf 6913024071)) (node (lf 3293449) (lf 8707863122861712195676) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 1116979578671136798) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794243) (lf 9371900862525073948744) (lf 1794243) (lf 1794243)) (node (lf 13503516619794991923246) (lf 1071931485487398920) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 828759099802157192) (lf 138550009004156) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 184723389923400) (lf 9150593983432754987092) (lf 184723389923400) (lf 184723389923400)) (node (lf 140753663541484) (lf 6493947545257412608012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892837521) (lf 125357412974692) (lf 13892837521) (lf 13892837521)) (node (lf 434227) (lf 1080973871932833816) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 76970377764876) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 84667764621338) (lf 8523833403) (lf 8523833403))) (node (node (lf 1515673) (lf 126456924831846) (lf 1515673) (lf 1515673)) (node (lf 4228341787) (lf 1080987066475216926) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329681) (lf 96762392371248) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889590881) (lf 8781713125362212110384) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15235063971) (lf 1026938375871692886) (lf 15235063971) (lf 15235063971)) (node (lf 17248559281) (lf 963886880033259604) (lf 17248559281) (lf 17248559281)) (node (lf 8120770601) (lf 999920069864292403) (lf 8120770601) (lf 8120770601)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 15906218125) (lf 1116994971833925690) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509879364) (lf 1135043461646352504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056403) (lf 8781388846397831544844) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 1035935126880305176) (lf 1237139) (lf 1237139)) (node (lf 16443154597) (lf 9297915703657241051164) (lf 16443154597) (lf 16443154597)) (node (lf 14698569883) (lf 1062926485860220940) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419804) (lf 8117360116132747804708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 981886983952629915) (lf 954870335466537012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953493677) (lf 6862972514117985091624) (lf 12953493677) (lf 12953493677)) (node (lf 106993846205060452603936802) (lf 7986610244) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224751857) (lf 1062971565098647620) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 99517413531813) (lf 1144039662764933220) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 1035953270164340836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846282987) (lf 630578719320277000) (lf 16846282987) (lf 16846282987)) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 1144024266179592264) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 135798813392904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 1152998479011282956) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295670937) (lf 1144021518205829148) (lf 14295670937) (lf 14295670937)) (node (lf 1564851) (lf 8265006121918684200988) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 84667764465690) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050861) (lf 999889283538616356) (lf 17249050861) (lf 17249050861))) (node (node (lf 1810589) (lf 1116999922454822970) (lf 1810589) (lf 1810589)) (node (lf 4362592315) (lf 9298113868637915480104) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 5369282611) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227907) (lf 1153051255569743942) (lf 3227907) (lf 3227907))) (node (node (lf 6912598055) (lf 1116976280136253464) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 9150485886046581620800) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 8707601867903835865096) (lf 139104127590573) (lf 139104127590573)) (lf 3522875))) (node (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390276241) (lf 1135032460087623780) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101239497) (lf 1112518859460280328) (lf 15101239497) (lf 15101239497)) (node (lf 2023655) (lf 8707863078881247084556) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 1080990364875931676) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 90165322604580) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887615) (lf 990888681219342384) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4362330137) (lf 1026930679290298440) (lf 4362330137) (lf 4362330137)) (node (lf 17114325179) (lf 1116994973712973882) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 120958292295760) (lf 61029808365639) (lf 61029808365639)) (lf 3244301)) (node (node (lf 2751766537) (lf 837761899331797032) (lf 2751766537) (lf 2751766537)) (node (lf 15906611405) (lf 9298167929425630068808) (lf 15906611405) (lf 15906611405)) (node (lf 132507192058063) (lf 999873890375745544) (lf 132507192058063) (lf 132507192058063)) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1116985076229275688) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 9298185943824139583560) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 999873890375827464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 147336437276676) (lf 107212988088350) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751733905) (lf 139654084034686) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711852185) (lf 693631311851765772) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 738675006653104154) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1035935127954047016) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 8264898036627138740254) (lf 12416622761) (lf 12416622761)) (node (lf 140202699514015) (lf 990890335318802468) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099734106302) (lf 990888681219424304) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6510092317) (lf 1144024264971190339) (lf 6510092317) (lf 6510092317)) (node (lf 4362592305) (lf 1116998272247857216) (lf 4362592305) (lf 4362592305)) (node (lf 135255904018598) (lf 129749620490291) (lf 135255904018598) (lf 135255904018598)) (lf 3522835))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 163834346553378) (lf 1116988374764159022) (lf 163834346553378) (lf 163834346553378)) (node (lf 6107603027) (lf 9298185957018279116896) (lf 6107603027) (lf 6107603027)) (node (lf 1007733) (lf 8191048000041778364428) (lf 1007733) (lf 1007733))) (node (node (lf 113261375783046) (lf 139651064135806) (lf 113261375783046) (lf 113261375783046)) (node (lf 1532083) (lf 1144046256949018648) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 135799081844748) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 999883785980477466) (lf 16980599003) (lf 16980599003))) (node (node (lf 50031738707987) (lf 878300895061114926) (lf 50031738707987) (lf 50031738707987)) (node (lf 16845856923) (lf 783720904437121064) (lf 16845856923) (lf 16845856923)) (node (lf 8657838173) (lf 999897535378866224) (lf 8657838173) (lf 8657838173)) (node (lf 14167680481138641207360) (lf 130849266253892) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 55528894308389) (lf 1026943873429831776) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 1135023665873649748) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1071977669606621276) (lf 1925227) (lf 1925227)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 1035933477075992640) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 135800692301860) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 8117360102938608271372) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 878288799225069596) (lf 14161240211) (lf 14161240211)) (node (lf 466967) (lf 954857689472204828) (lf 466967) (lf 466967)) (node (lf 68725718605853) (lf 1152998479011143692) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824900700) (lf 990882084149559332) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6241361947) (lf 131954483036212) (lf 6241361947) (lf 6241361947)) (node (lf 16980123805) (lf 8486285992607378423848) (lf 16980123805) (lf 16980123805)) (node (lf 8634112179769926238370) (lf 122057803939908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250849) (lf 122052099571782) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 125906229502117) (lf 136355549569144) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 136355549380728) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399517284) (lf 8781280757807751200776) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424565))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 167129056133160) (lf 131955757809750) (lf 167129056133160) (lf 167129056133160)) (node (lf 14967038103) (lf 74774777298952) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 1071933684510670860) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250788484) (lf 900827138461597726) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023615) (lf 1080973872201269276) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 999883785980239898) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980484317) (lf 9445723847825856102436) (lf 16980484317) (lf 16980484317))) (node (node (lf 6375858207) (lf 963877535526600768) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 9150611973642008690728) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 135804450734150) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 1153042459476590672) (lf 3547567) (lf 3547567))) (node (node (lf 11745419427) (lf 1116978479159509020) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 9371954901322555981888) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 8117360100739585015816) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 116559776448596) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 9371981927318366765128) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 8191345235418162102280) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 774704907479523460) (lf 107214464483380) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7084346957107568115856) (lf 7084252369413516525592) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711753881) (lf 806234502648332300) (lf 16711753881) (lf 16711753881)) (node (lf 1153058410315284664) (lf 8707655920994969059354) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 1144021519011135528) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 131952939352094) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1112518861339328548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2105473) (lf 1153018270220681264) (lf 2105473) (lf 2105473))) (node (node (lf 1297089473536049176) (lf 1026937276360065108) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8657575985) (lf 1008916279237279816) (lf 8657575985) (lf 8657575985)) (node (lf 6913040425) (lf 130849266335795) (lf 6913040425) (lf 6913040425)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 1035926880006225972) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 9298276029010826690656) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 6493992581253686394892) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 878300893584719896) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460663054386) (lf 1080950782456741916) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14967087323) (lf 990890333708189708) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 8191345245313766752282) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426366930962) (lf 1035935128356700206) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953542813) (lf 963864889532268584) (lf 12953542813) (lf 12953542813)) (node (lf 17248821471) (lf 1153018270221000752) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002305) (lf 129749620490308) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414891845003001860) (lf 1117015865977405536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 1117010366875762774) (lf 55531042054213) (lf 55531042054213)) (node (lf 909419) (lf 1153057309057876060) (lf 909419) (lf 909419)) (lf 3195179))) (node (node (node (lf 9666409167489918369799) (lf 3391859) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 11879702695) (lf 1144019868133081152) (lf 11879702695) (lf 11879702695)) (node (lf 1810645) (lf 135805658841139) (lf 1810645) (lf 1810645)) (node (lf 8121131061) (lf 9445525676248111906828) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147990675) (lf 963877533110681628) (lf 12147990675) (lf 12147990675)) (node (lf 516119) (lf 1116987276057837596) (lf 516119) (lf 516119)) (node (lf 68725718556701) (lf 738675004706947098) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 90165322760228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286299) (lf 878307492936286266) (lf 1286299) (lf 1286299)) (node (lf 16979959965) (lf 8265042157312772997160) (lf 16979959965) (lf 16979959965)) (node (lf 59930162520101) (lf 129750358917188) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506747171700960) (lf 999920069864292422) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8412490009117514285188) (lf 1144050657881211000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528713) (lf 1144050656337707128) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091621) (lf 693629114774667272) (lf 139104396091621) (lf 139104396091621)) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524526761) (lf 131956428898400) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 990866692798906376) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 1062926485121794060) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 8412670146501176623132) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 1071955127940530202) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023595583) (lf 96761721421872) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 14966579355) (lf 131954483134528) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 900815594529030190) (lf 8523341855) (lf 8523341855)) (node (lf 134156258156708) (lf 135805524607046) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178761) (lf 1071986461069115472) (lf 3178761) (lf 3178761))) (node (node (lf 15503515783) (lf 963857191340261406) (lf 15503515783) (lf 15503515783)) (node (lf 1695939) (lf 8265096218100487585864) (lf 1695939) (lf 1695939)) (node (lf 69826438324327) (lf 74772159954952) (lf 69826438324327) (lf 69826438324327)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 126455381098598) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1958095) (lf 9372081006510169096264) (lf 1958095) (lf 1958095)) (node (lf 132507192107185) (lf 9445795890026731372552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828892453707908) (lf 116561319952468) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497287824) (lf 1080956279746527256) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117010369560772760) (lf 806241099718197260) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615707) (lf 990876586591420442) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 109964250415176) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 1080962877219045406) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 135801497747504) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 8707863098672456384560) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 1117002670294368328) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121000009) (lf 140746078945331) (lf 8121000009) (lf 8121000009)) (lf 3326235))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 1008908580776837178) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8117306059743079727116) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 8264898035527627112476) (lf 1515701) (lf 1515701)) (node (lf 14967070931) (lf 1112511163147206668) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607261) (lf 792723698934480932) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 120409073901723) (lf 1144021519413788718) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980074677) (lf 1135001675372658728) (lf 16980074677) (lf 16980074677)) (node (lf 6913040483) (lf 16576462916) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904033) (lf 1062970465587003460) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 99517145063587) (lf 131956697751652) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 1117015864433901664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 6051162634893771505672) (lf 15906726115) (lf 15906726115)) (lf 3440943))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 131954818285640) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 806234502379896840) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564565) (lf 999876089398984716) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295474329) (lf 131954482839580) (lf 14295474329) (lf 14295474329)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 135800021352474) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 1071946878650204196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345243) (lf 1008913531397734458) (lf 14832345243) (lf 14832345243)) (node (lf 1135012671697289372) (lf 9150485872852442087464) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7315693605) (lf 135805658841156) (lf 7315693605) (lf 7315693605)) (node (lf 9482770504547611443392) (lf 1062971565098647622) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1368103) (lf 1026904287588679704) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 9371846808334429126708) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091565) (lf 738665110377365512) (lf 139104396091565) (lf 139104396091565)) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783057) (lf 1035953268285292644) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868617) (lf 1062924286098300936) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 8707854071681992327180) (lf 974935) (lf 974935))) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 1080987066340999196) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664186958) (lf 98417297096740) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985951) (lf 1071953475719954480) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080612377) (lf 954873085252239432) (lf 2080612377) (lf 2080612377)) (node (lf 17114341567) (lf 954865387127341114) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 140749501890630) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 9445732885811436437596) (lf 3326217) (lf 3326217))) (node (node (lf 3288670247) (lf 1134993977180651550) (lf 3288670247) (lf 3288670247)) (node (lf 1925315) (lf 9371909869724328706120) (lf 1925315) (lf 1925315)) (node (lf 13503584176538449985582) (lf 1152996279988027400) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 7181131823) (lf 139649520631934) (lf 7181131823) (lf 7181131823)) (node (lf 184724396580942) (lf 9298185950421209350228) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990128) (lf 693631312992616460) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11745353863) (lf 126456924602470) (lf 11745353863) (lf 11745353863)) (node (lf 483379) (lf 9371846792941266337816) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 98415686483980) (lf 6376104027) (lf 6376104027)) (node (lf 8255266875) (lf 990876586591436826) (lf 8255266875) (lf 8255266875))) (node (node (lf 12416393353) (lf 16107724972) (lf 12416393353) (lf 12416393353)) (node (lf 8254873627) (lf 9150593953745941037086) (lf 8254873627) (lf 8254873627)) (node (lf 6510338129) (lf 98418102501424) (lf 6510338129) (lf 6510338129)) (node (lf 70926889590849) (lf 5369282628) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15235080355) (lf 1035945575126450262) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 1008922876307046484) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843396968520) (lf 999920075568562268) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 1135009370343440442) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531274456545771588) (lf 1144050660901109880) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056371) (lf 9445471633052583362572) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 131954482806808) (lf 1269907) (lf 1269907)) (node (lf 2007221) (lf 783720903631814684) (lf 2007221) (lf 2007221)) (node (lf 16846119067) (lf 1112518859728715788) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619436) (lf 8191147092427720228900) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 981886983818403986) (lf 963877534721294388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953493661) (lf 7084333443002902364200) (lf 12953493661) (lf 12953493661)) (node (lf 15504023779) (lf 16576544836) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 1071978764487606340) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 95119098552453) (lf 131956831969382) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 1117018063457157220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 630578719991365640) (lf 1941613) (lf 1941613)) (lf 3309873))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 1008922874427998292) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 98415418064904) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 76971183226892) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670941) (lf 878294296917508126) (lf 14295670941) (lf 14295670941)) (node (lf 1466535) (lf 1080969474154692636) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 98416626106394) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17249050845) (lf 1062939679261327396) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 1080987067146305576) (lf 4362592303) (lf 4362592303)) (node (lf 64328208785445) (lf 12013142086) (lf 64328208785445) (lf 64328208785445)) (node (lf 3252619) (lf 1153052355081388102) (lf 3252619) (lf 3252619))) (node (node (lf 11342766243) (lf 94568470151196) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 9371846814931498893376) (lf 876623) (lf 876623)) (node (lf 130307497500845) (lf 9445471630853560107016) (lf 130307497500845) (lf 130307497500845)) (lf 3350935))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1144039659342381156) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950549) (lf 1071931485487259656) (lf 16711950549) (lf 16711950549)) (node (lf 2023639) (lf 8781650055176219508748) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1117024659453181980) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 98417297195044) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204578824415) (lf 999895880608301104) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6509813785) (lf 1035937878545055816) (lf 6509813785) (lf 6509813785)) (node (lf 12819226783) (lf 1144016571477246010) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526567) (lf 120954265763920) (lf 131407143526567) (lf 131407143526567)) (lf 3260685)) (node (node (lf 3825606697) (lf 900812294115098664) (lf 3825606697) (lf 3825606697)) (node (lf 14832738445) (lf 9371954905720602493000) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 1062924286098456584) (lf 132507192058031) (lf 132507192058031)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 97318121824393) (lf 102266125287482) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 9371972920119112007752) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 1062924286098538504) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95118293082253) (lf 107213659177000) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607913) (lf 1135043455203901560) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950537) (lf 806229005090111500) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 8117306067439661121562) (lf 17249018101) (lf 17249018101))) (node (node (lf 7895918115861830975622) (lf 131954482937896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 954857689606422558) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 1112510065246175268) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099733975230) (lf 999895880608383024) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092313) (lf 1144024269602144328) (lf 6510092313) (lf 6510092313)) (node (lf 8657575999) (lf 1135012670757371968) (lf 8657575999) (lf 8657575999)) (node (lf 1108016365720846502) (lf 129754385449040) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375385))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370914) (lf 837768496401563700) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107619411) (lf 1117024664016584800) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8707556834106585333772) (lf 958547) (lf 958547))) (node (node (lf 113261375897744) (lf 878287699444989976) (lf 113261375897744) (lf 113261375897744)) (node (lf 1466531) (lf 774706007795548188) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 98415686582284) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 1062934181703188506) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404224882845128286226) (lf 878307492130979886) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 837764099965665320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 1062947930162167856) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002361) (lf 140746078863428) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10773132748219717271556) (lf 1035951072684589152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 811075) (lf 1144030865128407124) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 1112519964609069148) (lf 7449976939) (lf 7449976939)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 131954281414720) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 16576462899) (lf 1745107) (lf 1745107)) (node (lf 8389599349) (lf 8191147079233580695564) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537345171) (lf 878300893853155356) (lf 10537345171) (lf 10537345171)) (node (lf 516147) (lf 1008900885000749084) (lf 516147) (lf 516147)) (node (lf 68725987057749) (lf 1153019920293822476) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 1062939679261229092) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237069837) (lf 1116999922052169780) (lf 51129237069837) (lf 51129237069837)) (node (lf 12148121757) (lf 9150368779262130241576) (lf 12148121757) (lf 12148121757)) (node (lf 1876069) (lf 135804584968260) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 129749620490310) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 125906229436549) (lf 138554572824700) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 138554572636284) (lf 40136939708425) (lf 40136939708425)) (node (lf 200119438647396) (lf 9445363544462503018504) (lf 200119438647396) (lf 200119438647396)) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (node (lf 167130062790702) (lf 1117010364996714582) (lf 167130062790702) (lf 167130062790702)) (node (lf 1108007568553951382) (lf 135798813491208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 1152998479011299340) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087519223940) (lf 954870333990141982) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1368215) (lf 9150485866255372320796) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 999897533902471194) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 8707863092075386617892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777399830) (lf 1008913531800387648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341883) (lf 1080990365681238056) (lf 8523341883) (lf 8523341883)) (node (lf 129757741858980) (lf 122057803939910) (lf 129757741858980) (lf 129757741858980)) (node (lf 3358983) (lf 1062971565098647632) (lf 3358983) (lf 3358983))) (node (node (lf 15503515811) (lf 1134992877669023772) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 1117024661869101120) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 8707655911099364409352) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 117659288076374) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 1117024662405972040) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 8707854069482969071624) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 918820095555379332) (lf 107214867136570) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8855301943827497320616) (lf 8264843990133075312664) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253227720) (lf 738667312688955404) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056315) (lf 9445525683944693301274) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218440) (lf 107214464712756) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 1116987276192055326) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 1071946878650048548) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841401) (lf 8191345257408394657840) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1297089473536032792) (lf 1035944475614822484) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 11806492703664705568816) (lf 1026930677746794568) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8121016393) (lf 130853897093200) (lf 8121016393) (lf 8121016393)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 11879686285) (lf 131953476108340) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 9372063005305799114848) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 738667309266403340) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 878307490654584856) (lf 11879456905) (lf 11879456905)) (node (lf 11363716797751741530148) (lf 774711505353768988) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853203) (lf 990868891822161932) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 8707854079378573721626) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404369013426501148690) (lf 131954482987054) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980123835) (lf 1008900885806055464) (lf 16980123835) (lf 16980123835)) (node (lf 17248821469) (lf 1153057306105086000) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969585) (lf 130849266335812) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10773348927598900822020) (lf 1135030264486920288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910847266882) (lf 1144031964640034902) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 876643) (lf 1071978764487606323) (lf 876643) (lf 876643)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 131403519221927) (lf 954873081829687368) (lf 131403519221927) (lf 131403519221927)) (node (lf 2007253) (lf 806221308240166920) (lf 2007253) (lf 2007253)) (node (lf 8389566565) (lf 76970512121868) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295474323) (lf 1008913529384468508) (lf 14295474323) (lf 14295474323)) (node (lf 93696104730989123072213014) (lf 1135001674567352348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 806234503587856410) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599021) (lf 990882084149575716) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345243) (lf 900827140340645946) (lf 14832345243) (lf 14832345243)) (node (lf 864793395117523100) (lf 8412616109902717845544) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 55531981545509) (lf 135805524607044) (lf 55531981545509) (lf 55531981545509)) (node (lf 9482770506747171700928) (lf 1062970465587003462) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8412526037914533249156) (lf 1144052856904466556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 1144052855360962684) (lf 5436416069) (lf 5436416069)) (node (lf 132507057823949) (lf 8117261021547782684680) (lf 132507057823949) (lf 132507057823949)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783081) (lf 1117015862554853472) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 1112510063367127048) (lf 15101255881) (lf 15101255881)) (node (lf 991351) (lf 1071933684510752780) (lf 991351) (lf 991351))) (node (node (lf 5838675991) (lf 131954482855966) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1080980469271134236) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 1112519960179884058) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 96762392510512) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579351) (lf 1116999922857476160) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 1008901985586118702) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 130849266253875) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1153051255569743952) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 1008893187614048286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 8412670170690432434248) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 990866690986770440) (lf 69826438291503) (lf 69826438291503)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 16107536528) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1513262256791076936) (lf 8412724220483030745172) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363505) (lf 9445804897225986129928) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671497351) (lf 117660831580246) (lf 10671497351) (lf 10671497351)) (node (lf 8855301943827363070096) (lf 9150395792063801491480) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867253129368) (lf 792710508217499660) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615675) (lf 1062934181703090202) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393353) (lf 123158389948512) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 9371846796239801221150) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 98418102419504) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8781650074967428808752) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 811043) (lf 1144030866671910996) (lf 811043) (lf 811043)) (node (lf 12953526449) (lf 1135017068803883080) (lf 12953526449) (lf 12953526449)) (node (lf 8120999977) (lf 140749501890640) (lf 8120999977) (lf 8120999977)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 1026922979286351930) (lf 15906218149) (lf 15906218149)) (node (lf 51132995625029) (lf 1117024664285020260) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1008913529116033048) (lf 1812127763) (lf 1812127763)) (node (lf 12416622757) (lf 8412471988117571960860) (lf 12416622757) (lf 12416622757)) (node (lf 16846151899) (lf 1062926485121556492) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558109) (lf 792723699068698660) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 837756402579759250) (lf 878307492533633076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550774941) (lf 1144008874627416104) (lf 12550774941) (lf 12550774941)) (node (lf 7181475939) (lf 5369266227) (lf 7181475939) (lf 7181475939)) (node (lf 141304358904001) (lf 1071977664975962180) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 1135030262943416416) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 6493884492663606050824) (lf 16846266603) (lf 16846266603)) (lf 3178801))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1117002668415320136) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 806241099449761800) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 1062926485121695756) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957893) (lf 1116999920441557020) (lf 12147957893) (lf 12147957893)) (node (lf 1515671) (lf 8264952078723155656732) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 84667093377050) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050869) (lf 1153011673150832676) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286285) (lf 1026927929907249210) (lf 1286285) (lf 1286285)) (node (lf 1135009372759752860) (lf 9371846801737359360040) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7852564549) (lf 140749501890628) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 1071978764487606342) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 3154452519) (lf 1035911486843437080) (lf 3154452519) (lf 3154452519)) (node (lf 1646728) (lf 1080987068354265146) (lf 1646728) (lf 1646728)) (node (lf 132507057627309) (lf 738665111048454152) (lf 132507057627309) (lf 132507057627309)) (lf 3391803))) (node (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 131956697333860) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430052505) (lf 1062947927477813256) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 8781641047976964751372) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 107213927809064) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 9150611967044938924060) (lf 8120639541) (lf 8120639541)) (node (lf 105784551419033653416149022) (lf 135800692441124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985919) (lf 1153018270220582960) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 4362330141) (lf 963880284506996808) (lf 4362330141) (lf 4362330141)) (node (lf 12819325103) (lf 1026922981165400122) (lf 12819325103) (lf 12819325103)) (node (lf 7449927719) (lf 140754065293382) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 9445795936206219739228) (lf 3178765) (lf 3178765))) (node (node (lf 26940786647049) (lf 1144001176435408926) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 1080987069293789256) (lf 1925339) (lf 1925339)) (node (lf 140203907735787) (lf 74772159971336) (lf 140203907735787) (lf 140203907735787)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 1335431) (lf 1335431)) (node (lf 163831125229602) (lf 810743600102408238) (lf 163831125229602) (lf 163831125229602)) (node (lf 184724396580936) (lf 9298276022413756923988) (lf 184724396580936) (lf 184724396580936)) (node (lf 1153054011731837104) (lf 693631313126834188) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13892968607) (lf 16107724944) (lf 13892968607) (lf 13892968607)) (node (lf 417827) (lf 1080987066072563736) (lf 417827) (lf 417827)) (node (lf 6241869907) (lf 76973800456204) (lf 6241869907) (lf 6241869907)) (node (lf 8255135803) (lf 1062934181703106586) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 136352529481848) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1080989265498505246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838175) (lf 135801497845808) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 120952453644356) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1017911383462019235) (lf 131955758227542) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231119024) (lf 1026937274816561236) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621351947657871400) (lf 1062970470351863900) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3326241))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 900825488254632000) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091538) (lf 1144052859924365436) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1859795) (lf 792710504794947596) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 1116999920173121560) (lf 1728659) (lf 1728659)) (node (lf 16443154597) (lf 810742501396086812) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 1071933684510515212) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 8707655926492527198244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 981886983952621714) (lf 1008913530995081268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980123829) (lf 7379481348182792060968) (lf 16980123829) (lf 16980123829)) (node (lf 15369789603) (lf 120952453627955) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 1071986461069115460) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905692598437) (lf 1117019164512288870) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1135032461966671972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 8117197971152999383048) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3326257))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 131955623592020) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248573974) (lf 135798813409288) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 990868890010042380) (lf 16712114389) (lf 16712114389))) (node (node (lf 810733705035399300) (lf 107213927727134) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466519) (lf 7822320292945868685340) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 135800021450778) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 1071946878650286116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 1144021520219095098) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 16576544838) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 999920069864292432) (lf 3318163) (lf 3318163))) (node (node (lf 11745435815) (lf 810733704497758236) (lf 11745435815) (lf 11745435815)) (node (lf 876611) (lf 1080987068756918336) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 792708305771692040) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440961))) (node (node (node (lf 147336437276676) (lf 3309953) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751766673) (lf 131956831551590) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239449) (lf 1071955126732570632) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 8781713105571002810380) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 963877533915988008) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1135039057962696732) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 90167940087844) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578824383) (lf 1062946276331012144) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6510092319) (lf 131954818703432) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 900825490133680192) (lf 17114325167) (lf 17114325167)) (node (lf 135255904018658) (lf 135804450734160) (lf 135255904018658) (lf 135255904018658)) (lf 3293453)) (node (node (lf 3288670217) (lf 1026913083681701928) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 8486529204579442917448) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735759) (lf 1071931485487415304) (lf 140203907735759) (lf 140203907735759)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p32635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e487ac01d014543ce35587069f9700b40ff8fb381023f2c135478f805a1e3a3d5cfb30f5543c67e58266a1df151c0e750ed809e00ec03846fb8df6096430650eb8a4a134a41fc64321920eac1fc43d987ba0f6441f47bf8fba1efa81cc529207143a6106811700e1439e0ff8fc8909b213431550e5825a003411250e3807e052c870c0bd01cd437e00f81cca1bb057c85050db806a154c3ae50d989a2435e40f8800a11b05b484648399072219440050d5847e099a3f4c43509c9018e1ee83d91f82154c41b883b10c621543d587e9044200141d9406180c60004030503f9f82154c81f4fb390c61f9241fcfc10aa620fc7d983ae902f217440b50d383be096a868c04f01560292852c6f92149433e0278039015601d2866c52f09c5432e404879f8fba1e7a864c5bb0b72190a863c15f03154316133818b047e057c05450c3a0023d242078f44a00310242038f56901b400440650c1848a099a85fc02507f142f637c860ca1770fe485cc3ab0c85145e28b84d2a16f0adc07250b59f8a20da859c11705d942c60ff8dfca15f10d407247818fba1e02856c10901bd1e76422879ca1571ee413350a98f56218c3db481f90ca207a853c1ff00bd4296296850ca14712b428650a1814e427e054909d809e02ca84dc4ad0df214ac2865099809e02ac051509787aa107a84ac1ff04d5424e05e8c3ca12302a411f908f871a099a846c0bd097204e2845c02d010142263de8806a10f19f433c8510a10b19f433c8506a107154c2ac8ee8a1030b743208580a0ff083403b507d806215640fd8835906a0eca3c7c07f0eee1de443188650f1e1dbc094800900bd3dd62938f74a0f341e420285271e4d41ee016805e9fdf3fbc0705079880a144c1f485231e3e41de36e844d02b6138283ac6170c191b2e36586d70c853f460fc8fd0a0e70f9c838c2a9054e00a2837c1f7034d3f3e0168fcea0db1acc2e14fcf83fe3f3a3dec82d0f7940de01a9036a0d70ffc04a50698a46107a287c82d107d142e28783ef0a15419e1f883f70a1141962ff85f707f13fde33c837b1fed1c1e33c8706a0c70c4c10c50618ab23ec282fc1931f21417622684e48ffb1ff41f1505b8fce200282cc03520af020420c90558f021f74404505380be1dc642a8770a0a30ae410a504f90ca20e2826c65f0d19412e1ba8737073d41262398510a08f0b541cf431f853a048418f5045853a0c7a439c87510e5410e171839ea08340d404047e790ca1f9a81fcfd5076540f63bb807ea0773e543bb5037a06e01fa81cc44d09bd40de1d890358f021f743f75033904e218c3ff47d5823201ca3e2c85d0f891f2643a87d48f871a843e4901a8ec31d843e1901ca06303cc211845ca05f19e427d870705c6119a7f8c6771fe140b610982e1073d40ae15c81d0a05309f43115027888a190a812c6630b9a1b9a811c67706263fc2810c37f0c15407e17082d304311a3633b83130d19405633b868c9027405440947c98c2a1b9a156c29b10360ab43b2c7650f91407614d82aca03719e43508702a033216480bc86b1019217e42f810e9ff719ec7fd423d850608f280ac87510ad404e211843ea0230a943568326a01f0d0406f47df8fbe216e42e885a90bf1d8c42f500d8ba2073a7fccff910b1402e22680e6a0130a0c31150078ef221943cd47e18eca1f82802c07107ad400e33b865d1ff60b5434643098cee1984184868ca00321ac3c4484b890203923b4c769109618aa7ffcfe50f0d3ff67fc87889ff714f42c14ff990d61f0a7fbc6ad0e0d1f2e3b487cb059d3fd623e80e49fe707ac2fe85849fe3196c3464fef867a03923c5c10705d91d8e3b1878a9f0b0a947c24fed854a19e435686429fd73bcc35c8ef09fd3046403b4f858d5a3e127f3c5a90b853f9643a88129fc71a843824fe1833207ba61ec4b3027115b633d81e70a8616022b3c5670c6215b261dc2d305c2085a5f3cbe718761c4c61e4fdf817a04e27eec6690ac53f6e5c0871717713f661888218873b00fc0474395873a0e5417648358fda167c3afc75f10693f5e11c83ff008202427eac83b1fa721543f4445f8cea117a3dac3fd007e0564047424b84960b3c3da885d0f9d086e0f18584842b085416a821a9fa300cc7e7c0811f9b09947e5c77910ca1ee27e4c3cd1f513f1e27e81729f8b218c3d54fc38746154c01883b28ebb02043bd875d0fd20eca7e0c5530b813efe3be8fbd908a20827ddc3a30ab60eca7dcc3a30ab600dc1d94fb7805e07ec02f47b18ebe1ec27dac5b307f13ece41687ec9f6300dc1d183b3035e3ebe3f687a5905a1e927d6c4b50c851eb643287ac9f2300cc7c880809f5700dc0fb83c71f53011c02f4fa78b5a09141104fa5806e07e42ac81aa9f470c341cf4fa188b618ac40a8f9f90d621323f8c8630fe13e762d485c09f370b3c3e088750f953e6610580749f2f1eac431877681a30e0435080d09f2b218c3c74f93907e20b43bf4f9183563e3e3bd87a390aa1e8a7c6c5550b813e2e26386510d7d1cae211845a81a319e427f872b0e0d031e06380d100513e26208860e9f0f19ec0f182ec9f0b0dec1934f83882a02a20e1c1b7038600a22c3c1eb0b0d3e0661c858d16d53dfe2c58c0e9efb078c2c04f7b83c6160a611c6730cea308a5e8c35b06ba2f420dec2f1071d06ce0d981bd00512a5e17882fb152d) (ReplayFast.packedGroup 6 0x47de2878f9ca3d747ac001912ca3eb1f9c7e151f38942127c01883c7077a017407791f2a37b1da48de51f387620ecc1de83bf087214d47d05039895a056481c51f1a1320df486851ef882605c484c51ed8b5208828f5c3b1104320848a651e985ce096a8f3d09902be04a28f2c6ad06f61c128f1c37902794786209816d2131477e0588233012121a605688688edb1db48ecc7f11efd215602780af224221548ec51dd8a5213728edc2ab034d476608b90eca3af128482251a3823a468a85dc4ad07f614a426f84e308961114366c6cd230e42ea896c4a3236614647ca912ca3ab103c3c251c98b523f028e2c04f015e47148e451218146448405251d391f6165c4c051d184ae096417651cf8892461a8e6c7770fe21dfc3d88f7f00163e9a8e5c1192393013c057887ea38f05bc0b882eca38b028c0528117022244861be9120a29b14648a651c3829e02f409e51c188260fe28dfd0fd10e946f643386bca37701fc3bd8771232d46e63bd8fd31f8546de0dc8028a36b169c2e051b382c612a409451b18a5e137285bc11b216d46be2d68220a35b105405151ab80aa015c1764865863221928d4c16b2209469e40887d088b7108c22d843f202e20528d2c11b02260bb27f4c03b1fd1218e0a78862a33b02f48ce51a382220bb28d0c0bd233f00ec8cec44d023203828cdc461086546661fd86df08a213928cbc1fb1f910c768c4807e86370c6c18e81d2a32b0ffc11c80410129464e06f866d01c1417e0fc905e978315d45e05191881a15d41dd518f806a46362ac918b8102462681a83b2a30f16dc8c2c5b50c85460e3de8264a303007c038517fa206190c2db83f89573165455c517d8a8e0eca8bdc3e3105145e62d683e2a28710348a151779ff6182a8bac1f100bd45be1e9916ea2e716341df5171817e10ca074c0230399038e074801701c541ee84590ff20f545be01681fb228a449483d44bb8976190a8b6c043039a008c0705169a2d2439a8a9c5b3045a454a8b5cfab22d343fc845516782be459620a9098a2c70f148ae516187f61b642ef515f8066064c0428f971f4d45762ac83b2a2b73f1481e470b86f61ab43854f7f881a3dfa8acc3e507e2178a8abc23f04c945563d1877b0109454e30a85e2a2a302d4096514f894604b28a6c49d09a1452e3f791498f0201fa8a1c559078a450a8a3c7f10fc945162ac83d30765450e1d985750fca1fc41df5141807e039a89fc6f90a0d44f617680fd020200a289dc193044144e635c85c2a26f16a41f15135a24a0eca899c3e5011d44c61e383b0a25f1e1441b5117a22e0882896c81d09a144ae3c288371f8144a685a85c0a22f1ecc3fe51118eee020a886c23f015143de0cc8028a187128c095509b8a7a159283ec8470be540067ca84a3200204a2818c78310f1400600787849eff15d41df487f807a082c0384875805a01fa435c5a90f0921a612a80a690cb16a41114863817a038242ec02301bd2156103820f05d920d61d1883490a70f4c83e475d806a1d72428c4052221213e202910c80f7101403d47c38e521f0a37dc4150df5213633a903087630e8c1d843b587460ed21d7c3a3075d0ece1d183b288b319d422c445b8cea116a395c6750e551a16337868488bb19d422e46f18ce21bc2377c6710ddd0eee1d283ba877f0e941df48338b123dfa158c29b05610abe14d82ae877b0e941de41bd86b606f2418c80f218520be20990f6901f101480047e38822426a05cc7e301711f6e3f187da8f531f8c3d4478d8fc61e323e7c85d0f9d1e0e42e87828eb721743ad47dd90ba203a3d9c7dd0f651e9e3ee87a68f2b1f743ca43e390ca0f8a3d0c8650f4120664178818902320bc408482d90d621323b3c86b0ecd209e43588688faf21ac3eb404d90ea01323fdc82d10fd14ee42a853a8027215400947f990aa20ca3fac8550fe91e1643187848eb3218c3ac47f790c6209a315c8530c551f46428862a8f9f213c315453b906214ea1f1c7f907c51f363fd83e28f0b1fdc1f142cf8fa20b3a3c1c7cf059d1dae3e682ce81731e1405c47678f0602e2026c76700991d6e3b5804c80271d6c00947598eb2004a884c3a307a6154c01891169ef719ec7bd4fe38cf23f8a7f9c67b1fe5086e33d821a9f870f4c7e147038cf21c0a54bc2fd152d0c9e15283268e1719e438547058cf21c12219c3a908651c2633c87088b0719ec2c145878cf6161a2bfc67b0afd3df633d8f7c8b0319ec2c045858cf616122a2c3ab0a89067e153819e88cf19f42335081882a442231bc6372101449e39d9022984719bc6114845886a137a415c845105544963f3876ea20712c488150db8746436a891c24d1fc1448612682ec908f20b4423511f8dd617d288ec41504aa182a3bcc8650ef20202029c05100a60bb288dc41b1002446643287790105445e1d991159faa1702889c3c3006a443c20d5111805a44423bac7dd0ee9444603d910f900243f403f510d8792106a03dc3cb083501e603c801500f5442e023907a9f3f14b43aa41d3859e18ac7cf87cc8397074c00c81caa213015c12b80a4a20f0c3406f510582d20bb2881c4af0c85430e861840b081a3da23e9c2cf0fc61f4a3c8c8650f21440601180e4a1ef12e40b690f6a1ff1dbc87ec8650ef143ee0df8214a1cf00b487350f992ce25cc38a896e9043208442287eaa1ef)) (q (ReplayFast.packedGroup 6 0x48e488549d5807e024404683e507fa02940538f35008a057c79183cb00f6200440187910ee2017c001814b266a3a5a2fdc20b0ace3cb4143827d04e60a2412e8d4d1a923c8c1e48405142a17ac30b8f410a4e107c40387ff0ebe1fc44ea856f0bf60efc02280a493ab282c0f8806f13aa16842bc89d7090e28424ebca6f144a29244ed846f06ba0e2c53380ef0495275634189d70b1229ac52189d50e3a1c5c0bd8a7b14fa03444f849d787760efc5108a4513ae03bc025835d049528567918f3f043615d450a476d808e0f343b68fc89f9b3f34041534f87fa054c983534d857207229a5ce971e764d260a6908ca68f08140cc81c8a68b02ec08880e4a63316b498c53438ac2157c32153418cfe0c242d0859d03e2151c0e5533f8a2a4cf6203841ca0f3106c83c841ea4c31014930525f87d2497a99dc29d06ca1f4a99cc03110021ffc40187e70fe21dc490e83b2a66f102420e50bf897a0c9485f52b7879e4adc96c4fbb806e3eec3f687b10a1e156c0c985a91f624a6c2e282ab06321acc1ab533589460514094533380620f441d85331a1a24cbe8f892a4a65b00d41d845c987f60fdc2e484e4a657011c1df484582822112994cf9b18154c9e0a4914989a645244124fbf9f7e0212992d03b00fd4c8e36d85e0a4cb3efc0414627895a110e1fd9264887b110c313843ca64303cc395531f898e1944221531d85ee1a1298dc2e704314c6637585f0a62f149c20f5315808e0f1c02e5313804600640725101808644040e8531180d602ca987c80508314c3614592b28a6b14d40e9530b82864a4a984d23900c142fe85f813ca60f00e4047530587a21062981cff9055d4c063bd8fd3228b00dc8a252ff8086039497ec023039d4bee2029112a5f30f3c20d52f78dca1b8c2b152f582b6038a979c64b0d094bc626d86650dcd4bbe27f92ed87021c2206cc3fd24b5032e06c80cb00514bae116927ea0170a8c154900a88b713b422d52e9a0b61062973c3d100620172972c03501014b8e1e783d518b1450615182a922814b86018802f19e94b7e96392c91bd94b7636e84e0a5b743f4400841aa5b3154c96bc3cf07654b56309927ea5a70f3c18ec035063903fe07f802890a70e8c42952d187ee0fbc967c67b0cf21842966c7650c554b2e275872a969f15545a752c987a60f3478e52c7879e0f241ea8deaa56f416c20d52b3a56e4aca962c653203a1b14961c76510e14b063e48866a57f00d482083b0a57b101420d52bb8cf619e430352b98086037a3aec3a30eb94a061e89280a41b010c07180e10546483295bd2b716d6166461b52b78b3616545b152b580a601da959cb531802165c60752b19e463bcc8738df0a0eb1be483a52af828e128c0944fbf9f7e1342956c4a309a54aae24e840707c5139e3bd90fd1fa620041d88419086a144c270c4e107d2139a954c14301054a9e01a9250a54b01cc03a81df2345477e01c91de90ab05ac0b48854a5470ffc1ce52a1a0aa107294fc3c3247d4a7608b82b501bd4a6e2d48224a533011c1de5297a0b60ec294ac147252700d403f5133807244cc8685291882a02928efc3ff23bd3ff620a90d08bfb0abc7fe810e8bd30c240e445e18bc20fac2f445878bfa161a947c1df042504ee25c813a8d4b00a483881e505d91a8e35186a507f14a361b586eea517005400f81d0a5130914111528787861062915c0330aaa48aa942c69b20894a0e32884cd0d7d3f8e34886ee9817194417d901c98071ca41bf86011fc52ffe2fc870896ab41943824b5197fe2d545a88589169d2ffe60185970b222ffa601cc0b0b1a300a819c407082e40cc27a52819f8644247e983dd1006106a93fc5b30bc949f635087068a2f127428b527b895a10441fc52798066020293bcf7f000201fa93ac615082a182a939c3dd0b8149c6204841aa4df15547c8526d8a2a105a7c4c6f91f1149ae0238f7f24d348bc03d52678292443c91f52658a5e48c2931c433230d419e833850707021c128f9c047093a47ca8f1d1e31fbd4986023803107461dbc3f9880100ba0ef420c810b0a3a060c03f90370ef6116c7e986550765497e1fb85e2a4bb00fc92dc15901294966222844b230d495e0a58fdea4ab494c82a923ea4a700b4928c14900fd493e2328106a27f104489f524d828e492e25184d082471eb487e85a907c6020c0408123000a08928c2c5e90bc61a8c8c2524980261dea923d0010ffd4916400904f0b81490e0af850ca4831e143ff523f8a46106291ec5a90aaa170490787a78f4e210291dc02f232e213c91cc77510111d9e3b3876aa46f1be4285521da43a0efa913c033244d48d687e8801109d48ce0fd8f90a4631b6426e522f8fea200a916c5b30c2a095420a908122ee178a26bd0d709ad48ae2e08f93010148a60169227909e489682a8080a447213c910c801209e3e7290fc4a307c548762c68fc8a0ff045c83f521b8a56138a90bc039242d486601b87ab1f75485e055808ea42b064c7d7c0370ab23e947d783b2a4271ebc3d18fa4a07f0e8c81f52118b661832907c1930355483605d82eca0fb41f43e6520b83564826005805ea26b0f1c0189134a40f04240725205823243b2901cfaf035548067e187ed23ff143c8e4436386c6092a8bcc40d22f147f689091fb82de028a89acfab0ab644d2897c5a9225e17028fcc7d310c1) (ReplayFast.packedGroup 6 0x4f5a9e7c3e510aa00d430793cf1b45215681d829d053e21529f0d3bb19b54f7e82a9038a7bb0a7414d8297065f0cbc19f8a2690ab013c0578855014a16b411f82270f621dfc95353db82920c7242ac0af009e028c3078299189a21546755371815e0292901c037240517f617a85fca6d3406c9b853198cb24da2964c40f26314a7e202929ea4d70f549355143806e450a896c14522594a761ea92c8a4eb00ec94e516384aa49d229dc03722c50e9e1d3853a81730a8405c53a787fe4e9a9a2c03b26894d7e17b935ea68f00f49a3535b86c24d6a9aac36726a944ce0559132a50b0d9c942519b896a466a434c41510d1445688a83b2a4bb0ff492e50d787fa435a9ecc3f10bc91fa601a87af0f623f4c3bf83b5252605043f453d79a06082c9eac2b90395310e2d68224951700d41d182a1053e1d6492487e502821fa41da4a89853233346219342949b2a24526871d15154f4e6ad83cf2792106a9a5c3fb26954f0e2d693c2a7a30f147bf53cf853a0a7c2d693cd81023e5c11253cba77a336a9e4d05b07654f1e2ac93b0a78b16b43d893c2a76300d49d853c3853a0a7c11251a1829e46829e0c3cf09cd4efe37293a8a76302043bf87a527614ef61e783b320b649c29ddc3cf24e1130626085bea773127427b53b78fee13e294ac66b0ac540ee0a392952076453e150829d229d4926150829f006a49249495021a042181a0d6c1fb03594ed63bb92a6a767010c9a653b1853e0a6c01981ae908b4cb44229292a75f0e8c81b53ad8a461342849c14f21254d8e3d89362a5cf011c97353ab880a0f2c99551dd895a47729d4c4b302aa1392974c40925d2458a9d3c23b01214e960ab93069f3300f47cc53a3a73e40e241ac57510694e862ba8a7ea73f20049ced0fd25611de601a8778a65f013c01c808f22660f94997539b8aa60eca9ccd13710014e5e0648028a4db101c9365395893a134a919c1930ab248ca9c9c76910ce1afa85cc3a9217146e601891b901014e462c6932aa37b1a4c8de538f8472179a9c6c0ad14cd4e2e0a5908ca47b00bc91e5389a1ce4e1e87f8080a70b0e9424e840b0f094e0e3058609070216ec9c0c4ff0e0d48f60fd923ca6ff147420f530f89a2101c7de930ea407480c1d9537d817a04fa9bdc03f01294de624e91d4a6ef0f347bf460f809e02bc53346098c1e0fc43045375817a04da9b9c4650a114dc63848ff706ea0d529b7c6970d7d4db632b901ca6d713b499053698992404a9b3c30125e54d967f288669feb122c7fa4f8f83263e3a9b1c77f01014d8624280dea6bf1934157531d8c9a4c729aec37f0e114d6e38993598d221bc29abc65320393e3e0408f8f035d4d5634d86f0a5d7185497553538df21d3a9a8c8390b854d2e37285e4a54b2264014519d94da29dc24385891505459e1be92a48fab00ec3ea4f418dd2114c2834a7b8cba1a322fdc31105d902267968a7b22ce02246f885fb1cae3cee05587b48bf73c8c7968a7b22ce467479d85fb02da3a5c0a18d49a46a020a2fdcf2d14f6459c0448df1233a3cec0278d490bf63bcc3f18f831e8208fc844c527071a10748448266a33b29ec0448df10a3a107440090fd0102020c01581410286467474b51679e6a3cb46a480891be217ec77990390a462004403880921fa207c3c887bd0f3e459c74b92b11cae00e40a880ab1ffa023411f823504ca07e476352b18292020a8b3c0891be2128c0a284d1010610d472b803922ce051499a8189016a04240ab80e0a52300f4159820d03914a2613282f904cd496e0c98fa6a32f1b8c321515183ee09aa044c5fb0112395c016805901021dec3b892b0a1c301048cb50ad8c8643241d5927aa073148c20e408982ae0222045c3f50c21022604580890bf614bc311408b8112144c79a90390082022c4008809103e1e443cf925b22a2438415c8145266a062405a90aca2a3010404a83e90a26057c9488fdf05723a5c25184d309a21acc21a835701ce0c648a8525b846a40e286bc04121ad465e11a8094a1af08d492d4089a07208d481c80410112055c04a408ba5123cb2044d0d71e5a0fa41fe808901163cd42919197158e4a460a28fdf1d2d465e86b8f2d07fa3cd4291808b011240e40af9197251301ec79151979002202440f879f21c2051456350e19d2e4d2c24e8041057202f487180df086a0424267818d0d660e0c1ac50d7a072435c796823507fa3cd42918a10a1bf16b494450d7a07241fe0208235012140e6763802f0bf63bcc0fb8f2d1e46275602383cb13aa01ea6a6c3fd207135262fd861c97b700f483f45fb8bf63cb41e48f2294fb435c26945fb8bf6395c512c22f02ae00fc5124a6b89ca11ec2714a25815a02322fdcf2d0bf629f4141828b015e37c45128a6b21fa10244008f3f083e185c2938f4094fb3cb42fd8a7d100243f451292051be129f695e8f22944b49e45128ec694f710147914a6b9a96353c20d925510023cd487e927910ea3b1c0a0814300863a5c15c80bd096604f40e4835901ce0c940cd86e3204d299e12a929089b7136c0734a45802a0232521c2b906b12896021802d00fe050492981431e6a3a5c22682b921c1288638c8bda942b005486f49f1805e465a4edc5f310931ecc424453d8a7a15fa4ebd2250835275691c805e8bf709f4139828903e23cb42fd8df113aa395c79183cb00f6))) (q (q (ReplayFast.packedGroup 6 0x18e631c82e900ae4f5409acdaf0536343c0d781350cda02a41f78413052e1b9419c853127d62b5c56a817f155119b668781af27fe500209ac299066a0ccc14b80a9026a368c1fd84e50bce4fc433691868c734f54060429787ca0fc42f340c1853200d468781c305da03040a093c48387311462440c180aa36bc0d78169018202a41f78138835f06bc66640f5853218e43f4809f006a2a2c2a382970f5e03d41488293014207c410482030722015462082ec81eb08fc31c82971516151c14c87e9013e0a7414f80350f5e15842af80f527ba3ec42d68855044e312c8ad40f584a2093414c829b03e209bc0e082091882223451489eb05da05ec02a89d101ea070a3d7d3e31a1d0a5e5458547053218e43f4809f006a0a5c148829303e20c2c1c88c410202356c687410185320a6c10181c105da22340808c46852f027414c86390fd22a2c128824d047e057c2a3809f0f5e313414b93dd072e4f2c0b4885519ad313614d81c1041222349e58c4781fa070a3d7c0350f5e343a545c6390746497c2f086e515164fac924804522b2028a545c5e10c720cbc545829298833104626876d188d0cbe14e829b065d2a2e31c85e127ba0a643f4809f049a09449ff820919e11fa612a84150b66458c53382910526029c080830b07223e1a31ccce50c724fdc04f829d053e44142a385610abe31c41fd86e526960fc42d283f715161fa4022910d044d31c62a380350746312c03f9249063a1dfc87e80450f6220046b780a908264a746384d6f853a0a7c11f82270b5a35ba882d10519ca4fdc14e925f0bc2072c372834b066a4fac56c510599ca18e49fb809f074609c414291050ac2157c0e093f5008a49240a083590dca312e9e193eb097a312a9fad1050a8e07c414c8035015236bc1f283ed07e233ac0e185e5018a1b3c9fa9342a20b0e8c92f85e10dca4fac924804522b202a2672c0990c72025c6d793f7013e00d4672854719d605ac0b49105051e0e5c9fe93caa7e311142724c7198e231829e5c29905da31046268c4924d6311a882c29903e2082410193f505d933ae9e58cea99cb02649fb85e127e2178436d86e5013218e404b8daf27ee027c104820319e20e046724cf183e21784372910499cb05ac0b88ceb19b633c467285310a4e1bac61553f98cfa040c176510582be0a6401a8cd727ea441231cd3f7074609542d991630c723e0c022805724923fec92f915307f64faa31cc5b3082a095430683812576458c9fb934b27f20a3c1cb839b27f61c1c31c940705ce160aa03c29905da4ff60cc93b2a7f316cc9a5841504aa18341c0815f22c64fdc14c82091f0e05a466b53f7813e4ff468793f927ee151c9f1d3e31ab631840fd8cfaa7f3027c9fe8d0f27f200d404b8daf27fe17842a393cb280e0a3c1cd8da327df0fec0aa84b327dd501e9fe809f1a1e4ffc2f0854703e2356e01a93e318c21db46ad4da3806a368a9ffcd0f006a1b9436d8da39b464f129fec5b322c64fe41d1934b27fa3e0c022805724923fec92f93eaa7fb16cc9a5841527f218341c093fd051e0e6c9fd93ff0e0e1784a02c62f280718e42b453fb82be4fea9fec5b3082a4fe4306838122c6027c14281e3042e0b5c18293fd02e64ffca00c35102660d629ffc6db24f94ff62d9815f26964fee0b68cd6a7f3027c01a823f04aa026468793f70a8e1ebe2d693bd0f5d4fde01a925f0bc21b949f593c580fe4f143bf4d0f98fa48cc68753f5988231244ea8c46a7e7011492453f183960cfc1474d6f9ade011c63e53ef806a139421a93eda0820ed26d1c141278605240b68da31af236a46cd93690a62149c3758bb899af0a8414e8035278601fc3bb90fd1f2a20040938ce119b64a7c66b4c4b853205249e193eb189612ea9f5d3eb278531c6638933f18d14fae0a08fdea7cb15649de4daf85420a7401a814300fe1ddc87e8f951002049c8d9815f0152104c6d793bb1b014f0e0a4814319c106be14f829b006a15640d793c2a23f103c88f53e1878a0eca9ebc6630ad11ebe14e829f044e1ebc7e983b320c30f146ad4c45988a0f3c14f829b20c106be3d787a3035d4f3e08890ec93f728dc51389fb0612165c51d51c5806a47149e94fb1a79e35ba42ac3fb053a0a7c2f285e10b4a0fdc2a387e9044d027e42a86190c2a027c37283fb006a02bc7d8840307de0fc420985e70a8e4f4c9e791c51b2a36041e286eb063a050427184e526d211ec52d51c5806a47129e7cd8d238b213c1e193c89f6302bc027829d053e00d4052823f1f6216b49b182269f6302bc02780a5047e215430a809f0dca0fec14c8c4d1b1a0f3c9e785e70a8e47147d853cf853a0a7c2d283f7044e1ebc3d88fd30efe201c4228513083d215604f86e507f617942f083f70a8e1fa454580450dca0fec2f285a507e20a7414f80af014a08fc11347c3900243f4953409fa79e4f5c9f28615207600d442a840307e24fac04f85e70a8e4f4c1e293da813f104c057861505361b843e185ad27c2013c01d809ea7c3339466b93850ffe4f8204fc3ef07da053405e8fdf005204f404f856d066a28b450f85ef14614fae6c68d6f0292444a9f4c3b327cf416c93653e5853e02bc307885507e2178c2f2854727ba07c41058fb127c63e4467d53e3806a4ef27d8c29f0536363468783cf1f614f5e01a860f1b4635e49de85470ab2) (ReplayFast.packedGroup 6 0x25c7d85061828a134281dc0e301be10d405a912c9f6302f402083e707d200a492b819923513dd612c81711f0536be1c6851f031536a605e814d01c1368e0aa852f25b9137e29483fd095a057426f4d9b846a4eca6cad247207136360b184a909ed1f5e3eb876a9b03055c0734d79817a053495c4d6f89724df26b0d0b51f4d17ce12285f29ab70f046ad840308260f3c68d8d2101563584997413182e604c40144d6187460f147a38f450aa644bc254849d1d36054c7a14d5b87820f3c68d8d0f1a430f141e98df69a370f1472e4d0f809e02ac01c93309a070e341354cfb8966470a678c04f007a41c2535c3ef07ca29aa149c251014e0dcc14941c7838e46da074c01701d133ae15182a703a13396022917514293386027937099b701548fd4cd78946051c2694ccd9db22b5c7b14c7d87ae224a638c3e907ee1792626c0572241312e12880a68b930fec2f085c90bcd312604290350761311e20484051bfd311611886e50bc1310601a89d6822701540b784650176044c0834c3b8ab2064c9014b5584624d2a56bc193235d2b561fd917e957f05248a64aa987f6177c1fb84dc95170f949ec4a898812105a521c40d253128e62028a37808e4ce2519c619082609542d990bc94634f249bf4a2d880e28a62548784944f0b046e64a1f83964a2c4fdc28904e602924f5c49d0b5a47524efc77b0ee21ddc3f8840b2722442a42ac04727a11fa610489d08f5f128c24e8ea48f2f02bc08c90ed041e1d6e209804f015e47f2336c4a902c604aa28bc2a3054a0d5a25dc2a9054a04f21bdc0fd01ee4ae21bcc51d1ee90cbe051816922410a861e1841a83730f0c95e409f8a361062026c1b9009a08dc150829d006a02043bb8f95013e0f741f08379025a0cbc9e38ccc865f05541974379806a02040dc86e5013e0f740a0832f2782050c66d432f809a00d404090fd10021b9411b83fb0966138c289841d06f10b2e165860c8373013411b832f009a08dc0dc8379a78e33ea197d3c71a050b2e37484f8859300d48aa8fa4858302f40a682c0858f02f4160c0430572039a14fc4bd09750136160804d0a8e0a7c1638cdb0286418418e42c78dca4fba14fc547006a0b1c14f83cf006a01fc0a0854727621b941fd83b31fa6200c20f851309c612bc258814315110b1e2a386e507f600d40aa84b32752138c21a8513076a3f4c40183cf083d0b0602682c127860b1c6bc903b19b50b1e2a392d2858301342a3829b058235e49d8814919f60ae40a68abe8583151c01a92e5053f1dec7e992d6853305b4849428d8a3a4cf210bc3b100cf416c20f404d809a019c1fd86e50bce056c22685c882cf1b941fd844d2751027e14e829f006a4f32033c09f02ce35e481d92a70292336c3bf877d029a1ec43ce8fbd211a360428c849d229a134c21a86b300ce070e1f483f70bcd019e05e814d1a360a7414f807d1fbe057c0c4818b043e04244ee825f01c202cc0338aae82cf059c0dcc29d053e4a9c3bf90fd0f62200481c83dd044906be400933e82cf0a8414e803502ce33849e1807f0eee3e5409683db222635820b3c035029a42346cd81358102040628e8407254101362f086db0dca1acc0268d951af240ec953814919b61df40a68fbd211a145c6c0404d8d66027c08092a70292148c026877d07a249547de812787b6134a026d03b05960b0416482c707464a9c0a485230efa43f4924879d1f7a2004269929f093a1d6c02687970f0e059c087818882031b6c372829b1a4236a41c68b83067e2dca07ac7b310110306950807e813f06e40d780f50c2a027c14d80350182049c146821b020204d42a385cd03823ec41a88a1f145a17bc1bd8a30826b0f5c09a8379014e028414b8335251504d614e8a371472162c5194101806a027c07a8615037206bc093828d03e23104060820904060a641768055014202940af810102d20a5c3728cd6824f03040dc81af01ea185414c8035050e0e441cb832f145227ac05080a508060a5c2a3853d19d647147f0816918920bb2060c0f5013e06e40d786190c2a03041468c3b0f5e151c0e1812705aa015c09a87e8824f30ec14e829b042e049c1828a268183027c07a8615037206bc3d7854707220e5c19782970182015c05241af837203d430c8615013e09cc126825104ee06ba31cc01b004e07220d7c23f053a0a7c01a81af0a8e17343d7866d0b5a089c3d8877f00fe050452141afa7aa0a7414d89fb024f0a8414f80350746049c0d78855014506be14d83ef052e1b9419a833927d6277a093c1c31a1e0a640af8127035e4ffc0b4863905d9049e150829d006a050c99281268c730ad4a0041b981ea186430a809f006a0a2413c828b0c72151c2e685cf0f5e157c5148ceb037205341aa4321882602a20dcc0350a8e28a46758321037128a61d18daf02864fca0dcc5470cda00d40dc83d70afe27ac6d780a919d6100c1f683ef08260c948e293d316aa36546308d810aea0f1c3758c0c93d7007c9d941b98a8e00d404b8daf19d605a4a0082b303724f2c29e81ee8cdb31f46c683d505720c740a083588c7318e417293d50cd918e631c82d90cda274615981ca8cdb343c4e88daf026a19b24e8c2a1053e00d41d18855808a004c3bd80808c7318e49ea87e99a1e030402b8daf0cdb06bc33680a907de4df2336cd0f035e4ffc1aa81551b45)) (q (ReplayFast.packedGroup 6 0x342c6934d0f8946445a52fc55b2491054e1c685270319018e52f80631a1e04640a94d0f880a101c77e415394be018c0a98f3b1a1e20043ff87e71f723af475b8ebb0b524e120a9c15323fa343a740c2a905460392687c41726fe29962918f0e82a7154c02780ab007201c41fe8091037e054c20a861d14ed054e02780ab007201c41fe8091037e4c1c0a990991a4e03f444d81b280c7046420990d1047e018c02780ab007201c4209909902be478420d88010f221f9c7dc8d4d14ca3a0475d92b700064cd2532c0390156013c8968a6520e60242532c0390156013c89681bf20e2154c44d4a5f815643bc5328a5f00de343c52a84150c392996201937d21a1297e87781f1009e02ac01c807300b2106c40387bd1d1a105430e89d904d6061c1c4838d14da11ec243846f14be2a0c532936701de217a746c41b100e1ef40f8915721a1349e8f88173213132de0758d5b196d342e01c80ab009e43a40a59073073932de6858fd3100632dc9bf884f1ea932de68587ed196e07c43d28e8d1a4e44b475f8f9f806e3c6e2ac920e9d1b104c86881f1047e3a32788c6f91f3d3a368c187ec996f104c86891ef007202ac02790cf196e095c30e8f10996f01c434c91a3196e349a685ce8d0156426402780a1047e459430e840321de07c410d8d0b1dfe4e8478d4d0b9a16106a746ce8d1ef2420c769512d8156104c8f78cdb215d43be0559204a10700e40559031846a32ea7bcc03722b93a367468f789fc3086c53f4f798c3a02ac52a8f11240a086c53f8f790ace29dc2ba90829ef300e405585751ef214748ce81bf19753c4602780390156227c838841323de336c8688f110ace29dc7f081df04260c4c10d8a830b1229fa7f0c56714ee01c4501848d1e2b165c5414f11a15e01c434c8a03091a07ac541859114fd3a3601c80ab009e105484091f11fc2349c29d8ebf0d3242bc07e816f02d23c5474687b51e2206d49a284350762000c89641b5836a06ec01483e701213f867fe823f082a47c405590810072013c81884151ffa08fc8f880ab210200e40278fe10d3141de3c893349a1f00e4055804f1a1e224c8385031996e3f860f8884f1a17460c4034cbb82ae023265bc071234641c468581f9110d1a6603891a305460a9c31986410ac6073a075d0771cc603ac27b8e38822300ec08880bb01c113de427905b0a7503ae83b8e491ab603ac73f9271100e211c7318405044715d42f940eba0ee13dc12c8257047e10542f58e491cc6101465b8cbb1972013c6ad884f100e1ffc3de87f10fee1a64051822307c216bc2d892f51cf614749448fe103e242bc13480eb27220e141c68453077613d42bc90310ddd3f86731851d109e1ffc3fb803d080a32e47f082ed02224e4403b84531b1a11ac1608e269fc3398c42788010fce207c01e90ef056e045c7f08e751c4e02f407292b9086a05042685275a4ea1dac02583bea5eb013c731841504ae096405182230b6216bc1f0823f19724bd408990aea5eb32e408982ed1fc24d247134fe19c92398c42788070f7a20043f3881f196e32ec8778e750a46051426884d3086e10e43e7886d211e1af2111c84f0ffe20043f387ad080a0e8c1f182231cf64aac5148e752126389a111c23f1972088c71384a325ea39d403490af02b60ae47f042239ade0c6411152f59972128c73a90ef02b60ae417681111fc302ec95c4699847e00f465c804f0132468c03881f104c913de0278f8302be10542f590771c92398c2028cb7197601646ad884f10021ffc40487e70fe21fdc3cf92f507c216947f08e7b0a3a13dc27c845508ae1ba434c860d0c22188c2b7870d077e00041d9854b0aae1f3c3e888790ec61bbc1618385021e06327f0c04f1f06057c65c816f02e205b47138fe1215f083410282ec9fc3398c42788010fce1e4440f803d080a32e47f082ed056e045c8778e750a464cd40a284d1016a42ba97ad0771cc6213c3ff804f1f06101465c83a325ea083410291a91c4e28a48e38e7aa5eb41dc731884f009e3e0c2028d5b10021f9c3ff803d1972398c02783a30f0a3f8497a8e7b270a28a473a8e2721de4cba97accb902de05c40b682ed1c4e43bc2518e749fc31ffc3f888010fce06647f0856f077e0004923c3b30a8e491a93ac5790b1a1dac1c2826884830904121876aa1df045c15b803d02b64bd493a8435004643bc1d753c788a2190a9e2c14d0279491e15c81cea36f02648db90e9248d4f0e2a38f9ca78303dc17653b1856e4ae29c8c1110176041a9bec23f21694cf615c9344a0ef4cf428985270a3a148c83b9371a3fa213a83bce671cc2397c2569076a67b356c8fe841ea22b16a489d50b58aa616a485a800522294cc642385f2a65f46a484952d78aa600dc95b83dd22293fe67fc931ca493169c88a5247a79e05ca85ad1c9216a47b28fec839239147ee21a83aea3ef0ddc12d51b7807a013c0b78099236d43a601e804f013243a48d445f38b5a17ca6b0cd61239147562818750a38b008c0e451c385724bd28dbd0e905d946be1c68724a2ff0f441e18c5e9ab7356c8bac3cf078a357a8b1c55b23ed43d6209816d21ea04fa68dc3cf1a35418625190609ab7356c8adc3cf078a35728aac51108e61432890c2450be9443629784e0a20b08d415c815706ad3ec60a580bd008208d415c90e1011a037c1f4811b24ae) (q (ReplayFast.packedGroup 6 0xae451390e1086a0fa426884d50a261acc882835906320dbc095832702be1ab4286412d87b248040964d9b82ae0ae46cd8d6180464ae2096c3d91a9a3d846b0812d1dba07dc10a85670c3a15645b1412da7163a9c089803122fa1f943f587ef1f2a3ef43ba812c9b0310e421b8fa0825b128c0a2803f1b16361c11a81570572289c870843507ce135426886b30a4a44141ac8f6f06320e641c9812d05da02d402b90f69ac34e2c75380311ac23b740fb91450fde1dd402f800b1f5d358620984a3028a00c40ab90e107d245f43f287eb0fde3e547de8775144e10d426a84d10d66144c29291051ede0c6437c92432185289e15c81570082038c0738109004601840f88d9a87b30f643f6850f2392381a1eccde31c0e3ee4895919d000a0f646b08e0887b3375c70383d9086a435c7018a27008242d41ec8f3b057208fc21a815f1f0600746c0512b9c0e3ee46eb8c6718c6435c701912b1f623732895c4a3074616a4895519da736381a542ca47150a466e1ba870898eb03ac6ad8e6d18ea39bc0318dbd006240fa853c05d00be04240f892fe9dcf111c7734c7580c602cc0758e431b7a00c47368d5b18ea1fb43f787b10eea429c20a800b008a029411f91ec98eb018c0758dbd1f8639b2075c0631ab631d407550ad900241a2693c49d226d1b5636486d5215931d663a92811a4d44d601892b69dff058c25484f89a4f349c6f3cde71ada3bfa836c4dd08da1d32775c0bd02e53b9e05f919a9a4f31d489a8ee71dd64b5c693807b20d23b3a693cc75226a3b9c6938eeba3d620043f391451dd53b9e63a92811dcd3eae836919c9dcf44d47738c74834f48240d34eeb94723b4a773ceeb26fe3eac3f78775089a3b9a7d5ceeb24353b9e90c84ad1dce3eac7aa521ba66610d49bf8d6d09be3d5290cd207021249740ac919d0692038a903d2e700c207dc7694eeb806220043f39333086a49740ae88030ee2201c3de88010f4207fc030805f04d60424005838d01c60aac1a481a709c214bc77545458336151289ad135240231d26b6c4051ad947f60f881cea26b31d486b9134a3eb118489f5135a26a47ae834807b1e9d44d640087e7266600c489a83b2a063010481851e9895a486a63acc7523d24b5c8fe841b080a37528f4cddb09ee37f28d3c423234e404a8f0c8010fce3de28e1c5a70b8531d663a841b20d2101486b8df898eb47f463a519d87fa05642725183800a1eb47d3517d87660ec489ac547086a010411a8157057231e6073802303a131d66fe81b90ffe1fc440087e70f2237f4202917d0b5e16c48ce800100060ef48c183af084610d463c8c7521ae44d41608e0f01e6374421c81631f4144d686b8e0f266a44d28cec8010fce460c1d9517d9bfa20041d1840507c61f9c8c1917d075d460e2a38041046a055c15c81cb03a2008c0cc8fd901bd45f621a90d71c1e128c89ac2c11ba103ae0318d5b01d6314465e8c99194a00c403d913513aa20044018c9103e21f9c3b8933307664b9c21a85470212342a896c031219f101495b507f8846074a6b6c0470261349e8fa88009a170ae497f40eb80c603ac90093711b7503ae03180eb1b8638e40188e4903ee275473140eb9ab603ac73f840924e2201c4238e7f1c9217cc2ba8e6281d7010c0754131a67201ea075c0631b8602cc6ad841501d609648408415006232e409880a31cc6007c02a807b13aa0bb440081f105661f9c8be81ce826300c4098816d058239ec21a851d042d04c615c815f0062389c0988e750a4641a40a282171002202421a87910f3e4cd41bdc189016a481a098c2b9006232e40ad837b05da06d47e98803026106d60ad82b907620ecc21a85472386039c18892fc826301ec73140eb8062029400f8e6300f6275440081f10fce491a031cd5b00c603ac6548d8b0262364c8678d1e8263349c6c540eb80c6356c07581b51a4e18d417482e505d6342c01c80ab009e096c0cf913321a202841f684130261342e12d907e836b35b401c80ab206213dc68640eb80c632f49b88ca480c7356c1d1806301d6390c78480ab036a3c2c2d38d0b1d723ee43f2912d1e0e103c5148e8b269e4de4782512d9f721fb43d884131d6e4342685c1b51e16342c783907f047e103c2d380ab07461ed4782849d20fa15d477c507f815643441f2907e9a17013c05580391a3a44b4431c11900e106d67fe823f036a458c75c41b5a2ca00e4055804f10c6342c07b80fd00e206d40ab92b890c710548f880ab210200e468e804f225a468c03840eb9ab603ac431937d015643441f293a4a2c7486488a4699a15e1a62877c6e90c213f8608b93b090c7018c4318e3301d6356c7dc91630fd9218e03180eb1fc2046472e8e6b081600f41d1855310c639a424e912e90c711344318e5d1cd6102c71084a9225d3f8603180eb1ab63f848678e6ea1d30d1c0e750cfa07e00146b0503f8aa649227f0c06301d6013c6ad81191d7e39a49be8f8302be05b47108f3b8b52472481f883700063c3e7ca93349d7f11348e140eb80c6356c73680eb196f485476e40eb9e8e02ac0758f6d0c3a15d47f0920481d700e40558d87009e10548b2908123e21a64106912d215e46a47b380fd1d4e06d43da934506f63d8421a814123d5018e6ad80eb00c632da75bc23f22293a3617191e89a4f4df47fe4d0b815610547fe91652102) (ReplayFast.packedGroup 6 0xec40a085c8a32f29ac057823125ba09cc50b5117a75211ec8f54cb787da456454586630ad218d429f8cb705d91f0e3e1929e94d7472c057804f014a100c9e890db25ba07c45358c411dba064c88b4a6b815e465c02780a50826100c9e880350746183c6208a6b01021ddc3bd8fd31ef23b7c76d89eb1db129ae0ad86e514d54f662268442a7a70dcc07b81728f573db476e87ab27a5445e88b8edca3d71b948f553d39ef23b729e8c3c1232f013c05787d49f2f02147cb8ad68da31b448cb43798a460de27afc5251ebd3f6e7ed8bb498f30ae463c4dcf8292050c6e74d0582923412607cc0f181216445a94c79808631e29e7c34701c94f36104820305d931e61d983b10a8e10d463c41b5889a06d29e5c3b3076217262a384350b914ec62029286a74b1a940f482eca74314c45c6539b84624c929cac23126454e261fb84e49d5f050c757537d823235e29b8c2b92766008c08c80de80cf019c1d952098a8e07c490453678a4a335a997c6e507f6179a992c6e50b914bd61ba860c84a7093c1294fdf829a3f7a96ec0af24094b6615182a703914b5e209816d0145094e12982eca5730ecc1d88547086a010c11482b902b631e26e8c2a31ba14a5e02182b924124ecc011819b1fba039a944c229276549d643986f0a49302f485b524787360a3a921c3d3078a38023d5c7ab15ad33be11487e899db33b467782eca46f08a4147521d886a050481b521b8cf218226b0c2b91ac14866011801901cd35866b093b2a41308a49ea518b8a8e462a903c6770cf21d52820c035208200d496c5203853e04fa900d2970835409e2259026a3ff052427e50eb8286058c6d744fd8d7243aa1bdc4fd02c60dea624c03509ba138c21a8141189147ae259815509c535e615c8d78a39b416c544519d8286443a8bec40913ad45ce28c9394a0c70c6467d4fc183be418a784c15b09c106d60ad92dc82d7169c7e04063836a05ac77c8f092142018a8a8c35b03a53bae05d8eea9a170f1c885416b9a1605aa85bc043216d28a62058a2882d705ac0da806322a2381a8b1c1ff0ed945467a3912b806a4e22858c143264a13f282fc55920bd42862a983c50eb942561c6818ea0ef0eac0cd80289a171a64031416b80c61a640b54b6d8a5a48da34cc03501020c5e8ff877e83670f147a4416b836a05ac0318f471eda0f1401a91cd010105ae0da8f47062e05ac205841500c606d4027803500fa0e8c1e2918f1dba02043bf87770ef61ef43d887f11fa60ecc2ab854b1a1642847f48f951b16361c0278205041a46a4753869909fa24a45b680b5036505ae20a8063036a00d403e83c101021dfc3bb877b0f7a1ec43f88fd30766155c2a58d0b02d64282685cd891b0a08fc205928904ce09941c2858d07760efc22b8455001649d4110821f0d3a20b20b5c3c102d513f60a191b282d7018c01a81b501021dec7e983b30eee1fc47ca877f0f7a102c1d1816b1d4e050c8d98699001245cc132416b82d205ac27e46999f2a050c514821d0cd913f603181b5231e3b7495f843509d20b040b94317836a3d1c18b83c500c600d40da918f1dba02043bd8fd307664afc21a877f0ebe1ef401e8f67082a01f434c8119009e01dc0f885a104ca19fc11f8499092a13f485046998a8e00f420a8d8b1b0e013c2b7858d04d609941c6823f1ede428429686f902de05c430890af07ee2d4403b8479227d0c5e0da8f6700c6362c6c380350782463c76e80810ef63f4c99683b30d32151c21a80810efe1ef47b3807d022610546c58d87009e342c85080a3047e096412b806d04ce0bb41c1838d05660c5c3458f6e8d3300f420a804f00d6045484080a302e21a62685cd8b1b0e05c48578d0a836b0f3c0da4d6d82323afa0dac06320ee06d46b64de788123102093c5230292049a6b6d0db1bcd06d603190db00c641dc0da909524f2376c6b68ed2a12b1dfc3bd90fd0f7a1dc440092bd083e37f47699207030e45426e8c30305d906d683b81b51ba13f6622682c09ba3018c03e80b30c3a31ee1eb8a54836b41dc031807d016642041eb909513a63f644fe90b1080a00d46b69113257a31dc63d8143029220046e88e0f0fce010c0da932ea12b00d4040877f21fa1ef440092bd083e37f40c39094a22f156490151058246200287bc04f1fd1433e01a90cea0ef018c86d9076a187114c24750b5880a41f601a808120aa4be283bc063023200d483b8081231e43f4769880120d23afc7a75077806a40ee91292bc856b0ad40714fd5881e28a27d7c44f057e03927d0c2b701c53c3e11f9162825b101c0964d9ba26e1fca6adc2450b5a064c88b4c758aea09142d6907c89ab0f8c42143d9808e00c490e412da73249b2075d3990835018e6ad806301d631d41ec812d1e12135475c8fb90fda1e942ad80310fd707ec90744d5825a0f6426a8f0721ae3c143f58e8b1a3e34747d847eb82c61464020803102ae45f415c903b0fde04243ba8d9a89ab04b41ec8d4d1e0a104c9c58e8b028a13522e2c5530b891356018917d0fca1fac3f78f951f7a1dd426a45c587663f542e24cb7817600a2096c3d9025a480465b4d9b828a01740c4800920ee1e6a65bcf67196e435c7b08d8b1b0e00c47d8917d1b363a9c3f2800902c63c3a6cdc03122fa449402f805d03e204246cd4f3b87461fc48f9878489ab128c08f823502ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae72e90db1e39017e512805e81e3056c272405f811e017c1e4876c80bf05ac02f808f065e03c41248def24e2052440087ff21fa1fc493b4249881a1f0c86d80351c1e4f949388dd9222620041168141049103c60478dbf0aea148c078432f811e0f5c02f85eb1b7a290c6f68043065d15b62a391fa82d7017c047856d079205ac2ce8bbb1b7116761e483d7177636d429d80370aea156497487ed0fca144c3af87f10b3a4644226867f218505ae2b6805f177605aa124c7e718f105ae021808f07ae36e42ba85eb02d609246e1416ba07e05ac00091d9106d15b602f85eb011e36f45218ded008634841eb832fa1b615d47038249845a2e4410dc21b0a7a15b40e6405f944a49ac02f424782863a52092c3ef09c9017e02f8e51005a0924040405d805a0ae40218047221601740f8810910ba4eca02fca2524d616b41e3840d074a091c197812521b632ec2f69253009a017c3bb877b19fe16aa092c247065e0f1c09282310dca172442a432f8c1e38ca092c031078e011c19790db024a3b72197c32f1cd9091e2d6877504520f1c023862d048e494c81a8ccc848f00c41e3840d074a091c3f987e707c631e4251814d1c4118b611483c7008e39a43168ccd857200c41d983b118f2151c21a8141214e43fc94945ed874a39b46c28d890bda494a3bac031078e4ae43f7877500620f1c023805d02123afa65dc60f1db121563f988548d9b104c2568529210a1b32554c4130d9b12b41fd844d1dce477436f86cc95034aac400926c9487023c3078dd68edb34841e68dec88d3143423485108eb305b405443f187e214a423090668bdb1ddc3bd85ab8fe21e143b88fd323e515ee30c852f0db20fec55492590bbd15761fd91ea884b1b948ee42498eee1fc4123c04726ed03c65448801100e1ffc42387f12322114c20683a50b5a45e44f585f10936128c6e086e91b66104c0b6851081730ffc119803f0121017e0268047078e00dc20683a501e2494c0a487770ef60c7481b87f10fee1dc47e9855d0a9e10dc9958a4300ba017c33980b881e301346be8047078e00dc20683a50bd616b40c992bf01021dfc3bb877b0f621fc43c287590ee23f4c66687f92656290c21280f100ba0ecc12482470d3e15ec086855d03a502e679d91f30bda042c0d185ab1b021d6431585190172058c27c460f8eda183c5404125881a0e9404085ad03261dfc3bb87b10eb21e143fc8125063233ec7534a818eda0cbc2f5808f1c0e08c469083d70ab215d45c7853d17211db6047876d1bd91e5e0b68d6e865f1e5c197808f1bae0f1c86d8a251c650cbe197879694ff02f49e247d58946051427e47978f2e3b0a3b6c02f03f61db23cbca25011e37b401782071ca118b68a388548c1f011c8a1432f878a297a103c081033f1dec3b889f0815f461c997408fa396023c057860f033e3552057c08f033e34d42068cf7015e32841038d470826338411f857513b5081e0cf8d3d23be353c69a840d0a3a0f2419740af811e067c67b804f015e00cc1038d4708264b5c6708cd5047e050c7cb4207811e067c69a8cf70cf218d4316867b015e15a42ba8a75150229fc2aa86eb011218646ac408f833e183c0478d53040d1d6e3d385c0865f16a42aa9245082d081e047819f015e183c764803b040e1d6c72c42078c1e067c3cb8f3d1e5e00cc9e8922526fd023e0cf82071a66067c0278cf5015e0e94206803b20e241cc1f68ce1047e16b40c9832f193a1ed40478d410296343c669432f847e33d40198cba840f02bc01d875b0f2e067c02780af0c1e081c3ea83c110623c747278ec10066275a103c19f065e013c05782071c3a1f543cb83c11caa16b4728851d074a3c3c5444207840e4b72197c19f0f2e4b74103832f17763caa197c5ad17760cba787ca290ffd0cbe1d28ec31d2600cc0a18a292079083e8ce828c840f081c107804f015e46a419783ef1fbd32f6293841c997716b49b1913a93b716b44ed8ad697770f2420489d700024af49178f7e907315545dd4835921e069448c47f98326310a0cfd1cb033d1eae41c91b4833f00ec057819f0eb708bc65d419fa33e183c3d5875b015e013c71d819f1cfe3c3c05284131cfa39bc7dc8fd310064dfa3adc19f233e1eac96e81f10eb638cc73685531cba00dc41a475ba5ba083c0f8919f0f5632f48cb8c91191a38c43ad85750aa638dc2cf937f0ff2200a8cbd19f14bd32f696e820f033e467c3d58e39197232f43ad9196a39b0f3c1e28ecc83670f3c0d94cdb8826336a8cbd1971cf5297e01b8a5ea003322464382ec996f0eac1f383f50bca4f5c2f14bc1807a4b62136c03727c9067e8ef87ab0c1e067c670824d23964b742c2826d04e632dc7188bc11c7532de96e919f2001067e02792dd040e067c1288cb6833f1eac8ef860f0076467c05791cb25ba07c402780a1040e083c20983ed239a41c405e91a9005218d40cf51cda39a0e8c61d8e331c6238dc70c85ad14521ffc9bf4cb780760fb4838820b041e09b41398cb6a39b30ec71d519f8f56346a8cbc51d0ab200dc8e683b2a00307c461d4bbb97762cc42c88bbc9d5f05247574eb1881a4002535c1431d61136626c85e68f57472c8cb8a6b047e4f4486d860f0f553ba60ad919e8f5700d43d580810ef643f47e988011ef24eec77451178dca0fec88b45c9806a43f43f3807f0766) (ReplayFast.packedGroup 6 0x4ac43be90fd1f7a200426983db20712ca65e080b90c1e313c11b8b28989f08fc646819303f209943dc87a11f4a32725e0c2a505462f0404192790282050c1ab82371a0a20dc6674bc1817208fc15282a30efe43f43de880104ce09941c18351046e213c0fc8cf889cf00d418e80810282139a594cc9d079e20a630780b904ba2a34414815b195920a630780b904ba2a340a082dd05b60b4415382df0a464ecc0a690010946086420f8801103e20a42684a9987f61092414c4351975183e414860f13ab00e405593a68c1f20a401c89d51a9634cc2d48405009e02ac8399071260e0fb484c815102ba057c669860f1a8120a605c825d153208ec414806318b120a605c8829153208ec12e8b2900c633d2594c0b9153208ec422923d1a952a6605c882915324b845948cf90fea02e2594c82901722a640fb82d105ba02e412e882904224b8c56dc3d716512a669718c55242a3162546c2db05a20a94151834f06ae1b6c1cf49d58172211612e80629053010405c825d05ba0b4415382a3046a08640e447f583fe27520bcc17902fa05d456d4179953205e4546462d805a0f544eb439d84560e7228bc22f24b913f61e88fba8203056c080439d84162f02080c6e50a2d02e608080b90c5a023c15284fd19f60e7462c8d45193a334c256814310ea1ddc87e87f1100234cc0478c5900be101402383cb077a354c20c84530a26149c89f8d56873b0a9427e8cfb011e0e746598c4f1946017c2028cc1225a32e46918a330fea331c4018527250d0e7625f808f073a31cc6b3882919cd0e7604784bf18a631ac1fd83a3095a0e741e8884519b2050c43a903721fa10d4400841f07f6144c29384dd0db235d2422c3d1097e101493090fd0fce28e44228513250d0e76047839d18ba28cc20283c31902149c82c4c6b9ad631dc67488298786050c8df926089fb13f44148cad193a023c6278ca31a4648bc94f4829811e20a462c8d4124a643f4400808f25c641a2414c4fd011e20a463587c318b920a61e8882918ff4a9c434d0fd215920a61e882a51b3a367c3cb8ce3028621d487e8801105228cc98b8daa89fb023c0b584fd1a824a0463544fd811e0a94291886918b2351464e8d5324a61e5c0a4877d19a63ef42518cd709fa1acc6ab86170736315e37c852d0ea521a6291808f05ba0b6c16882df054a0e8c434879718ae400425185a919461014920928698af023c629d2e321b521a69408c728203289431640b98c5a0b6c16f84e9017205cc63f8101015a21a43da88299b4a017c6b1410198fe0b6c16f84e902e61474203808f18a60404627839d028612a40b1851d080e023c12a841518ba0e9462b8cd10c1a1ba427c9119105133461d285a51452444262bc615083a441463b41018952058c28e840709d218f416d8101195a315c65183a500be330412a841519a21c1c66a8615083e4e6465c4cd5874a183430485b30ade32e46cd93aa99a314bc5858231045232e491e8c8c8203050c080887498a7338c0478c53190e0b7416d82d105be33446768255082a02a466c8015079610648058801028246fa668c05f19b131fe0478a2518fe28940478cd5189e4e744008cd126fd33561d2849d080e0f2c936925510021ffc1f187f10b52348a63fc40718ba328c67b9254873b023c63f805f18b902e63168ccd073a3354936880121fa101c0478d0f1a4a31dc9588c4f015a02e2692d0fd093a023c89b8007144a02046274d0f8c5a33341ce8cd524da1ffc3f88801093a101c92a8d0f1a4a289465183a5226d349669180ad02964a8c6a54d23994632e402f93ab198215bc68bc255082a16cc30a860a9a1f18b4666839d19aa101c92a926d10021f9c1519333086a438c51b8ca299ab33541e58cf787a234ca66ac08f19a30f2462e4c57811e0f54627439d8c5a315c6688cad015a052c1ce83e9097533460478c6b192b1474203802d20ad315e04783d518d5297e1e890588c5b345c31683c31a2518b668b862d1a4a0a8c1548a5f18ae00ec64a8d2324da32ec08c8801086a037c40f8141229932562268cba94bf0a9452f8d2319f633442268cd5192a050c4284cd582b2450252fc62d1a4a101c52f462d8c5a348c66a8c571a2e10141e58a5fa4aa297c64a4cd59a2e33543168d231a261f0c0318c9507fe485a670c4b921e933563168d231a2e344c3e18157192918b6294862c999b055441b4cbb807604647404bbb8ca64dba555c7c5203918b63168a5f82ae00fc6898063148708ec835462d8c5a348c64a8d130f86345a316c62d10ab05742269140906f12cc25d47f382ba1b9411d85168c5b1fcc692851d05b60b7c64a862d07f647ac66881730286058c0ad8aaa8fe712b46a68c950c5a0fec3728d131a2e137427183a3078648723bac4ad27b118b60318d128b9302cc027803b20e105ae02f808f02d618b42e48dbb081244d4727476d82863a722e4c08f0eda10242e492811e3e0a64748814310ea43f4400929d083518b60b5805f0c5a3984727808f1b760a3440087e70ffe169c1d183d114be4ccc7ea8e31086a0b0470f462d811e18b43b6d0411bd518b69408135805a04d4790460f828a36520b5c05f011e05aa192c0bd064a4f122f6c435058117269ef92528b571b4426e459d8ed2202c220432f9eca14647b5416b9e3a34840b54251a3520bb4124c2510151)) (q (ReplayFast.packedGroup 6 0x2fa405583d91bd130fe0ab8beb9e0639345548f131e1a1f0c77b4aa99dee083c78c8d2b1a5e2aa403144198a46425a107cf03041e39342058beb01563c346f4851d0796011c20c8d111ded2fae1078e4d02ae2fa695180631ded083e786820f1bd20f2c64a420f9dee1f0c01a8f13041e468474747ab8f564cda5dcc44b23b92ebe12c8f8297530ffc11d937a8d8b077c65c46c18d8218943624b0b85460c141764b0996122ea458584f317712c265d78b0909d62c425d7c4ed09de2eba5f3cbe917ce30fc5f54d67805e07dc7d44be98dd22fa25f1c71717c5358e101912294530e945144d4f80863eba690c3cf1a41352e1d2917898e70c3c6394c6b817a478a32cc65918d5351630c93949a4b01449c84d238172361a18dc29d063534461e99338987707ec61d4b298d520fe225cc4b902da2ca2687c3d714a13416208907499f310242ba884f2662201a67bc4cf19eb02ac7eb4ced879e478497c4ce9806e0f3c2ac806699cf02b40314ce380fa02ca66cc1c501c93356303902121e533461c68fca946f0f1c51b4ccfa1d20732660c60106fe1c1200cc01f003201d25f4cbe717d230fe38b8c3e97d31c3c5f44c3f8e3a30fa65cc37d27f12f8e387871517c50ed601a914b076932ce2aa8e2e995b154c2ac8e3884e709cc9474ca38f024942192c4bd0649327636c90cc990f00447d34c77847603625e0d2b1071a43c2417c0350746128c3c2877717811b560a8882e88c314ac256913f0df2118436a906c8a734ac43bf877d0a1e3ef489c83e123fd0f6620284a3074a0f8c3ff87f1275614e41e5929910061dc43f3881f0a46051426984d10d26108c32887691016110401883d907650c8602783208a87079c2a1858298e71d1c80a4c6b85ea0aba580cb0115fa1c5457a4c5d808640aa07cc0f701f2028a525c70f149531567db91251ef104c6023840507a204c2629c0a506fa028a627c3fb0db24b525e0c14700fd2dbe1e5840524a92ca620890a49643149484a47958f2a1ecc8724b15817234e2589d2692755048e87e8081000e048a569c04f05ba0b6c678825b07da02923bac2dd05a208643ba4a8da4e220048c189d6948300147d34a23882242f2414c2dd05a208623bac2a70546010411c81c88c1f16cc1fd927a8b97084c03844cf811e018a25dc1f918a90b7e1ea8fb6858f08fc7e842a19f4e0914093d0a904c902e605c825d024e018c6a580b904ba049c0318d33246a0b7c16380b904ba049c0318cf519e20fcc15080832552050425d8cd285bf02e4150825d024e018c16f880121fa422c62c42df81720974093806325c64af469942c7854216a491542a18c1e02e412e812700c63272093c0b904ba0b6c16882a5054620a41cf812706a6056c41484cf21fa200416385cb0ee9049e51184cf21fa20043be8fbd058e0a8405c86b30dca1dd409382de944702e412e82db05a20e7c26790fd10021dfc3d887bd058e0a94151908f1b62102456b87751a221b9411b83509053133c87e8801109e1b6c16382a5054620a41a883831ae2133c3bf87bd218202e2414c4cf21fa2004150884f058e08dc6998d7119f200d49f244cf854202e412e808324f2133c0a08143199a2a3411b8cce8b9710242028d7085bf09146d242c7858e183c05c825d0b66172c30985c905be33340b684cf21fa20041468d9d20d20f3c6a245cb905202e412e82db05a2172a414c2a1099e43f44008775080a1df43ce82c70c1e02e412e8d751ac6149c1c68149218e17223bac41d2072149c6d542df85b60b7c20a85c90c1a1be40b945c9882a1dd47c144cf8542313c05c42a18c1e02e42e48cc705423304204824521110a8630780b9058e0b6c168825d0b920e7c663838d1052149c2678a230166013c7c18ca3193a057c20282a12196062a511c4150b66190416e8a41014e14c427f88378b061842414c0b904ba0b6c16885c90b970e7c15282a30dca056c1a945c9899e0b1c2e585c91052056c56948298c1e17246668c870b96133c16d82df058e02e41228cc10b66105430686f9196605cc0b1815b155917262e5860f058e02e412e8cad0a4617241228cc10b66105430686e90df232cc203849d267e1ffc3fb90dd09f11dd684e80a68b9324bc2e48a228b97183c05c86131982102412285cb195a40e440088070f5a1ef44238ad704ca17cc6468593046e20a22e5c60f0172184c6608245058e33342e5851d0eea32ca2e5c3fb106e12b42958b6f1256172c8e04837990e0b6c16f8cb302e6058c2978b12899f0b6c16882df0c1e0b1c2de80b904ba0a941518141099e12fc1fd86e5106e0d4c643839f23d232cc0b9851d02c62c54309874b198209145894b158e1a2c5458d8b23258a1d2417b8b20899f0b6c16882df0c1e0b7405c825d02822a3411b8c8d03260b1c15282a9195a148c0a29001278a04dc1f783f7093612e40af8cb3080e133c663903910021ffc3d687f71f4e13e466086e90c261832267c0b904ba2a3416d82d1054a0a8c386838d073e14c41a985d517bd0b1e30780b905ba0b6c16882df047e2ca435986e51782149c84787b90f7a207c3d6880718a632b481c83db07ba134c267913b0282051421a8c8d058e4002629c0b9047e2f0484787b921fa2ca43728c4f84ba020c93c81411a0a08dc5464bc196521b9436d86b30c1e331c6d585230292) (ReplayFast.packedGroup 6 0xcf41838e53012a0f9c08c80ad1bde3b1477881f7166207741084a6181ae0ae415e812503c20cec19e8a6914c220e641c8f3494d339d4729855b1c69132653484cd09922fea534cbf109962fb2531c74b0c4520e62aa8ec48f4f30b42648c1e857b29a415c82bd0a9b01a41428214857b069c534854d261a0c1c19f833d067607840d3854d14d20ae406b8a63165a032409292b310720af403e8329054602cc3118af90726091c3d38ab4965b2acc51dd2b30e9628ea57cc4cf01652aee50d89dd099a2832534c54d034e0cec5344a0f8d2e0c7c960936e8a9b0cfc19e81a709162aec4f08479024a078419d83290572282c5078a131436281c5068a110cea108c327829d0d2e0eb498f8ec51e6a202c2a6876895772aec08c8ce295770e6c18441a7891a0cf419f8489157627840d34aed9966395a126c2e916ce2b1412641a7834e2aec23b8489060e032419d833d07220ca419f82a315f20ba45b38aed158b05cc20989f49577069c1c8847709120cec194833f050a0a2c2858abb1ba22b145d48ae71af92aee33d8ba88a170cec19e833f1565069e244833b067a0cfc5598b2d060e01ac15e82b901ae2aec23b84890782049419d833d06520cfc0d382e1073e142c39b821517d62cca285c2e901920a8c988809507ce0fa41f58057181206746b541a786760e0c1558b6916b60dcc2858b091c1a069c7714b5b87060aac6e88c6f1a0e069e0fb81a704d52cb619f83290676122423b833d13c22cb457ccb691573283c50d8a071422303c57c8a1d10ce13ac55c4b2d867e0cf424489e108ee0cec194830705c20e7c3868a13141e286c5038a0d15f219d4211864f053a1a5c43693930fba152c21d4aed941e286c5038a1913ba283450889e90d2e1c6c941936526d52ac642d87dd1562404c10a8b2c958b2efc5cf8b77177a2ec45d586970c96404c38d86bf102221ba55dc33f024a078419d833d05722aec2448ab31d752aee03184891de63bc42aa8a5d94ba2bb2559cac515662e945db4ab3899a132c5ce49ed957627b426584c715652aee5ad8b5f09922aea607c71b0e222f3255ac29f14fd27b64f68ab4974b13245d24af99436281c50c864726dd20e633d8da11072341a51dc39f0c460b8410992b2824b046409247a787560a8c6e88053033a00a2092ca3d03c20c1c15184890572122c29787a714760cfc19e8a3d08fe049418384890652122c29482a301920ae4239852f0f4e0e4415e8ae915f20ba45a892b31afa2ffc1f383f3181d2be66e8867b16a11e9e3d38391050e3e1c41947a78f4e0e7a51ec33d067e036c2704a3b8c464aca51ac2051871019603280a883c304640f049e5807a285403a49e393c627924fbd0490a6107864fb833f06762aa40f085e106e60e4c1b885c90c41078619f833b0bc230dc0f0830701b6374457c867d07ae123a4fbc33b03c20cfc2f08391050e374461b867b13ed078619d833f0bc230dc0f08c17023235f44fbc3d716a127d61748c4c93e7101c67649ef80ae2bca4f3cdb703f638b24f0c9f713c1278e4f789f30242278c38d89e693e728f438d8a3493df27bc38d89f493cb279451d812113e52bce17082e915e5307673981431d59305e1f383f50bcd2bce35280a483c30cfc19d85e1052e077c0f080a500d22bca57cc74b073d2bce143905095db2be457684c715e530061f381dc863f0d9418f4b5989de0db49ac48d191a200a257bc8cb0051022e1f6808a957321cc9aa4ab185fe4bca531ca631562166455c4ab195ee166c55b4a69941628642ca8a1294c72ac4571483390663002530cce7011904961f2812494bb297426484cb1839297660b84cd184927de0a08a5d14c127b65ac84cd16bd13b653184ed13ee13ac4f644ed89da13bc5344d95a35a096a6c4c37302e507a61b881e91ba1361638d8afe987306640e64c378e8e0c22574c3eb27112b86279932094c729cc53184f313dd2b7e56f8ae9098e2b82607c3f9075630225b3c13d07de31325b2cb65181e163c2cd8b66986b17946389262986701ac1eb4c0988661ac43214b6b8b9a158a5b4c67906ea37425b2cc0f1872164c5b548339066361c6044b6186e602a2573cd8513892ac6558859715cd2d465a88b610b1616642ca8b6896c32d842c7859316c92d865b0859b186930066008c330b1e30da6c3c595187135f60f38d7c9b0b165c4834ba997523e0461b4d7d83da35aa52ec4cd099629725b1cb631afa2d9c2c58b529afb16342cc8c0896c72d8c6008593186535c62f28562849b015c12680a09adf015c6b549e194c2278c26389e094c3279c53084c914e12b165638acf098e2b126b5c0d7272d07760f081dc8d371a6c43982452519328e2dd83f8904b328c412486987aa21a2697c143222534b64ef831c947328e49bf4d2b8062462484545fb882a013c840807300ea314c07c85fa83bb07740144d298d521c0a688c15b264932e61fd84ad0db2189c271843502824eba64ac3a313d530fe20a8fb489af1b6427041b18a46135c91f41a7805e1ee43dd87a10ee2069a0d4c1b1000a06a25f5cbeb1d7607fc6ec4beb83f207ec6f247eb805e1faa5f4c4ff02e52ea65d48b630b122d9a5d4c5970b2230ca554c15717511e9e17082d304210f6690787a71f39083e7868ef71e062fac1078f1927163a3c5548f131a5a34a494f8801187e))) (q (q (ReplayFast.packedGroup 6 0x46406b82b9073627dc19d833d0192384c73c8ee51eca41ac79c84fd1eed0326092808d01ae0ae414589f703ba067419d833d067e069c064871b178d03260ee89f7011a046406b82b9051604943a4833f067a0cec0ce81a70a8e0e0c08482ab07de03240af80ad1b7e38d40c6802f03261e6c3d081ac8e930cec19e83e5012a1f5c73440c987223744046827505160e6c15c81dd024a19ac19d833d067e03243a48ee70fba500c38247dd85461bf486490b91afa182a3a4c39b13de10f631d846681930ae406480db0cd60a8c3a48d7d087a0fdc35585098c161c1221ec4330a124da4864860a87df30a43878c2a834f069c8358566834f39a42938bb4811b27dc0ee819d06760cf4194833f060e0a8c06b80db0192023421e839b072227843ee83ef1ba2069c5628e2313c639e23eec6791b5a35fc293853394de29c43878a72834f0a8c183833f06520cf419d819d03ba27dc06b80c9087a0e6c06d89e113ba069c6d683ef02863aca21ec33b067a046418380d7011a0ae406480db13ee07740ce8329067e0a8c4f089f907de28344ee8a1b140e28640d3864b0a664dbc43687dd156210f423b83d3141527e633e86791571069e50d81a7143127de0ee8a3c93d30eac2b447d78a4e2eca3b6c03527d9153657a8d8515f9084635890b883bb0cec183812503ba08440e0876d0a9a285a3c1cda700be35923b6c28720591a961f385e50ad513b6145839e88b32ba49a5421183ba11fc0ce833b067a0ca419f83070422277422c828b159511661b28abd155e2b045678acd073e0dd4568870f041e1a6c42b845886cb0dc413a839e849b0dc413b839e8423067419d833f04222cd45e5859b09122e5a108c19d067609341088bc506ca11cc5d64365833a0cec18381dd06522dec34b84ed0d4a0dcc1b2839e8d4b2f34587831f0fb2205c57044eda0960d961458a188423093419d8329060e08445bc8b2706ca2df4825828b140d0d9623f833f0e1e1a443b64211849a1944266833b06520c1c34b8365166613b459b870f0d4a4a0c43387c910e60842276d04b051627e21b2c697053a19bc32884cd06760bfc2768365063e1f643ed887126de1c3c2cd87d716d211cc0ea878301e612245c547d7867612245cc44ed83ba11fc19d833f060e13b43eb89f689db077419d830706ea13b41cf8b0d051627a24fbcbc916220dcc1cf828b14391f5e34b870f0edb27dc941424d88fe067419d8329067e2cac5d18b7505fe1a5c3eb8ba70e1e283c126876d0fb11f5e23f832906762dd414e819d174619bc0ee8b6908e613b40ea8b9b160e0d9418f80f30fad283e23f832906762dd40ce8ba30c8e0cfc9b789f790da1db642d84588d4b2c9c5078b0289db0dd427f8707064a3622126c1452509077612681dd0e9611fc19d833f174213345e3445985fe1224342864b0c8e166c5f8424d8e960cec19e8aca84234a149aa811f09d236220eec125057221bc29782b90192035c1cd833b060e09342a68119042222240ee424d85720e6c19d811901662fac4fc419d891606720f0caa90ad5067619f833d01b612340ce89f703c1067622c82a3067e0cec092866b0cee31cc06d80c9057211e43a4833d09c2035c194830709da0dcc6e8824d00ae026c6b5819d156a36247738643096e141c26486fd015a1a9402f8a6b1ced1a963b68e5e8a67373c6df4247848e394a276c6a508b20a8c19f833b024a19ac33b8c7301b6032415c84790e92046419e84e101ae0ca41839375146a0f941f4850914ba2984835853309da2da426481dd0521298619e833b024a0ae419f80db09c2046423c845906524dd406486a5146a0f941f4850907d629743358c732136182c584873326d1297660e8e0d1dc62aa47b98f331f760f1c7a64a35867e19ac639867706760a8c61a856693df0dd438346a585460cfc19d81250cd619dc63980db01920ae423c874901ae0c1c352486f9552159a299c53301651a961b881e90d491d261d583e7186a15aa299c66b18e619dc19d833f07360e4413a82852006374402b80a903de2a2c0ce856a88b30a8c19f8329067a0494335848d01b60ae422c424d80ae0dcc23c867707de09346c484c90826141c1f98af288b311e4639867707262b945778af515fe2b645788651053a1a5c33a84232026202c4088fe50ed221bc9b585330d862ab455a85bd1b12426c2748afb076e1162264c3750e660e7a1c9caef15ea131c57f412581b6049215ec03d1469069e38d8a10824b29a40d3812507360a1414583092565049652e833b067a035c15e809514d227bc15c80c9034e0cfc183812503c20e4c2cc89ec872701a4600821083c3132456f412586760cf406b82bd012a0fa41f281a7057204940f083070726298c1cf8749023208549594a5d867a27bc0d3833f14c227de08c8a3a87270dcc1ba839313ed28ee69092de857b29a44f781a70572078419e833f060e153415e8a5d09164c3451d42bd85720af40f08aed03c20af415c8cac94d327bc19d833d067e2aea530cae317de133460249ef834e035c15e812506760cf45308a69011a2cb472943efa6ea29fc8d483ef07e627ba596ce69023236fc1e88a5294d304645348a6105720af409281e10676339c2a68e351b7e00dc5968e4503ee2cc2596c39b1cf239a429383d100cd29a653080d70572032415e81250676) (ReplayFast.packedGroup 6 0x30543288a9d05ea40743e087c70eca3f94408887102fa11742388bfd098e4c7c31285530d85117654e8651086a26145fa84910cea108c077872b08ba404c2898537081612740ead17b09f105f63308bd505ea0a6c3188aad02fa30345fe847117ea19d406481d50b052b3607680f3153a11e45fa4ac986e20c3c3eb86310cba2b245ab8acb84de0e7a564cc070b1a30442c38c0c958b0c542458ff117fa1c7c60a4ac195922b045ea8bdd17fa034c5624ac997fa2f740c38a9c9583304c5fe8bdd0e424c745608bdc958b06145754ac198260bf432687618ec2216255ec74718212aee5ab828514b52ae653d85e0956b19746394ab1843a099a382c65f0fad1aa633a82cf1032117a30fd1ab015117fe17a93568bef3e6c9ab450585161cdc282823b0c4514161ba828b0e6e0e7c16a8505016617dc8cd825b064117de30085c88a0b14141ba828b0e6e0e7c16b8fa306820cec2fb87070a02187c55890648bef17fc2fb86fd0d5205ca282c37505161cdc7d1834106761c142828ab1804a006c06f46a9a17e187e2eb86228a0b1aa4355828b0e6e466c282861e955b19cc0ed80c89527216c98e4a7f8b2e26ca30fc3f90bae187a520c037240107ae30381eb0c1920fe2a18583075600a2224c44908a220fa18bc317010928f65208a3c905712448268496900b145424e840704aa105440284f902be02a402283bf245e49b2402c82b100929e63bf92788f6f077c3db44598dca11624f1c19123f902be11b80ae88b34d2c4f1845894eb12c42724a73857248645064a71984e30a438e8bde94df0f1495f4a6ba54249e22b2c4350ac929a66178c310e3a2f92530c71b098e2eea52ec3110626125a520ca41170e1c3c5c24a418e2e1c4c5e54a3d979e2e2438e8bcc946b1b9422c4a1da79e038250dc15721c1286650285e494270f5c48a4a0f940a08dc60b4a0d846e3172503c3c5231d1b4e36386d32171281636786e12171280620283cb247d1a4e07d84668a6f193c34985370c5527fe28a849d261d2016402926c93f3169c91549f7817e010c0ad82b90892039a4f1c3f72332473a295c52b1971278686c841693b715d412289da90f7151c8b04127824e496a437c3d11875081e019820690db15042c1485594820202417d167014520a683b86428527104430990bc8523029402a829105264f32409c4cb0d7d1f763258ae110261a123ebc30f20291f161ba90f280cb0194059437d86fa44f23dbc37d27811dd632982ae8c53108c22046258c4a18a421f410589e60db45709359103221ea07fc10501fd1dce077810e8e9303bc211845d1ffe043a35fc651203a1f1c3b2881110e210fc31486be8c8334a480d85e48c7b057495146378572039231ac6b3229115962a3876c873b103441742a58b5a10343fe4093812602e429f8d230c820b742c18d5d1a2e017c6c74093873a02e46318565017216f429f86410c6618d4117856b19fa156c0498cdd0a7e08bc42a81571af605145644093854a0aa40a88ce7027a0fa404946358a7e190431980410456158c6754565a372329a1cec08f0a7d0a9e240847b0ead069e3b88547086a429a058c7a7034e017c05880b91b1d098e016916283bb14649dc41a78162069c31b81dd05ba0b44109821900da2b4a0eec0b90162363c0d38829009e00ec69c90711aba456c2ba897c834f14fc0d380b1017207fc63182a70c39069e29f80b9016218740588d8f034e02c431b85bd0e1a0b7416d82a50546091412d8b3916762c945a285d50ba22d245a1864f0d2e162c2c486bd167e2d1c4368747091a12043e28b3d1526302c5a041a7816218f416e82db0e0a187c05c8d8f1a3a365c12d8245034e2c9411b8cfc834f02c416e82db048a496c12d8b2516963f142ea87b716921c4c13140b183ba02c41ce86150c2602e40d687751a3a365c0d38cfd1aba27c43b983ef8f7a340a1cecd23016202e463185a9221234e2058c0b90e9218d4691864105ba07742c1863305a234740588617073a40542b28cfd0aaa29d45098a7904fa16441f747a7817235723a4c1dd01721d223cdc8a50f071c5c450474984ba00e416e82d1009e02ac0f090711fae0a9c109888689fb02e465341dd89fa18d40ee80b909fa18d46918c63194e46e469c46358c2a14fe05c8d1c89fb13f430980b91b2e329c29f81ad01723344653454d8166029229fc0b91a7200d4153850b871a3eca153c0b9054e0a8c0f881f919fa00f480681c889fb09740318b148977226c21ec58911410fbe5028a010b1227fa0eec08f03b90e4e2c789b683c3133c69c41dd899e344a0d6c0b918c5069e0ff84ba833b00b44eb41258a060e04081843d0e0d03261b480ed0f9502360928119011a0ae4064886f0165032604680db13ee077419e833f07360a2c064819d034e36b40a48392834f0324046828b0722046415c89f7024a151c19d833d035a2b2c0d381e0835b036c0ee850a833b0324046827505160e4408c82b913ee07740ce81250a8e0cf419f81ad034e15340a481e19b9e00b415581431f1e3a1a0d6c67b0cf2182458081490f050326046828b07360ae406d89f703ba0674092866b067a0cfc06486350cf207846588ccb0a4a0e4c1f787a7099a306a064c33f067a0cec0ee80db156603220d3cdd1024a19ac19482a314fe2ad41f9853f1add035e0a28e2a8193)) (q (ReplayFast.packedGroup 6 0x2bae575888684ef00841f6828b04ee0292592c3ab004e006c2f48b178cba15a2588c3d7161f12340384b078b122602579c9c5137a27ee2c889068c730f9c1d583a90c7215a48c2469987ea0f9c7f890150cba177a319c2d10c6640521c8c3f507da0e4434c8d550c2a4aea34cc05f1a690e4601083ed0d320e444fd8af296032c044e04aff923e163c48d4af384620fd41f38699016228142f383ab0ad2197430a857f15a3247c48d859111ed0e4611883f507ce1a640588a050bce1854013801b15a217a40e482b3075615fc048802115e60e441e08f9905160eac2bf8aff1602164c581c8f90e3a2422580c9bf0e3a25aa57fc9c10b26242a1c8c3ab0afe0e444e08afb939616444854391875615fc0488afb13020e444b7871f0e2626b44e692ef091223c40bd88be95f7024438e839112d6164447c43918162009c010824d05160e440f7887fa34621fa579c3d714762bc647d8aef93022bb62c8897c95a302441058a7b050e29be1eb8a13947627864b089810e3a260a34ccb151431178e29285271e5113464e389c50e3a25b2228c9ab138e1c6c4e2413f93921c4c4e340d780b62302048caed01ae024409f8dc708a204c4738413f81ae490c34c820f0bc6188c06b918f016200d42688451027e278460b8ad1140a1fd46cc49e1806a462a2f1c0d7006a490c09f83f507ce27848c585e293c3035c34c820f09a211448958e148d33278434c80d7248625fa4f0c69901ae490c26884510756278430a857f12fa15d47b881311c2d27867b781311c29134606b84d115da490c86d469981ae0f5a268c0911cb6114406b8dc7078e04fc509445181ae02447338f272486114486d8f5a88a3035c79392430122399c7008d771aea04fc1fa83e7140a179c2a38d2a81af024406b8e671e4e023c107845120be3b5a228c0d70122399c79380351aee35d42288f5b141e151c040877b1fa60ecc1e78f4a88a3035c0488e670d323c9a06bcaef012202e409f83f507ce006c01284511cb6332c1e189e11cf2148c94f8801023229bc40f87e71c56035c25184d109a6133c21a86b30bce18dc2a38e3d006e0eca4f0c0251dd111460128ee915de11443e18405017236b45378d2f1d65114657784050172006c0128d5908a204645378e991dd23ce429184a315e200cc7658637086a0f244f04af1a7be01fa577c13f012239c47988d991b2e00d4047888925ca2be43bd8fd3140a305c2a393e094df006c0128119029a0c948c990b88b570c2c312413f827e02442d58e791cce2bb400d802514de39c494f8a1d1006042408c877125ce371a537c43515da04fc04885ab1cf2399c6658cc71ce2148c94f844f100242e440f83251c56035c92545ab82b60eac1d48091027e332c66386d107e60f9c82e413f8b562bb421a8a6f027d16ae576803525ca1dec3b8813f0036009450e8109262a0fcc1f383ab075216ac5788c831c2632045774af18036009408c8a1c95df1b4407845ab82322bb4972813f006a1dec3b88109262a1f0c705413f95da006c01285ab027e10d450e8119248504fe5778f5302922bb4972877d1f7a2afc7ac813f1d42128c93285231e9504fe0b6813e95df11341d583a91aea35dc36883f307ce03c22d5cf4b15da4b9495f843521fa200420f8d771aea0fcc1f383ab0752144c29185ab1ea504fe1f9813e95db11440488e5b01063c9c87e8801109e3cc2575c59111412b4e1f983ed22a911460488e5b1ab2355c1f3814902862bac79c8e9921722b4c22893a895d7024472d83f507ce0fb40a08143217e3a62574cf7b11f12b861e78f2681232b845548ce707ce006c048822f1552018c570cae11e612b962c6897c95c32b8410783e7003602b4117809095c32b8412e8aa90c452b865548ae095c702ac1eb4ae184ba018c44f8ae107ce3c9c202841b10061dc457190e11d9602ac6b38df495c7021c48e4ae1913e211479383cb015637d256fc6d109c928661fa83e70462286256cca3b18f92b4e1d583a91aae35643684ad1990638545078ddc959f198c2b14acd882612dc651485f81de0c0442f868495970b5c8214ac99fa6200c9d8413f804a04e419b813e855300c41e893e8818b0aa40629342813f101c04f4ac583d63fec3034abd896a4d0a55dc677091d2ab62929148953b43cc4c2c2e10b06408206bc0d71cf115062c185850a821c04208860c8f6f0c443db42cd89d621cc7f29359059a4b2a438c30b050e412a406c70f0d224a0a361c65d0ac50c1e499871d126101e694880231fc10066106803d00f2006418381c881ef03dc1c084ff02e63fdc67d85308883108c3b9880d08811b06323871b0d091afe0be8abd0fad18961b88aca8a6f1cfc3eb445da5860aba22dc133064d05f632f8bf30cb61a1c22d845d02fa2f7222ec66117aa116c54e82f50cbe2fcc14d865d180e196c60a817b18161f043e387651fca204422e847117fa131c38f86be88b7197c5f98537162e196c60a848b17fa131c23c8bf50c8a2b3422d45378d0e1a243308bd50cbe2fcc32285370c4a2f741b9839f203a0bcc55d46258cbe2fcc29b866117aa197460382f126d914de23c8bf50846196c60a848b17fa131c3308bd50c8a1f1c3b2881110e24c6421d8aeb0d0e1974603865b182a14dc5ee8ac50aa61b0229bc341173105f65648bd30cc22f5414d865d180e) (q (ReplayFast.packedGroup 6 0x4bba11ec0911692134404588a3010e08f2157c2831145035e45382af118e0d1c46c80d70d1a022c46289b90cbe23dc1d5848d1ef6260c2c589c081af252404588c51372195c48581a51d8a035c048848b0a4a26ba06bc8c111ee11b44d180ef0902035c2fe48f78036009450e48c58756231246cc08b07561b0c013801b0612073c4e3827d84fa2d5a468c30903a1231e1578920918b19742b542af914e022c32d86e70d4e0d3446288cb118e24641a5834d121e0d2c1a680270036196c46581d105e2195c468891d1222449c47b88351d8a0abc2d487c10b861f2441e92851f7a4ab2468c0891239232e1d58562918f196c04586e70d42229c1a68922918b178c04848a79692022c04888c9170a229c46b88c50e3e1c6446c88db0cb61a8437348c5914e235c4628309118d2316467801b004a0aac06f88a70916235a453cb8516922324048802700360084012871d0e421c5c46c88cf11b6235406886a1204a2314468817b114e12242ca88ca970b2d24464809100420fb45c28b8711ae1c8438b88cf11b623545c4cc0301a202a25c3cb4911922e141d583a90cee235405886d0970b02441f983e709c62364272871d08fa235a5bdc9c513921c3c4e34b698e2a27125afc37125e92d265a48b5f068222225afc08b16be2da45bd8281050e2df615d891f11ee165c48c4b7b96be2da45a4809111120cec1a1801b004a2284451870f114a2de606f830d20952dde27f8ff696eb006c01280df08fe039a5b4cb6906821f5c32f802500360c240734b699692222231cc3ab0c712bae575889c96bf227c5a4cb4906822d7c045862312392d9e48589830b3226e25afc28b12392d2e41a88f69693022c00d802516922d2c145828505762b9c18487d70cbe039a573cae713690aee1d580270036159c2b182bb03912d2e5a4802107da2d2c5ab8b5b073e0d945b04b5b87560b54185858315e52d5e045862296970c241878ff106ae0dbc1cf4b49811609fc01283430676006c5a49009138e037c048848b1f4627141ba870f13912d26012834304fe0cec048801b01be039c2428fa306ea2d1e5a38b4913621c3c4d74b498e2a1c6c4e74b479396273438889ac9687006c01280e48b0f0eac2c340d781ae260a5a0cb41139e1c644d74b418e3e1c4c4d84b3f8e3e1c844e544bb8976272c39089ae96770fd41f383ab0bca177c11b8b1695d3273438989ca941f024425d871d0e264bbc4e64681920e0c2c4b645098e36259a25dc71d0e3e26b2220c8bf0e3a22ba0bec6b12686283a045c50902fa11042ea808b123d0e464be8f7b11f5022e28484410baa12ec1c883ab0d02165c045891b0c7317e42bf408b8b9a1754058809115d21c5c47c8639120a2cec045862096770c2c013801b067e07441394ae98756270c7bd890c91f30eac574896a8d03173405889b30c7319ec502444182fa142425d839101220eac31c84410afe160c2fc868111f2165c4dc870f137523e617082d50122272c4e68713073e25ba34cc5990b3626da340c3ab072212ec284817d0c7211042bf85d10b0617e40488a3d05c2411a220c091137e270434186810b361c6c4be89a709120f5c23d846f117601644c78441133918e60be850909760e440488639137e2c044e089050e1e0c2c82589c28c730eac31c857e8d130eac4d98f7b120518e61d58f7b0bf22424485870f121905f6284839101220eac31c857f1ef6160c2c385f920060b541708ff1202a05f41cf897111f225a44b985990e222584243896682fb0c2400d8027039e0244344817d137224cc12f8eb5034a25220bec0910e3e1c4c4d889bb090e16640be468992161c4c48646398a1212ec31c85d5123518e618484bb0122006c01289c10d12270c38886388d1312ec4e0850907ea0f9c344896b156a179c282889c8d130c24048801b004a1c7c31ccff5134d142625d8391075626f47bd858305aa0b8434c8ae716760e7c4b644bb897618e43448b41097618e434489fb0ade0e444da89c512da0c2c59f809107ea0f9c1f685e5138e06fc38794050426272417081df0a112cfe2ed891c93f727ec4e246898d320c3c4b64639897602445a18677061218cc34c8b3f0d1218e45a289b5120e176c2c989c712fe1c7c24389aa968b16344834b4389762cec5a0c58913892cee59d89c4967f0c4c34c4b3b870602441d4867f0e2e13444da89c90bb619e43508cb7162a4d0a593c6790d4242e24a0c96f0b1225a225dcb270976250460b9023167512ee11b84ba8eeb0bc43ba4b3b923e162448c44bb8722250410a8b2716760e4c03684ba960f21c4185824d0c210e4e583839312f52c1e2c58b0696770e444a08b2707ea0f9c89385e70626084c17082730d1a197c31791270ade02441f3801b004a1884045870723ba2cec59f8a1d0916178c4d24b3f8b162cfc458848b0bc625e259fc01b004a042450e4b3d92ea162c4c64b3b8d1a197c10a801b004a01bc50e4941964e2cec2ea8b3d0b1a16442c989b9136e25ec184848112822634179865307ae11d424680591336110445c4b3d9206162c2c488fb1212120400d8025091a287259dcb271232163447b4b3987ae2cde03580e4966b16442c98980964f17442b78b2714f615bc2e88889165a2cc657f8914965b01b41eb4b2b9302260c3878986860f0c1c4934b27964a2b42581cb031215) (ReplayFast.packedGroup 6 0xeb44dc406580ca09e44e5809107060bc44f0835f0b362c0a25dc4d103b2075c5808587060d0d7e4e5809113c20eac7bd83358b1e2c02178c06504f2272c048838309a2273c31c8b010b222c0c59688a284f3019413c84db138d09e603289b9011609e44d7848713060eb423e899484f301940688983091a061c46040d19372022c1e083ad132a197c3468b6680cb024438f833500ca0bc413c8b4101a23304317868d0bed09e6178833500ca022c23e86330976121c2c3835d08e20dfc3008cc125de1c24317868f0d5a13a4245868d0a6a09e41af86a911fa263c45989890d4e2542354c3ad120626cc45c899b12ae1a9e17c81d901de0edc14e86a88a6b23ec4ba897b116225dc4a7897d05f2076432880ef0cea108c14e835b0a6912ee319808b068e12ea319c09107560ea453d865d2006122c26d813f1322241c45e89bd08e23fb432882f90ce607644cf895901de0a741ad87cb0f824074220c30912890bc619a80650122022c22082f108fa18cc353813f090e136c1ae46a781160fd41f692ef090e1a9c80184db0c151a9e353897f11f625ec2fc8ae48d4f0d1c2fc86a7075a1b46481859313651a9e59e898e8c67022c53d848706ba1424317868c86bb261c4dd83ad132d0bc6048871f01160eac5a0892b024a0d744cc86750c6629ec184868d1ef6269449f865f134e0a6c178898b03b60eb44bc848d116e03bc9944633812203445a085f78bee269426dc39109b517de48086390b1a269a26dca7b164912ee243897e888300841f680a887231744361427991d60eb447340f787560e42032c0910e3a235c07b809107061c7425d84410122136c03280910706134445082790c4101961c184d107da019226dc913070613441f6860100cb228448f8283010e019225dc0910e3a03dc0bd88f081ef024448984bb070613441c08a0f09fe2ffc3008b01060e076c1c084ff01221c745bb895b053a283c3008bd1024a2ffc61189a109b603dc048871d132619440ed829d117e0bec077876b202e404c25f853089b7035406e88bf152e251c07785f6866b050400d802509b60cd41849360866b0cd426d450987024e0226dc14101220e0c00d802501ce038418484bb02321224509433581221c7419a84ba868f26d41d68990866b11fc0c088be847b2d044b989710e22259a06bc23d12d9022e04583090116035c0a081a5803600949b080e6824318cc59340d1938e1c7c4d5408b9692022c04884db01a2134448f90091141034635380d7066a136c4ad81a5004a05041f9813d01220d1c06888f10242334c59386670a11136e26d86a701221c740d280d702822d2404584d1097618e45808589137223645ba46a7834a009406b814107e60cd409e8b49011602441d5896f0d4e13444b880890c721ae438d8b0112ce245c471838109fe1c1c317856312811a9e5a4896f09b7035c0a0801b004a244448741a596920244353896f12e61c3c4b886d1034a2d2435386d112de02444b9870f12e209f406b81410036009426d46d181222d24353896f12e61c3c48889708d4f024448986a70e2e272405888f707560ea436892f70cf626ec2c489c291ef24440d246a78122244c5a4827d01ae23dc284c14116e90cd606b81411692022c048801b004a142413e86a7066a244a353c0911692142413e80d70282022c00d802512de25cc3878971066b1a9c19a92f101cd09f613e90f88a132d2404883ab07523fb448c8949097625bc28489709293035c0a0801b004a0cd433280e69233035c0a081391f09245e4a6814107e60f9c0908e9509ca05d423f88ae82730fcc012813d16ee04e2489cae90e3a1c5c4e749119692024448883491225244638b82a30cce2c9c1a48922921f039c22681a48dcf19e435080b12171069606b81410036009407386651692022c04886e716ea1a8413e81a512cd23de1a4891e868f050400d802504fa26b433c86a1068e02c485c86650cce039a46cc3ab25291b0e1d586c2914f26ac1a3c72113890abe2cb890084fb09f44d88717135909f63908719139908f64e487191355069638a897281af035c0ad88a681af229c06b8b49034a25c41a68912834b2d240458091034a159c4b488390d7202244b641a5834a024404586b3169213444b7870f12e618e44b585911606236431141a581160eac361808b034a0c24013801b199e40a40e841a5969225b206bc8a70116024406b823d068e09f40d28229071a3faa13ec23d0122022c38e86b31692134413e8feb0506228213ec38d01210696048808b11ee0abc38f83ab118a09f44d589b5128a11c44cf81a5120e121c4bf8f7b11a123de76386b91d8923461db89bc855f3c8c35c8f1e84fb022c46280910e3e022435c8ec504fa20e44d289030116006c0109009091607ec0388dee847b024404582af047a231448e80890d723b142e3c55512310abe045802700360abc15d8cce855f009c00d823d14f6234211ec0910e3a247a06bc8a701ae08f41a6809100420fb448f87210e2e245c4918b89123908f606b88a71692022c0488b3f09a2272c044823d124223dc15781a1004e006c1a38337046a333c4a4895d0a8e4d7c1ad85c70f8220f43e48fbd071a3bc471f84d319ae475a47bc9cb075606fc7bd89b90b122c0246cc20b14dd08f611e8920918f19ac2b5465780420fb405180a50c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f20bec37502f90ca60189314859b1c4416642a5874a0a9218fc28b26210c3e1ff938e861b162c6c34307806a0eca179c71116b10bc618784c8859f015c6b142ad81262c5214ec65b0a6d032635980c885370f6c8f9428782860dea140c4af27e108f631d83f084270f344ef41d9881232f20bac3ab1ef504fe45180c9827e02440ec80c908a205d4145821282eb05d409f809103b203242288b4710e20a042fc823c850302440ec80c9168e114409f904b05aa05d443883ab0b0208f648f871b120216444d34213804e006c010802511421c6c9524175827e02440ec80c9168e114400d802505020d0419d8b788193084c244805b027e032411e88c312460d040ba88da847b04fc109823d053a412c181813988f62d0a064c13f01920a6c09c834102aa0a1c46f429b8192084c11e813f00b6022c47a829b00c605b488b8530819308f409f805b0116006c01280c911ea0dcc14d839f00c60ab418180de855b016c09f839f0616243416a81d9139a0fd41f383410bce3fec2c889c285370a2c45240c9842608f409f801b004221c4064829b06ea2b2c1a08be911bd032609f823d0192084c14e904b06060d5c2828656853b21c400d802105370a2c802423d842604fc02d8021139211bc14d866f133e0ab412e823d128a0ca419e895911aa0a7424488bd060203bc0ba88ef25de17ac5338255050a24bc48381d706c508f6109823d091222f211ec29b0426024402d89c908de267c156867901160974049813f1432191c33783ab01de17fc3e087c71fca204423d899108461cac21f84e90d6a27bc11e862f0ac626d2156c13f00b607644e4837516b60e7a14dc1d91389084e0ec8213138a084c4bf829b0b36241a14dc13f00ca25fc156829b00420fb4142862501490ab609f805b13920dd4032839f0537166c340421383b204fc02d80910756084c4388f7b139a2cac2c789c28427076410986390536242447d858f12090a6e31c8aef0c72166c2c989be850f13fc298421383b2016c04889cd1656166c48641db9136224c1d6889483b304fc38281d903b625fc09f830f00b627242648677011609740498a19004e084c462822914f64eca109c3470115076e246848103b211041558b4283b304fc02d801b004a07640ed82ab04261afc13bc48d1095084e187904b10e20a2c449828b0036008458841db827e0c3c0ed805b0612252a0ecc13f061e0f040ec81db09b602c433b813f00b6022c1fa83f306ba252c32f8211865208420edc13f04ee412a0ecc3c1027e136c02d808b03b210d41d6835d10e218e436841d9827e016c3eb82ab0782136c187808b004e006c32f835d209621c414081cf11fa20d48e6413f80b601944b981d912da136c31c896912d6162c03281d912da04fc109801b004a212c4b041d980ca25bc048805b12e6084c49b865309a20bdc38d896703b60a1c0ec89e0850f11bc2988965097e11ec4b1901d202620443e341db80ca02444b7871b12ce084c49b865300b625cc27484fb09fe259447180f303b6278414d872b050d0a6e032896f05ee0ab2143c47b12c5076e032896f05360bdc0ed894d01e619bc048828710364cec25d858f11f10a1e079808b078a117a0edc0f300ca25bc337809109a2016c4b983ab07521ab47f691e5198217e41838b0106d2076c16788190b121cac4b4866912c5084e18480650122134402d8973042619ac31c89411601084e33c82a3217213444b7863916022504a0281c10b222c0a0ecc639066904fe26d8969011612144b183ad091a258209ec5d1037e159a064c3752021016e03280910dd2016c5a38b7b027e1c3c4b7828701221c3c10980c906de006c012839f065a441a064c0910e1e251c348867107e600841f6802512b60d9c10982f10682235c09e80c912120c2c1268b61073d0326565865305e6076449881d701920e7c1b988f1063e2aac3ec40c985360b4c18688bf26ae1f04064835f0f950766179829b06e2161c12689bf061a076445f93570f821f243e5831f06bf03bc4788fc713410bc6048870f123d0a1e02d8065012204fc387896f0dd22dec19e830301221c3c46b8213073e2b2c1b9808d11e205d445f4213851622820bec3f507e60b941b78210827f01944b8809100b61ba45bd8213027e05f2109c2f11382016c57d417d80ca25c4048805b0dd22dec05883f507e60ea418582870426188c1cf82e506de05f2178c05b00ca25c404886e916f60eac2c1813f91460b8416a84ec81a3165c4dc405b812204fc06882f100b611f429a405b81220344178847d1322022c4a28471090e122c4cf897f117a0d1c17a8a7b2006241c4de805b076e1d22178c9c70e2226aa068c01b004a0344246848106120392068c4db05e203444c142f189b604fc048871105e2269423e8535091611f45a142f18d22024438886710116193c1af848d090e120445b84750612262c4cc82f1127d0d7e0488711027e0d7c2fb86330e0a262a319c47d0756166447e8f7b0b16263a2fbc97908fa25d21afc69101221c44338808b075a0d7c4bc453580360094245833d01c10d7e04583ad0c9e122c1848471116224e44bb82f1884608f614d85590a964b3432c413f8dd201940458091047a11f44b6896309b6121c4b483ad12c101960458091070601943748713047a244c09f848708fa136c4c18279932a) (ReplayFast.packedGroup 6 0x123a162c979058a25820edc96112f2261c38c809101ee26043a881db058b061c45841db92f2261c013801b004200940ed897501ab03540c28af683b70bf438c806f004e006c010802525e6061442b8af702fe239419c894f0d36026449440f78e32024439d898301ee21dc41386911f1625d40c38485116103de9ad82f309d213ac472810312ed036e09f80db01ee076c1ba872d1f4625fc0588b270cca196c24c41db81b604fc4bc898712fe1d0c0488715053a260207bc06f04fe245206dc9830192036c39b897e81b7260c064813f01b623ec07d80f712f903ee07d89830192076c4c3897912ee13ac4c1869101921c344c0874d05fe161c360892910ae0dac93a40fb9306261c34880c90e1a25e407d897d03b626043a682ff0b0e1b04494885706d621cc37882f309d2040c47241db8e8e0cb207dc983019203de59a874712fd036e4c189870d220324386813f12f207c4185897f01621d1c07b89810c8e036c07d885710e60fc417989290d8a239207dd31d060224e445880fb0119036e4c0864701921c344bb81db10f2216c40b86c1263a0c04162893911624b2c06d897483b71a44064870d00de0fc40ed89290132239209fc13f12fd0d0e0df85e48127024c12e839e83b70db42799358827f0d0c47d835d13020bfc09f870d0e961d0439a89611306261c1b086470d0a21843f091d312f6076c1c7413f868623ec1ae89810192260c09f859712f50d76037874506ba0a0c48a435d8192260c31185d512290d0e1a189810e8a449c0648982868707c407b867f068603244c1813f07250d0e0f880f700de1c343a587410e6a25844c1898705fa191c348868510ae21cc9ad83f11252026447284f312ee11cc0bd88b083b704fc4c180c90e96258412f89290b0e2bb209fc06f01620f9c3a086630b9a15ac0488b27130e1c5c4b0828b068a438457c406f913e1a041a1813f03b6225444f80b100de199459386a70d021e6c048413f88fa04fa0edc4350d02022c21e834306ba122c32b81da86bb10f41a1849508e21aa432b84350d4e1a04045809111360d741d6871713011aa6340834300de0ea4350902e8caf1a9c34080910f06227c03786630cad125621e8435113e1a041a1813f092910f61a18487091201bc21e86a90cc6226a354c6a7113e1a04048806f07561aa438b8b6b136d1aa644f80b100de2c9c35489ba887b0eac00d802107ae01c47bd843d11391ad64b7894112d2165c47c46a9913e01bc349c3ab16d51a061a1806f0e82227a333c2a30cce190a338c0d5263a1a14325893a8cb30bf43ee456b875617342b54371914e25b21a1c6a90686196444c434381220d0c037889f0e7622821a1c6a906860dc404843438cfe0d0c037827d0d262c9c390868086e319c41a1837101aa034c448870d05fa225444692f30c961d82354c06f0cb61aa4450889901220d0c39088908d531b5c03746a786862242349c34300de09f459380b113551a06058896c8ce30d0c013801b004200944488883030a4a9232cc343112201bc38c889f0caf1b9c45245f992ca13ac4b9411f823e24321a1c06f06862222277c33f01bd136e5b489aa88ef196c593435f8cca2c9a196c3ab0a6e15fa09fc08b09b6121c0ed4133939217bc4de411f8bf213bc46e407385d20b74369406f80de221c44f806f15b2006c010807100ea1224246813f00e61d4431c8aea80e701bc00d802115b201c403a8477022a123424488a3027e1c3444f8737011a01cc32b835f07e60fb428382ff0d0a215c42c87c9104e047c196893d059a252a08fc3f307da141c4cc89b1020a23a49e9811f250a20344aa8133119d0cb64098a610cb2254c19688cc8cb33f949b582cd11ea257c46d813327a5195e037801b00422b64038807509062252319c9b70b2226ca312c9010b1a26922ffc7470d8625a22fcc4e909d6040c47f45f79266161c4e045359212162448141c5838a14d222fc64d08bd164e1a0858086bf0d7c450458187ea0f9c2f282ba8a6f0fd400d802107da00940f5883f0c0d0d7e037835e8a6b0eac46345058cee19e43a744fb938a267c42f88bc89db27144de8589136913460318f2c89930eac7be406f913e01bc45144bb85ae4c6a22fc2f726064c72081c3a90206119a21fc3ab0c8a191c3278563136d0c06180868487b70c0417d896e80e7194c323894680df01cc03783db06e201cc037888107ae0164064870d0e8a11bc450889706d3191c42f407386d20eac7bd80b100e50dee41780a480e71ba41fa801b00420fb444e889315b201cc1bd843f0f6e184444585ef0366114679283c91e5d10fe44e86e9075222145698693112e0edc2798f21079e3d121bdc67706f50f6e06483ab1ef61d1c21f83da88830e4c344897d0b2a26fa21fc0c90e961d1c18583690d221c341d58f7b0162009c00d8021004a01bc44e88a1254a220418086c110ae21cc17983f1110a222c362889709d64d540c1888f065a220a1f8c5ef25190da6064836901920eac7bd88a50e5e1cd41b8806f07b50dc6013801b004200941b8406f80de0f5a1edc89d11260dee2c788a086e32244952818711010da639b88a486cf01941d4810308ce14b48ea406580ca03244b8405b8192016c4e7436387ea0f9c1d583350cba06fc6b8435f95b2006c0108b0f00e90cf61ad838e866b0eac58b423d895e)) (q (ReplayFast.packedGroup 6 0x165c47e40dd810e0f6c03782db04f20f5c02c806b0122019439a847b08de037438680f712de27344d087730d220d8403783ab0f0e21cc7f185eb0afe26fc04c83f1126103de16d827908de032407b88ff0b2e266a07bc2db07ae1944048808700ca0164386885e81bb032406e80f702f6024404380650e1a258c4b28971020a25ca07bc8eb11e2165c46e40dd8122021c032870d116622fc45788c3116a196445440c981920cd416d83ab0ad219ac334806f0036009459c40c981ee037402d8091010e0194064806f003600943ab8489165a33642c040f780b601bc571805b04f20244043806501ba03dc30985d10a7a2b4208fcc950ffd03de0378091010e01941c78af881bb016c24680c90036009431b40c987563f743348091010e0194037802700360ea402d8b2d08f612043a887571fda17440e480dd01220d54043c3ab004e04e417880c906da1d1c16d827906ce0db403782f101921d1c16d827907821cdc1af8139086a0fcc013801b07da11ac283828b028203749d781cf023e021c73580f71db5021e08f802706da0bc4064874705b609e400d8139051603740e78435078205049d7835f07e61cdc1f6846b0a0e021c1c98e36810f047c09c843505e203241b6874705b60f04037828b02824ebc06e835f07e61cdc1f6846b0a0e09e45a5826d027e021c3098e7c823f0db417880c90e8e0b6c13c873706be047a145c2f101920db43a382db06be09e439b82af023f047c17880c906da01bc14583ab0afe184c03142af855e0e4e17880c906da1d1c16d8ae300dd0abe1af82f101920db43a3873702720b6c23583f301220f9c27183ed0a0e09e41e08435257e39cc7358523055d0db602d836d025a04e41c9809106820fd41f383ab0bca3f721c9c13900b6120c048801b004a0e4c33480df07ea0eac19d82b90d490e4e02d812d06db120409c42f18272024417889cb0902016a178c091027219fc16d82f104f2242c06882790756009c1b3cfdd0ba219a49d9856886bf04e423e847b05b50d3615d812c868f068422f42f383be182a178c091138d09fe03783f507ce0a2c13f85e48273016c0378c33027109f62868e8d08cd084633b83f507e60a8c33082108273006c0128fee825b0eac2768f7b15cd04861d58ace812b061c45d409180de006c012805b024204e41798095012209f424083d706122cda04ac2f30272048402d809506ce481c1eb82f10da6120465d4095812a04e402d83c107e60eac1d0802700360ea41f680b104f20dd41a6834b199e1b6c36e86cb169642146868d071a12340424e812c827f0a0c09f411f855e047c18fc6330b2e16344df42af934a0abc4d642f3868a02520c0c8cf116e06044b34095812a0bc602d806f19ce01bc57c80d7811e0f5a04ac6db05e2016c06b85d500360f9c04a8139024201bc012809104fa0c7c27742f180b6006c037802507ae120403580e081af04e409082f10db6024414e80d685e304e4090836d0db6024213ccb2d00dd04e6012813900b6122400d847b01c104e61a5805b091204e20f7c6770cb642e20d2c0b919f9048633c86a103de016c037801b004a0f5c596806b024206941af80e4834b006c010802505ba02c441f8af28243196c393812081270fcc1f686f50a0d016e16d806f034a0324049805b00ca0bc414589c681270b6c32d8093034a006c010868d00ee0bca049c1a505b60354242809304f20e4c2ed85d5068d0e4e037805b00ca09fc178427981260b6c1fa83e70726196c32e85e68127069416d83ad0126019432d839281270b6c24280c90cee03541d583a90126190c361865b04f10eb6317839385b60c540d2901486c70eac1d486ca834b035416d915b0cee0eac1d480211a421a1c321868f07261b4c0d28fe905b60cd40d085bd01aa3484386806f07ce05d40df81c100d20d8c96a872f156a06cc17a89cf138225c446085ef02f624cc04c88f285eb01bc17a83ad1296250c45685ef02f6249404c88e0875b194c3ba92c30d790bd649b88af0ca60bd422e86bc834b035416d915b0cee0e4c36983ab07521a1c32181a507ea0fcc1f385e70bbe1cbc19b86b0872703542678d20834b0e4c0d282da8727035451d84cf07260b6c33b82a307560ea4330864307ea0f9c0138a050bce50140e093b287270b6c33b82a307560ea4330864307ea0fcc502833b06620194358872f16750e3e03782830512186415d435d82a2290a16dc2db01aa00847f48d2085b7035416d835d027a0eac7bd8afe85b70354168c1bd1389024e16882db01250dd6331869286e30b64172839e86db136c4e4436786e21d54048435d81aa0cf61d58699072611043448f7b0b2a242219cc49d1ab50bce51d80d483df0eac1d48666837b0eac2cd858f120e3dec4de413f810e2be207bc0871695036e0f791a281ab04fc4bc80db12c225fc06a80f713021c8404880d30e52260c4b0898105fa1c84013801b004200940c2817f15ee23941c086c110c21f8419e894f0d5a116a069c96112f203dc4c0872101220bf4013801b004200943a88185030e2bdc45880d3067224e4338894f0fbe06f207bc961058a03dc4c342c581620b1206ac97f0162036c09f81db01aa0b16397847700c9035609f80db12fe076c4b0897913021c840488729058a0bcc013801b0042009406a42f392c225e40bf88e506ce) (ReplayFast.packedGroup 6 0x1872096c0d112d6016c04587510042122445d806f013205ec476412181f603444df802104f224141ba8a7e81f703ec1a68279004103ee01083d701f60084037806d00b6022c3868ae70ace27141a3894481f7071409640d181a2016c090808901f627ec2b381bf1239034607d856f0042034413c85d115a1034607d802100de03444fd827b027b01b487d40df8042006c01280e70906037a090c0fb004216f41d58fdd004a236400d8b3900dd0416485825f12e1040e486825f12e503ee2b78021063e09e429a40d380b61b6c04540d180b6022c1fa83e70db61792010c0d100b6022c07d802102061d1c3a280d2804303ec06883ab00423dec0f8805b01161cbc220813d122903ee06883ab00423dec0f8805b011601bc1d48a3b00d203ec39b872f0e6a1ca42208499027a19a40908fed06a103ee02d80d100de008414480fb079234d451d806907563dec058808b07ea0fcc013801b07da0094081873b06261a1c85c86b1020a05f430e861104e6060409f81d08303009c0dd8c5c82fb041402d808b01a2040c39d83f507e602c407d83c91a6a1a1c85c86b1147600841f385e706620f9c1fa85e700de01a400d8025027f0cdc06f410580b6022c06881030e7602c407d83c91a6a1a1c85c868f0e8e01bc0108a3b00d20eac7bd870d0d8604f419a85bd0c2604840d0810505ea2482090c66b038227a2081c0d1075600847bd81f1088204f459840218042040c0c180d100b6022c38688fb13022cd42cb897d12f6161c31c853d1252261c2f5861306d6048446c898312723f8c54988788207034402d808b0e8e0b143a2818701a7076c06940fb81a2016c0458021027e3bbc08181810c7203ec3a387450306076a07dc1030042060c06881810c72161c081817d0b7a016c09f8eef11f62604494859704be25ec4b0812114c603ea0c0c10303022bc408181878042060e7f48a3a8303040c09f80d102fa16f430e805b1dde34f4058808b07ea006c01083ed0e8e0b143a281db0c2228ec03b868b022a4742081c13f01a205f42de861d0206016c7778d3d0162022c1fa83f307560fb40f88f7b027a110439d8747058a184411f868704ca42e43dc86b10f5a21920bec10300b63c74068808b00de0eac04486130ba23cbc2bf857512fa26cc51d833d0b321d1c3a2890512d6269c03480948207016c78e80d101160eac08180890c263cbc2bf85751235040e1d585bd02060aec3618f7b1661040e02d813f1dde05f406885bd0c3a34f478e80b1011601bc1fa83f30756009c00d83ed039a07440f88f7b060a110439d8747058a1d1433081db0c2242e451d81df0d6201a41bb82ed0206162c48d410380b6022c06887450e8e0b140ed85bd0d1222e42ff83b702f6266c4758465020505f62de805b0ace171c761413f80b63c74068808b00de0eac013801b0506185c30c838f05123cbc2bf8089039a15d476185551365036e484893104be25ba068c97f05a20604068897f00b6022c03783f507e6006c01080250cee1a1c345848b08e21cc439e90b914760cb429b86b100ee041409981df01320ddc3c540d5a6420622068c0d100b6022c09f818101aa060c34390b901b61bdc0be875281b70eac068813f07da060402d808b03061a1c85c80dd0afe25fc0828a3b0042061c09986f501b6124408180a881b701bc013802100d2036a0c3c0d1027e060402d808b03061a1c85c80dd12fe28ec037801b0042061c8d1807704e2434a0c3c97f147600840ef8fe883070b444bf418192fe016c69983c91a7104fe33e8aba81ab25fc06a90b903de198c19e40d58752016c04583ab0da60fb44bf80d100de0fcc00d80210c5e1a8451d85630a6e0cb406a849100ee0414099809904e209f2099c133125d041602d845081ab28ec037806901ed03464bf810500b6034469980d50756006c010847d08fe0cf451d80770cd23f7409f90b8820b016c06881bd1a6603540458f1d138a197c23690b901263c8428e89aa81a301bc1d580d1090a28ec034810501ba15fc5b2410581aa016c0688b15090a041485c40d194760f24068413f80b6022c1fa83e707561b1c2f285df037e15a2068c01b004201dc1f380d500b6022c1fa83ab1a72113c85c80d11fba15a436383428273006c012833b201d034602d8d3901aa113c85c801b004201dc06e84c901a226d4236830c81bb016c06e808a820b19a419e40dd8de614da06ac05b1a6a25fc1e48d3c81a323444cf4065962a016e037806501a201b402d40d187ae016a064c2711f81024620293b1010f48bc1df40658192034406e80d500ca121c57340658122021c03280d10a0a03241d587570ea61a1c07b85830afe0b7437990b881ef26d45a289bc81bb0f0402d40d1810e037407b80d10306061c46440d18122021c03280d10e8a03dc06e8109030103de04883f507e6021c06882c5016219dc032805b0d0e42e435883d707ce03240478063066e179a06ec091010e01940688745058a0324386805b091a11d424088c1116e230c45c88b51166194426382cd0d22219c2a986ba81a3032403782db04f20f5c03580dd010e032435a82db04f20344043809100ca1d4431c80c9030e18944d340d185b601bc1eb806b04f2032406880dd917e22e42cb88aa81a30b6c04882790192037448580d11395037616d847b04f2032406e898d1326))) (q (q (ReplayFast.packedGroup 6 0x395a17cc03114610bd60cc91f685e316b490f42db8846134c328859c85a3026453642cd89f2169487742cb837a133a162c1bd1b850aee7a085f0855f0abc73f42b587fa0ad46f840f9815603e215ac15d242d0abe02f806285470ff4256841302ed00ae40087e700550a2e36f8bb8850705dc11e918680571b9411d8c7702ba00ac9e5427f8d724d4481c427d82be0b2a13cc3a51a4d09de0478ef284e7013c1bd40f59ffa076c11f83c1222a03d420d40fb84aa03ea138c6730cea0eea12fc43520c1092e12291ec842316c41f141ef87864a7c01b93c8822f0ffc11980ad2459044608882ed022e0ad20f6c5ab073e0dcc2e441df88224aec7d68176804f280491c802682eb02e4089817483b700e405585fa83af0f3c8ae41c780660f3c8c64175a3a205d200dc01b1599071600d837c8383006c9d240ff803603fa0dfc01b187d06f600d860e8377006c0e34187803633c20c1c01b15a9032e00d80ca8303006c838417f80361a8a0bec01b24f505e600d906482ef006c1fc40c78036031a014c01b005105d605c91c70b91058601e93b3003e218a046c2e7011a4d1a09fc03b26e104f69388139900204ce87e87ad10a904b600f9290824f15bc2c68121a2ae182a082c807108e088a081c01107be1d6c0d540f980364d3c20a91f1009e00e48b290811fae183c0b982d701f2172a07dc67b2435036611780d881ef15bc374880481c3471c30f40df895a1184208908481bb48e493640db941a02549d940d385f6074a068c24503ee049a064c5ad048a135488f409583c63fea049c1610495022e36c83fb1892139c1fb887a810f05e40bf817b02ee2a3a039c7130e2e2a1a037d10f03b1019600d81e703da00a202dc01b21e62ca438340278796359a012c405010e213a010cf1514ed006e00d802700b6022c010806500de09e439d8481004a0e449a68334804b009403989b90caa2652039c0250ca2193c4c6406f804a191403286770042016c0458b15217201bc4da88cb0d8e12044e38651132101be0128065004219542408990804b019402d808b00de009439f873b12d90096032802100b6022c00d802500e6024c399848104220392049c06f12e2024c03286770042016c04583f307ce0eac1d48481090e1a1c23a84dd12c6259c3a989650846131c7f6867508763c7c6a08d3f129a202c85c86970ed203742b9857f12d5024e032802100b6022c1f983e707da121c3a3872f12ce25c4240847509ba258c2fc8507098e3cca039c065091a0082037c02100de0be417d827900ca008424688aa80df0194010805b011601bc03987270e76024c1968537019202546a940c980e6016c04580650cee0d8a04ac0f7026601b4064409380ca196c06988ca80e7019433b805b01160fd41f980730546198485c80930e5e1ac40328021091a120400d802506660382049c0730546019433b866121721a3c1c1802100b6022c1d583a9090e11d43a9809301ba3fb401080650902121c23a80950cea0eac2bf83f307ce137402d80d11e6e3c946a88f3d08aa115c28c89a712aa15e42b9915081a300840328481090e11d404a8675075615fc1f983e709ba123402d89bd0aea15c42bb8d311e423c7c28c8955116e262c1ad80ef20fd02561d5857f07e60f9c26e805b134626244cc899d098e3c7c2ba8f3680e70084032801b004a09da032c02101a2037c039805b011603ec3a7846f012a0f9c1fa80db0bbe019433d853d0de642e4322848907ae016438684fa81f7025406d805b01160eac309857e81a3025406f807300b6022c3ab86390ea1025603980d1004201bc4b580fb134e0f5c035809481f703444df807312d60bf402d808b0e1a037c4e08647004211bc4ce868510b2405c314847b131d037e06980da80e7036c02d808b01be1d0c03980fb02ea3fec57340fb80b6022c06f874301a226f206fc0db0042016c045806f07ea0f9c13f80fb0e6e17942ef80df027a2bca06fc0fb07ce0fd406d805b01161cdc2ef810502ea164c06f40fb804201bc61980db01a2016c045870d0756040c08286130e9615fc07d89bf138222ec4c789a70c8e0c0480c931e820b0fd41f3833b0bc9040e5a180fb81b60344010805b01161c341d583d700b211ec235874d0c2615fc4df89c111760da44ce40db804201bc1d5801b004a0f5c035813f01b607147ee80e481b70ea407d80b1024219ec02d808b07561b2c06880fb004209e402d812107ae022c1d5857f0c2e04b409c80db020a17da06dc0db01a203ec010827900b604841eb808b075615fc30b812d0bd618e42c3870d087e040c43c885b0d0a0bf435a410380b6022c3868103126a249c1b08fe28207016c045870d02061a4494640db81a203ec010827900b604841eb808b075615fc30b812d0b0e036a09cc13f004201bc1eb806b027104fe010827916f904b601083c100b601bc7768eef080a04b420d412180b603ec010806f01a20f0448d828302423bb477784051626106c6ef812d8ffe1fc41df8001015640ec71f412181a226fc09089c10c8e03ec0108279120a0bfc337805b0782022c38683f307ce04b41c1874b0e6e269c4e1813f11a6138c2658f1f1e5234fc202841b100e1ffc3de87f104ce0efc34281d706d601248fc413f8682246a096c0d1024201bc07d891b0506008413c890512d6097c496812d0c02) (ReplayFast.packedGroup 6 0x1c941d983af0d221adc2668001086e20b459083bd0f121dca168c3c9080a48fc3ff87f1100e1fec40087e70a46009c149807b1916323c1df83bb0002012403383b10b2e152c6c087230d221c92134c07b0526009c1e48405247e1ffc3f8852303de008471b84110b66184c12186f90c0e15bc1dd84530a5a0b445b641af811e38b40d7838d1c7a455c12141af811e38b4134823f0642057c0b6818b028a3862010c1ef004e0a4c03d83c9080a49b43ff87f1067a00846da932b03fe15bc0d7402180f60a4c01380211c7a0f2493687ff011e38b41c6833d10121e7c3f888070ff620043f38515080a0d542c8858d0e461c9471783b3075e000426683bd09e636ba1aac07b0526009c0108e3d079249b43ff808f1c5a0e3419e88090f3e1fc440387fb10021f9c28a8405077e0eec0008e2f07660ec42cb834d8e461c9427984cd1b5d0cf603d8293004e0f249368405067a36d41a3ca371c5d0cf603d8293004e008471e83c924da20243cf87ff0fee201c3de849d0a2a07bc2d98405011e013c20a8e2d071a09a411f8f8302be36bc27c81450dd23864308803b024302f4032c065107d00861e4926d0ffe1fc40f78027052610140108059265615bc09081ff035f345c4f34121804e10141e4926d00421ffc3f8932b0ade01640f786131a2e08540598a02804307bc30985b300f60a4c0138db502420a4c013807b0a2a0f2493687ff0fee36d4202849d074a023c71681af0b5e200406981f503fa10543f38c8b191e00842b7858d0c0e1ba427a84f908ae11540b28e2f0ed60ebc21c882c80430a4c013807b0a2a0f2493687ff0fee101424e83a5035e16bc40080d30df610543f887e70f22324464683bf07760004004804908aa0cf40af84f9266a1ba470c8ac503d618348d480990d16008219ec4531b6a023c71681f503fa10540278c8b191e324464680a904ae468c71783b30aae165c4168d250f121dac8e8877302ca1a2c548412183de184c1e4926d0ffe1fc4403875f0f7a20042d98027052601ec6458c8f080a0e9404784151c5a034c0d785af04d60e141c4833d0ade04821a1ca9500da2a6a19ec3bf0776167c2d0804b0092115432481d283df01ec14983c9004e101471d857524d649c46da8807108e023c2f98e2c80f748ec03d40d38942084203dc293004e034c03d8db881ef16cc20a82551a2e185407b860c80f707bc03d40d3811e034a0f7c55903dd034e1a1834d00f6034c14983c9004e1014291923f068e201c72a8e3f0f7a07e46818e5b0c2614b45fb833d14d90d3606985b300f60a4c1e48027080a145424e926d068e201c3ff87bd0fee023c0278e3f03f209f43098d031cb509f620a8265047e09f47c14343811e0d0a1a3cac90a7501ee149807b004e13dc6dc407b811e034c1a18293004e213c40088070ffe1e443f387bd0a7638fc0fc85b31ca60fec0be81bf1caa126c2598e1d1452058c77480b500f604ba1a1c293004e101442788010fce14ec72c89db1c7d034e0698027052613dc72b433b811e3712149d22905250cde20293a285fb184c9914293880a41f41499227080a4e8c7624293a44e0f24202911b216a050c14942f78a5e135a15ace1314663832149ce832342374a13bc6e9242106be95581ae848716cc149422b8e021832112c49d0a2a29f499f421d8b523e3207ac5b309b206fa06cc6db0c41034e42780898aaa488203dc21d04c901861eb89fc804f0f24013803f01b2009c03080f50262435c91d8eb480c3009c07a806100f62004827822480c3009c1fe8a1b01ea0164069825d00c207fc10a808907ae2d4a07ac40501ea106c400904f004e089620283a50b5244dc24d844d1f5503d60698061056a009a069c061004e339c3da4061804e00fc63b402787922894013822b1de22aa417d80f500c2420c6f74061909e200c3b887ff0fe2201c3de88010f5a413c69f8d43080a0e940ff87f516264a6403080050af215cc07785a9226e3f9c7ce91ed044a09ac213869f0c9e090c06940f5909e201c3af87bd10021e841158ec5107203d2013c22b004e420c554884f100210141d283d704ee055c11a904f226e3f9c2628ac284ef37c417e926b1e7d009e1158aa9004d03d60fc81a90b4609ac32682f7203a0e347fc4027880a159c01383370a7e09dc75a8d150aaa02ac53b80f50c390cde42788070f7a055c0559133047e09940f89204804f009c19d8eb4804f0f5c10a85670a46009c6e981ff16262d4c5a6856f0c461d145a8402783f2009c19b433d80da2d7219dd23b1bbd0cde1eb8df1066b159c5a7422b84560cc655484ce81c7055c81882b900d2038a115c405074a08ac1989135109e154c95b8c6d18d220043ff8001209e1f9c3f88025075e0ef42b985a9226e16fc34a8651234d0cc61158aa90262383a115c33515520f5c20283a5247e20043f3822b0aa60ebc82783308457101491f88010fce14ec51b822b1bb50cd6554806286673e8490643318b52130489b432d87860f2c6f7431f896e05da186c4130eb10c0630b8f8885ff08dc9ea41e98cf202f49018fed058210ac7ef41c9847e1722028c01f00a207a40e4422b845602b450542fd882a148c2028063011237c41e58047140220043ff8803103e1fc43b883bf0ade289c50d9031086a0fa41f590610c163a5c04c925685f7018c79a42af855e)) (q (ReplayFast.packedGroup 6 0x48fc4008021004e0e9408c808f1932207c29193490572386c83084a3086a44dc9898e49046e063a03cc405079248fc3ff87f104e220243cf8807108e1ef440087e70a46012c01383a5044603dc03c8e59063e32fc069881f269238a40a290610946487c21b84d30b5e07f40874079874a1014013802100960f2491f8801100e1ef4404879f03fa1ffc3f88271108e088c07b80d30f22207c047829301aa0f8c2d78079032a453c0774079811e05040a2908d191208dc15c8079268e05d20cac523011e4eb426984350ca2043c21b8ca1046e0ae408c9313031f4d1c9488174821f18ac3b4878d10ce072435e40d5804e128c06a80efa692321206ac4a307c2009c01083a5080a0f2491f8807108e088c07b880101a61f9c401803d09d20464077831f021e03540a084c3075e151c15c885d1419043e0cb85730a960e9a077d3491c390356251849f07c2101491f87ff0fe209c4404879f10021eb4291862b0ed220b43c687db10ce20540e486bd0362043c1c2904501aa09043e98195044d035602483bd01de0352087c18b021e063a0e4c38d1642062c087c0ed021d03de91f8801209e47242d4921f04fe396470e84b91cb5012e013804b1b8203dc2678e5481ef009c0478e4707921014739923f100e211c400881f0a4602e40108119044603dc73e418d82be072413340f78b66105401e8cb51ce608dc6bc82b91c4a4d1c83084350c6e4d149899101017e4a447fd934305da474437f861080970f249bf80271002012c2de80f71b7e04862678e5281ef101413c404b90121e7c3ff87f70fe2201c3fd875f0f7a0e94013802110021f9c19e851d079202e4202804b196232ac6578e751b7e16cc04784151ca639140a980f7024200941de856f0ae615e4229845708aa0b342ab83af086a192c32885a303e246bc73c8613031a1bec305849b09e2095c8db81bf1646176458f418d882a16cc65886130df6181c30586e904ae46dc27c8d2502c647449248e22824314741e48001042e04840334153894e0842090c54b0aae009c6578cab0ffe1fdc28e8021080a469c08c8d8d1af2388a07bc08f03fa3912025c0270096370c2678e5680970cf41e480f7074a20049558405004e034c3ff87f70fe2201c3fd87bd0fce1e4440f8809067a14741e48355004216bc2d2879f0a3a0f240138405024232646498c971c7e105418f81190096083c0a98025077a15bc2bc845708aa1f4431587630eca08043e9810f070e05940c64201841e0684177838b0d061c8c37486070c220ac4126823705722dc20a9c51d0002002410b8067086a151c0a9917303bb05045394153899a46cc6bc8e1a80970f2420a849d0a3a02e4202870d0c26012c01283bd0ade15e422b84550c0e1f3c31586e910f213e40a981650fa5012e24e802103421014000804b0092085c21b87cf0fa218ac43c87630f52054c100810f068627620a9c04f082a17ac17782c30dde40cc27c845302be02a469291d0824316bc2d2879f03fa04840fe85af0a3a0f240108027080a0b4401283bd0ce615e422b845502a60c7c1668cc5071a09ac2c68591069a0eba0a9c49d0a3a396c64d815303ba36bc27c81450dda1d9a168c1fd0b5e14741e48021004e1014000800902a6085c03382d1071a09ac2c68597069a0eea168c0271992331416841539cb607740a99335021235e470e41dd809e10540af90908243184c3cf83c90172101420a86fb25760484012856f0c0e182c12b91a3009e105424e851d0dd213e40af80a30c260d7c1ad87310686164455141218c26105495d86fb009e008401e849d0a3a0f2405c8027080a0004004836100ce0da40ee84f9266a19d437482d10c0e04846424369809e10540af80a9014608fc12b91a306d22a7c54d8343090e165c551436982f6099a1b0c613082a4aec37d870d0042127428e83c9004e101464f8c9b06c213e43748367958a0d8e11b82fc86c30124025804f082a12742f5851d0172057c0b2835b01521f4c12b887d23461bbc55290330c0a0ee4550435f809e1054309849d0a3a29b45fb806b153e0d6c27c8b1b0dd20264908435b82be05ec86a80a886ab02cc63d86130a62343a19ec51d0792107c013833d068f017c19d433d900e211c0138405067a39dc1118e44867b009c404879f0ffe1fc440387bd10021f9c28e83c9080a0e9406989eb255632fc6618e4b0b5e39640fe82d1004a0ef42bc845708aa0b3418fc55708720eba168c51d0002012c0248217087210dc166c62b0f1a1f4c0878165070a06320fec1fd071209aa149c0631cad09a600b92fc83df16dc18f412f8b6a151203dc5ad2241008603d8027052600840978db4835f14743fb84a902c60b345164021804e01ec1498021099e38ba010c0210526009c03d812f826238ba010c293004e01ec0f78021025e38da010c293004e01ec01081bd1c6904be0f78293004e01ec6da80211c6a0fec1e48405074a147420f8801100e1ffc3c887bd037e023c24d84b31c5a38640b1844d1dd2056c37280b509c204bc2978e3d0f0a0e345584021804e0a4c03d840500420d1c500402187921014149802700f636d491f88090f3e201c3de852303de008471b808f1c5a06bc1348e3d1c5e0e340fe83c9080a48fc404879f0ffe1fc440387fb10021f9c2918027052601ec6458c8f05a215cc2c8858d0e46) (q (ReplayFast.packedGroup 6 0x6be30982370b66283417f8543160e2dfc0368a0882eb05d46f181f91bad065e5ca85891721045e04780011476045c7288dbd008e065462a8e32832b345c06dc54301b5063e0008e6c82eb07fc0fd8eb882a732a465381311cd606fc15c9347008616cc20a86130b9a14c40a7861104b202640a99343017e10ac9a290b30c6d054e25e86af1c420d440b18ab50b562c6458e85911609053e20a860100b60e0484f4131837e006c55e41238dfa3b9c9a140ef85c23fec81040219cda0bf4738400180420f2c20292db000103ae20a8cd5037d009e2db9026800300848458000804303bc07581311be200040138021080a213c40081231fb23722098c0eb01de009c01081311be6017c07780eb1be633e46ef413187f6316c62c85b301e306fc258805d895e4d0c03c4027800248a401380eb1bde28ec0008405273e48fa013c13101e2009c000805d01ef1de4400405d81d60f0c00090db1c1e4ec402f851d0a4e0ad4708402781d600040138337245237ba013c0270b7a018a013c0eb00020084013814101ee053c79a8def065a08dc016938700b9053e0a48000821f070430f40f7804e05040008021078600d407882fb046e31e47e98803037103c63e18000804f03ac000810f004e21446f7402781d6000401380b316de00840758df1046e0f5c51d8a0a81d703ac00080f7219e0084013814901e10486114929681e304646b680f0821f4bec00040eb811e03aa012c2290049041690c93b281ef352400040d981b24562075c0eb1ada008206cc0d9052d03be85a800081d7000420280eb27460bea075c3c901d6046400083c9257a200487e8021004e1014077911b01e335e412340efa5620002075c001257a200487e87e700424cb41839293086a151c0ee404b8d9246c2000c0eb004e012c72a80270002396402f8e3f0a3a10141e48105083d012e000802701d60f0c025805f068e28e473e404b809600846b683c30002012c01383d701662954310852f14a214740988dc081db0fec9df40eb809614a407580270792012c2568001109e201c3ff88470fe216f4202841301da396489a834700c503b62ba85a705764642075c0270002012c05c8529095a0abc20983fb051642140bb9187047a1114313404993ee0b0419293c6804b4ecc0ad82b924310006024802500010356226814f2219000606a808f01d6213c3ff8405004e095420a804b00420e940008a37162639542b781af1fb23872000c0210096009c04789f702b6213c40087e7079202e46dc8c510aa60ebc00090c9086a0fac1fb86e309c903ae1e48027080a395c73d8dc3146e4dfa012c04b095a01240478415079202e40108027080a03ac42788010fce056c4fb802507d616ec2dc80ed1942112456f40ed817244d42a983af18a210d456f40258042009c04782b90096056c12a80ed0452105405c8001194236e4589856f0c220b3c37e870101c20c9c1cb834e8003008415c8043109e20043f3822904aa10541e48405256e154c1d78001086a009407392190ade00749d9911d05120292076c16d02aa3e0c00e8c3c81d7035402580271cae04c4162404981aa018c01380ed052639541e4802701aa4dfc3ff87f1100e1ef4400904f00c6326c64f8e3f009612fc20283a501d6488c0a98fe703fa12942a48551105a4e4c1c6908f04d609042c68049077d03b607680d5004e0a4c025817d0b4a009c20884ad01aa018c4278801209e170c3598ca1003602e422480f081db035401383eb0526104406a804b004e018c14c8e1d004e03540318c9b1c7e10141e4884f0ffe1fc413888070f7a2004827804b097e0e9407592231fce07f434a84ab0a9215449c9882d0e1a423c12086230092049c01240d5809602dc02583fb004206fc25880d38dca056c11b82b906ae0d641b78326816f0fec25981be812307c417f4079846e4cba025c04b00f2009c0988e5280f3012c0138405140249ac51b8e59009610141e48a010ffe1fc49958801146e148c02c802700f202441d28405004e395c6938e54812315bc68b835480f310141e48a010ffe1fc4995856f04e24a6451b880100f2024412a83010ae64d243c8881f0a46009c20283a501a6035405b8e2a81ab051483084a3229e0b6a05bc405004e389c2d4827e812328042028a37004e38fc01380590166420403c83c90a4600840d081ff0122188c2968d0e812329545368a03090e086418583051506291c517838d08bd01e620283c914021ffc3f8932b0ade28dc2918059004e345c05983d71c7e29440ff852d016642041eb8ca11cb627f40ba838d061628fa025c027009601e46df83c9080a48fc4038847004e02446e2857500be17cc6db40918792101491f8801209e009c1d280911b8616a490f8db30972371c35c8fe681230f24202923f10021f9c3c884130a46008401380b71b6e095468b8a330c2a15bc90883d71b72024437e8bf7008a14247c140b798a2068412e80b3210205d415b811b1b7202cc18f83d71456274c9a485fd1b6602dc076933480f3012c03c8027080a023c722884f100e211c1118e7710021f9c1e48021024232c47298119011e0ae411b934702ea083494882ff0ada4c4a03cc04b00f20f24202923f0ffe1fc440388471002104c047802701aa392c2ba91911a9616b42f884530936128c374851102da386a06ac3c9080a) (ReplayFast.packedGroup 6 0x3efa004c0090c2a16cc5aa8020801303e4004802101e308e492e4009804200240008ca7195203e42d983fb01e103e60108009000205847218eb901f205d4092876f1dde1e847cf4161801205840d78001047608540ba8a3b15b5058600480f900020584719417d84764d2a0b2d1a11d2500260b2802107f600042d9804f02fa06340b28021001200041fd81bf096616cc0be8ec31e563a4c0198143010a1ddc7ca91b3016a3ba2004c1650042281c0008009009e0b2c0c6c18707f606fc25884af00fa16cc372823700f2313c2f2934303d20712004d1cd000233fc026803507f612fc0df82cb09663b6c742840b2616050c8588777275e0c740048f950fe228a42ab854b077a19b434e91a682ff0fec37280ed0aca177a0b2c0010b6605946f18eef078e00841fd817d1e0e02dc745930b028634b2030ca3b00c105960b2802100fa00048b480b31bda34841eb80010b660fec0be8e05081600d46308c65074a02dc2268dcd149e4c2c0a190b109521ddc18e80090fe21e142ab854b077a16c48d34165897e0082058c7f70161049e00d81de81e70e34292818a816310540af809904ee13e2010c02101e600040b28e03008e02c476c916f1e5102c6058800101e6049c78240218b7a00820b2c00101e602c40478f04824b00044f88de281e716f401080b101e6049c0478a3b0c2a00040928ec3040e37b2092c125006a0134118800119fe375c0a492a7063a1ddc3bd85470fe21dc47e98d450bc20a6c77086b31559049e118819481e7000477783c501e63ae4092c55927b503ce00082b901e6378c023803502924a9c9d7831d034e1dea079c149275e0c7421a85470232080205dc3d7158502c605d80f30b7a008400083c51d8649e43bb87f70efe1ef40fc80b11476013c20a8f290b6609940ee823f0c1a02a412186e902be3cac205849d0a3213e2079c0bb147600041e2804f082a3ca469c85bd004202c40a492b10efe1ddc3be87bd0f3a3ef407981d31e6103ce2928210817703cc2de8021000245a40bf80bb1db2463c79440bb800216f401080f3031a013c05885b30db602ec761841503f2064c7c892790efe1ef409387770fee1d7c01980011f6609942d08383047e19fc51187571e56144c205849d04f902ee00085bd004203cc0c686db016216cc37d804f082a4aec8c792bf25ca1d740d2803b0232059421a87770a8e052412b8f9505fa044450e8341029a02d405d8e8523a246cc34593531db503ce05885bd004200040798f29006a02048b4877f0ef6380c3de8fd3007a0c1c2a383630a8e000420a85b31eca0e34681826703e208fc3058543046e0732079c0f3024907d60598a5483a7052469b8d3b0e1a16cc95d85bd06c62b1437c86f31e564d0c8b98abf270a108432885af2379059637d8415044d03ce2de8021016210540c3821704824ac43bf87bd03fa1df47de87770fee000469b8d3b0b664aec36d823706c62e4c50b8bc7158a01b437486f90de62ccc795934303ea102c24e8519157e4e1427a84f9084219442d785b101e605940e942418b7a00843ae854706c5089e3058a2301523bac03242178b7a00840588001024a16cc20a82171e624b943ae877f0f7a1d7c09381a10122168422f823705722dca10bc4150a4a013c0a492b10efe1df43de879d0421080611b82008123151c0484211871a4312100c2b9220102c605883c5040107761e280011e623b0c0fc81dc8403184c2de802100fa09740008f291e6208042928149071a4ac411f877d042217220eec0330a1505fe6f6918f1bad02c6058812587ae16f4010807d04ba00040598125042a05d44fe41258b7a008403e825d01660f5c11b8a0a8163089c30985bd004200040c68125046e0004309804f082a085c03e825d0b6602c40f4824d05261842058c5b30bce1b8420a817f0002184c0278217037e02c425a81dd06424b4413c41dd8162000411f8ff30a8a09c46cc8642831b077403e825d1dc23b6476192a7029214941c6877f0efa1ef43ce818d031504961f282270c2616f401080010482184c2d985d704fe14c402783e5049a029405482930c2204940e082fe8527150c62e420184023cc213fc3e50162093419092cf04f305c40b782bd238e42bc4e8424d800208fc7f98271049a3cc2138c201049b00d4123c0810efe1ef43af82650b2e16349a08bc2844f151c30985bd004200041134241809e085a113c04f082a085e3ae8f291e621494100814925620e3411f877d015208463ce90c684032f0479441e9882a18040a780a483bb463c93c81f91e6207261f7877e838b0b6433b8d9925a2093451e41c180da01a441541b1817a00a20c7c0ef21e5045e30985d1274100860108117144a063a08bc00109a10086010808f022e08b411981af800236f471981fb13e21dbc3d08f9f1ca1008655480210002390c719800102c3394468d921480432aa40104153885610bc24740218002394468d8e430b66105411b81af02a6058450682ff05fa00842a1820d071a40841cf8b8282c332a465382b9046e4d1c02780430b6610542b0855f158a03bc7fd81230c1639ac0d881611b2a06e610681b7038906c6653809903d238840b18b0c835f08dc0008e511a360f5c0598a0a82a700043098e71046e0ae47348ca71c8632a420a9347071a14940d785cf1ff604c40a985311421))))) (q (q (q (ReplayFast.packedGroup 6 0x16c02886130b662a2c95d85e125aa05e4379934301de0ffc6388019009e01dc062875708fe11cc08e8074818b02c49a18315090a11e403ac433022a03148e88173213d006601e80750032014a039c0510c260f5c51d805b25aa0ffc0fa405b80a2184c2f080b1073607f404a8d1680a302c402880f100b608dc058405b80a20fec05880090b66179c2a3855f0ac206fc8818ca51a6a45d43ae405181d602c467a80b1046e016c05880eb007a014400485b30bc20af414b804f00e6029462980a3047e3fcc30080cd0a62090c09f91a300e22c1c85781d701fa353c11340cd994a34d468c8d5f1aca35a48ba8035048e4fa2039c0eb009e016c02880b100e609341b2839f06e63e0a039c00900b603ac09f82430a6202c402785e100e618047c183810e0e18bc11381de80e704fc121853103ae0c2411381cb0cbe0332035c1cb13ca0c241e080730535016e05885b30abe016c2ee85d1082a06fc54e8ac480b7016c05880eb007a10540279081014a314c051806b0cf2468c0dc807080d703ac02d80b10ac200240358531048614cc09f406b807a29ec80a85e9023a460202dc0b10abe16cc03581170bba174420a898500b5045e0358ff7016215842af854701d600f402880090b66045c20a804f0a62090c09f814f130a29c4383839f1f462b2c31d820d0606119c03b8357078205042498435039a3c7478f81251e41053e2e7814e827f09c414d4117a02a1f5c149406b8b66093c08b80eb02a601ac03680b1078205e42a38051001206fc2988243093607a414d8a3d1596119c2498435027e05040e68e4f24ca3c7a0e6c3b5039a39844ff8e5e84eb3be47208efb18fe3bb208bc5b3022e093e2e884151589045e05885610fae0c24004854702a60f0408b81790abe16cc127835082a705e405880eb001216cc0a9823724fe1054298824304ea09c413f81d7012a2c1a13ac27505373d2c7a98e6718fe3c9a13fd0f701d509de218827684fb45d469a427195c23d2a0bcc5b307ca173c56241538ac200f453d9015023a013c03b40eb816203ac0bc85b302a601e20d3cf4b1cce3c9c0d38f5882f3435c0584153816203ac51d80090ac2157c2a383fb037e440c6528c5f1a5634d2075c3d7147609f405885b301d60c3c13f40eb8012151c1eb8a3b01d609c414d83ff0a62054c12181bf0f8a09d20a9c0b1053614c41ff823924fe00242a3827101d628ec1eb829f0cf205e4355815326850a7e560827517c62882127c1bf053e093a0eec1dd14b10a6e13f8a3b07ae09f2149c2b306a109fe02880b284eb2ff45fd870f17f109c67a58f531c023c9c1548f58849f10547fb86af064e0b8412c8836822f329469a8d5f1aca09c46b440eb94760f5c0758243022d03ae80185b3049e1774075424f816215843eb83090b662a2c5628ff706a1014605880090b66185411692eb151617841ff83fb2576151c2b080ef158a3fdc13f853104860a4c14d805101b6182a028c0b1045a093c13a8050853729c47a58f531cce3c9c7ac8035079e4fa2149c3090fae0d4213fc0b114760f5c30a92eb07f614c41218bf684fb14c41218a5084ef03fc2334271806a4fa2133cacb203e0c2c7c38b068487090c293851f1ebd095e367832306a1093618580f884870de4197424195ea2bf43908adc844f0c2434681ca842f147453241fd84aa48da066c0692201005e06680172389074e80f830b03a507a6217842b092501ce5268073149629220efcbb7176a1c745c041dd94ae1c3c52d41d794d22f8c616871317c1074e25d82191f0e0bca0e6c31d075e39a44108e6a838f095414741af9856309c38b8bde81632aa4058418d8466497205bc141044902c605880b700123b3205bc0b1016e002472e80091bee00bc040877b1fa6451478e40b1801206bc05b8009016236ec01992790ef63f4c0eb8dea81630024058886f1c9d02c61ea818d016248cc00481bd1e410636203802f13ad02c605b80b1031a00246ea418d816206340048ece831b02c40c680091c61063605880091d8203761e88c7e816302dc00480b11bf221bc78f40b181ba02dc058818d0a4649e482a9096831b00246f092790efe1ef40fc81c71a063802058c0b1031a002491983d51e4228cc793908b20aa4c5a058c0b1031b00cc004818d1bf628cc700925121fa20049639316831b00cc004818d1bd503760048e5f016e36ec06e8e4103ee0f5410a8e4f07ae33a45a985210c26399a06ec0091a2e15bc4298e4e8163127428a840704aa185406e83d5008a49b45338f8301621ffa0e3d27921fa200499f8dfb058e090a06ec2df07aa037205bc9d5016d06960c982c8816f069404780091df2397476681c7016e3a6c0c9814305923c720e3c1a500123b340478ef91cba00cc7a192510efe1e9478e81f91e3506964ea81a4838b101c62041a5801206940d7ce311d820f3c63f8ecf037a3b440d3c40720f906964ea81a5038e069a0d2c1a7001206bc16581a51cbd06be4f98e60834f069c004808f1c9e3bb493c877f0f7a00247e881f91a0608fc1218f26834f0024727927921fa20041468f20834b148c6744195807606c20c6c3cf27ce075a0bac5270a3a3d620b0c03906b9027e2ac83cf2792027a0a3c3cf20b1049628a849d21b24cfa028c20b007a014443f40c380a6030c01440f9846e2742010c4a3028e) (ReplayFast.packedGroup 6 0xd49934073955201cc20380c5051a201c42380cd0dd601ea066c28d100243f4000800925ca3992062c073001200040468e4f013f04e4146408d80023c92039c407017201cc04f808d018a032486b863d02ba08ec05b80ab146a33cc8bf8435148103260008e40818b027c0c68073013e02340478231188a151c0348c5100a1023604f80730172023471f8d15016f05f40ae823b24b228d2046c00900e6027c05b86eb07f61c3402f8e4f0466023205bce59031a3bd204fc0730a361c340048531019a027c0648aa91c95027e28d870d0192146c06284070a3639dc19d803107a201a420e85470462200404f85e10fce38ec35980b718f1033628d870d019a38fc77a83ff0dd630ac11d8640819b146c38680cd01931bac61580770e121c2c8cd870320360e1c1c08bd70d1e29c40648b1a819b031472c40c982c605ec8228001153e1f6423c8485102e30844268c18818b02b45364073880e146c0a38073012a0024062805f046234d402840c59aaa0306118805080e7146c38680090a6203043758c2b2336406c0398a708183101c28d80090182101c28d814681833bd479b808f029237cc01680c0816300047904075881e1bac3868009048a02c403a808d095208dc74240c3848a01d2058c40f019102660008de0812b0004776408d8c822f2203ac5ad00ea496a03bcc2b23362f7a03ac8490be901ce384870305a618bc80a406d8a5a47d2035c41504b208aa024cccd009101a61e882f880a30404028404b8962012a033c3fb1939006616e801880cb0fec14540618abe04ba02dc44d1e11014e021863680a3056c22c401985ce27d2004c0090f4e006436d80090f4e0064058805300a20d148ca405180a600243d3801901620184028805b00e602c400487a70032014402d805300c2105414e85b307ae0194133806680a302c400487a70032014c030805100d2019c18581ec80d310542d98b5f00d5019e2ea833f039501960e992b280c310542d98615045a09545af92bb067e0a44306828524fa072c02dc5b30abe15842e685d9024d014e5548061037a0184208805300121e9c00c80b10b66016c0278f7505fe01942e9801b037e12d4102820d0f4e01a4370806680d334d46af8d6522ea31fc652406781c2190c7f9854480cb0814106804f1eea019c01e84110b664aec85791c701c2336c03688330a86181407f8511046e497a02dc06500c2104402980090f4e006405885b314760f5c03380690baa174c0f78177096a016c25d901f00ea01dc32180b30a8a15f47f98b0b2516029203bc5d50c623dec0cb8b8e80eb0b64174821880d328ec0fa40679fe2408c07c406580c210442d98615257602c411680090f4e095468b81c703c6150410480e080c302c4032805307fe08e48ca80f50162014c032919502820ffc8a980090f4e006403090230d6614c4033806914760f5c80f927d048601d2034c0b100ca090c7eb806100da00243d38019232a014c29880410472408c37086cf069607440cd80691719019e7a58f59044a3d4a032c0090f4e006437280090f4e0064030902300ce01942ea81a70a6201da032c06700121e9c00c80612046069c298824300ca3f6a03bc24300ca06ba034c06900da09f432181c10852126203acbf917b21c5c560406780c202c410583d700a6185411680090f4e006481180db10650186058805305fd016e51d83d70166016c0304065a4fa0e041bf85c880a700243d38019016216cc2af85610b9a176409380090f4e0064028c5d90b9a16cc20a81bf031e2b1200cc0b10b66006420880510c261be41b34051816216cc028806500ed0146058806525d601440298019009e04c47ba82d9073d01960288053003202c4033806500e7013c7ba806b849a0e7a033c0b1003205e433c812280cb185411685e080a302c451d80190b66014403b81bd016200242a3806680a3014c00c8411016216cc0328053003202c402886150b9e175c0e58a1506063dd41cf40518162006403985b308224aec02880b080cb019430a826680cb16cc0e9822d04de080c8bb85e080a70064029861318ad014e00c8065037a02c403a85b300a60c3c004813f00d601dc1f485d7011a19dc33c8a3c811b0814106804f1eea104485780e1238e1194300851080d702c42d9805300d601de11b85e680d700240328019016216cc029830f00ea06f40278f7508220fa42eb80770cf24b3c843809900d501de15e91a301d2013c13c80f9249e0bb203ac0b100a601ce11b85e080a70064058800900e6104402940738b9e174409886770cf228f46bb406587ae00640de80b1147600242d98065061e01cc30a813f016628fc1c6827480e702c42d98065061e28ec2f0822d03e901960588019037a28ec004854700ca173c033c13118be34d46af8d651aee00c4290806680cb02c42b0855f003228ec2d9812707fe17740fa8d17012a071a02dca5303960c242cb8a5680a716cc95d805182462b1200cc0b1046e02c402886130bc24b542d98a8b257603bc0bc86f3268601cc02d803d00321ccc39c839900ea014c0118277085a124a029d2bb01de016c01e805300e206ec03293470c160bb404c8463020d01d604691a280b700f410681b7018642ba00cc0b100a2184c2d98a8b2576178496a81790de64d0c6388019054e45c423784750ead00660588073007a)) (q (ReplayFast.packedGroup 6 0x974000806f1c9e28ec0ff862d1f9e011483d406f80560254000806f04ba28ec1eb81ff013201dc86b8f1e813316f47608215066901de0158095000207fc51d806f0a46106404c880110060324084881f0ee23b045138d7900ed01b625a806c8193200c3b888010f4207fc01780da81334c24834407784be3a42037c00100de00ac6f5406f805600040378f22808b100c11f80450a9901be554802b0002393c0048f25081228ec0ce406983260a82015c02b108a01bc512800100d200ac04c406980562114034402b801203240a380df02ce037c01580c90002372c6dd80772615037e55480c9000236ec01a8009188e37e4690926680570f3c01593ba81932aa406480df07f6000401883d100120e8c732840924e248043ff84350dca03b470f85ad145a477473040df9552032400083d100120e8c7328e5f081249c440087ff02ca4d241788e1e8193032484590fd100200c41e8917d000200249bf8f570a564c5c7ae40c980d20324000800907a2037663f8f5081930f4409e40999b7637f4045cd2121b501be04c806980d20254031808b00d20024037820f0c420142045c08b00d2002403780df0192025401883d102b2480421a82f6811701a4004806f01be000404a8e411dfa147452f406f819201bc15185b70b6a01a425683fb001200041568d190a52022c813923080df002400080691e0201a4064809507a2000414c8e411d1214ac0a1806f041d0326034809500c62aa4034809501ba01a406440dd81ba049206fc409080e3c5a034c0df0a2e01a2045c4ad0546104c0bc406981be025401883d1055a054c00486cd000220c40348175260a20043ff90fd0fce1fdc1d883b3086a151c045929302824e6a045c00102ea00244188e611cca399c3758eff01da387a034c0091062000430c808b1cc2329403485470af5022e1e8808b0a26297a0bcc52900ca08f4842918682a702541e8815300024a047aa81c51cc5054e06f80950002054c9408e63000200c41e882991d3e4c2c3bd8fd32571054e00080952502398c9198ed281bf289406f40f7840630e206fc09501ee037c06e9281001200047a740df812a03dc00080091cc6037c09141359502398207bc095026a0f4463f80011ea203dc9dd4135800204d404a82ad0246054c732800100620f441d18409194a48fc13693bd10021ffc4018e310a8e010c3b8822d19ca086c3f482cf0b5a325490f8e611c3e104c089825082cb3254730415d84da38c20a9c0011cc5053e2a386350bc104d6940809481bf3f0c82d8418812b025406f8136811302241464131a09e087206fc13101be145c07540df81d2000409a814f01d2000415681311e3e00b42948a3b010243f4400931720f23c9c30b80de829f053c01680011e4a28ec8be414f9cb2017c7274131826202520a3c0011bfd04c65128130827f49e487e88010efe143c2aa9273207104e64fc8ec0826f00046f541318002393c0008deb10d2494a071c2b902ae038c082412f809e05b43cb819505ea0c82093c413009e0ffc05591ef21a2485c12d90d321da0794063412580023bea091c0011cbd01c601e90af00e1045e3d88a78822b484c92d4107879e2a32080c00119da3b3a061c6eb018503fe31180090c4101ce2aa807281fb0fdc03690c881f3207483040f587920f3c77640f3881621aa024c0bd20ee0122078cf2d01df000479140eb80023c7a074c0011c9d036e2aa920a819b12ec0b940c5893a052428c9264818300b499340b783f249ba058c52f036901d62878fe680e707e41ec405195520144039800900ea3da47358f0700f70e341228133215501d6004807300a201ec03a81d91002201c87e87bd25ca391c122908e80eb01cc058405180ea0634039805100123da402f8f4480df00d4037407b80023d5a028c075046201440a0844d14690146004807300ea08c403d80b700be35a402840b7988a151c9698e7c80f7351c0284077a1fa20049dd40758e1a090c2988231176501ce03b807b00e61b943f980b70cee03aa039c0c100f601dc03980cd0dd6103c03a86e501da157423e80db046e03ac0628ccd01d103ae38682d905ca19e41cf8be681b71574076870d08fa333437283fb0012190406d837117cd01d6039807700f6030406683fb00e9031672180c31c6501d62d6840f0dd60e8c28f80c500ea3a2a066c0091cde002478580cd1d52364c6c780e981da49640bf40db87f61b940768155269617841408669230d033687590072615030603d807700e6002458a8d3d016e3bbc1c68f2f0e1a103c3758e51150a02cc0b2851f21d612a40b193b70f3101ee039807700f62d542da85b70b4a08c412e82ad0a3e0304375840f00be03341d180c519be0142066c0ed1abe409a062c4a902c60752060c2310012364c028407b80e601dc69e80c080ef2aa4039870d0a62033400480db00f61bac28f8077071a3c140628e42810f021464a877680f7147c0048f631e1612745548e6f029201ec95386b30efa1e7487580f316423aa40af8109029a02f47ef8087026e0cac63840db8a3e1c347778f2f071a1bac03b40cd8e1a14c428f8073001208c406686eb1ec63cbc06d8aa91cdd036e24e86eb0a3e00d40a48af5011e382492991490efa1c4c3ce814d0316058c75440cd8e1a01dc615838320364d745388ab9051d031664a93b480f7) (ReplayFast.packedGroup 6 0x1e043d882a51f4e00449bc811e80174ac43c08217015605f4005813c81574ac43bf87b11f4e06443de8149048a133c11b8187267a0ae408c82011dce4ecc2a381f1063a09841e09175070604b412b9342812b00e402c813302ca02240ea84cf02920464100854703660c7201cc331007202540b280db02fa023c0f481ae807300242678167082a47c40559081009e00e40c081570221089e047813f02da048a0d4c4a30b5215540fc8f9d107620f442087a31f7a1efc3ca81a909a609ac18c82ab0d660e0c1a941338266054a01bc035006e02320b0c161008a089c3d8877f25ca06ba113c19320c6310a0c2c13700be049208ec16b0241038e0b5815c81bf037c0de817f00c628ec86d8a250399037e06f81850012038c113800902b22aa406e81cd01664ac43bf87810f62437c18c8ce1024e128c152811c81bf038c06f8aa90399037e24e800902b2103c0bf83a30b5a1ff43d98c950eee037c42a80dc81bf05fc0048159192a1f9412780df1a8a09462a38a3b060d093e0bf83a300120564207849d0b5a0f8c42192c90aea0472126c009044d040e4218102833b420412a830110da341203ac6b900ea1f5207ec39b0c2e3414788868701f904ce099819d011e038a099c0e300d202640bd8cf7032e04cc421810301e908f63f2820c80cb08f403240af8c7e18c42af80ae8277479409d424781063e4c8e1423b8286052409e91a102f5034e1fd815b01a61b9453a406580ca461a11cc1ed02b9078e0f1805f037108ce0e9816b03a908ae0ea805f0201089e047815900be0472112c15d00be047a007d0b1001e3f52111c08304321dfa10ed15f020d04d68af81348437072c046810109460e942068d5a8433091428787bd0f6246d41328fa70a8e278a01fc03f00dd034606880da842f04d4083800b89460a92002c1ff00160014150400b848a07fc13282a10f76002c829420f801203c2096c119008642bc7f4812d256908367e181d283d71be430b84110c1a07ac12983950d163c42105c5530aaa036a03ac0751045082635c85be840b12cc0bb4203846e35820fec5550fd507d60a28149039507be99792591a2107b692d80c882071034111401985aa0062070c41301c1001e003810283d310344ed400180021eba0f0c00103c107960008d9083c700047b641df8002319a0edc00119bd07660008d8a83af00046bf41d5800239ba0e9c0011cd907360008dbc8397000471041c7800239c20e2c0011b3107060008d92837f00046c141bd8002381a0ddc0011db906e60008f46836f00047b341b580023dba0d7c0011ddd069e0008f0a833b0004782419b8002347a0cbc0011cd1063e0008f60831b0004735418b80023daa0c2c0011c0905fe0008dec82fb000478e417b80023ca20bcc0011e5505d60008f3082cf000469e416580023cba0aec0011ed105660008e0882a700047b1414780023dc209fc0011e0d04f60008e9282730004753413780023aa209ac0011d0904c60008ea4825f0004751412980023aaa093c0011b9904960008e9a82470004745412180023d2208fc0011e8904760008df6820f000476641018002397207ac0011e8503be0008ef881d700046af40e980023d2a071c0011c05037e0008e0a81bb00046f140db80023b0a064c0011db502e60008eb8813f00046eb409980023b62046c0011c6502260008ede80df000472840458002390a015cca9000301140378009005602241e7800101ba01140378009005602240008d73079e0234407907c811b01bc1fd80b90012104c03284ad0a560a0a015c04501120234015808f00de00244ea8e4a811b00041e7806f001200ac7328cf7242a3b52044c04500de00240464045811210240228107011201142048099274603aa04cc0010132027c790409980de02e43664045808a0f3c6f38089819200ac044825d01b60264204806f001233dc093800104da4eec080811f1da103260648099079e00ac044825d01b60e8c204806f0012048c2918417100200042d6921f026a04bc70f408981b602640378009005602248ef8cf7024e03d410b8a8910021ffc3f38f791d76325475e408981b602641d1840900de0024015808f1c8a0f3c291841710021ffc3f38f791c5a16b464a921f0111036e037802b01b600e463b40db819235b401540c9813200040ae4099808a0004074809900d23b02044ce1b025e391a037c02b099e01ba038c14d024101be0778071208201bc03880011a6a00ac02780b901b63c9404490fd10020a347908f75022642bc7f483c120d2032206dc07100de00ac20493a3019335b4075406f80e20114015804f00023b0409c8f2524f201bc09f8fd103f202dc915877f0eee147429380eb047e00341f087bd1f2a3c8479387e3061a09ac0af8e91030a04a2044c02b007a000495492b11d22012407540718056133c03880e901120266841802a8113000476080891e41011600080451dd901c6022806300e1025611a80e280e300ac04c803d008a02e404a80011e3e393c69a8523009e104c8f880ab21a2336c1398071023a122453691d10c3902660228063005602e404a80e901d6148c04c83c107923b0469a85550f56076c79240998a46107c000880102623b0204acd4d008a00040318e4e80ef056c090406fa4560f74535406983f201a2022c08f005700ac09b802b012a))) (q (q (ReplayFast.packedGroup 6 0x5f2003c17b000e083c006843500de031429c8179097205d2003c1510006036c11a817b001a4e2c6bc817908fe1464563400380260034012844d155203c40ab81af034205ec01c8793000605e424e820b03f2001c897840b02f9000e209938b027a128c0a280f1035e0684105856703f201cc55b800323ce085201ccaa901e206bc0c987a50f62496c8f68165047e3ff40fe817e804b004c0d78193034200340378025027a050c06180b7041d00be226800c804b10d49a48179018a05ec67d8319022e0092009c08f02fe00bc009813d00721ec43bf8a25010201ba009c08f02fe00bc006843502ce2c54512806f089a05ec062802102f2178c0ba844f088e044c0098165219207aa012c193004900e60c9800d086a28949a4806f02f203140bd8cfb0632009694d87f900710036006806f007e06bc0128157001605fc0f881f701b608d415c810480ab09140d74025804a00fc02a813d00ba05ec0a281790a320034037806502ae058c00581af00f62abc553901f019901ee11a81a901b50176006806f007e01940d7800b02fe435c06d81f7032601ec135838d00b901ee005817f01b607dc01787b90f42082c0d54065801a01bc55480f080ab002c0bf81af001a01bc0a58055001605fc0d782c100f500fe0068a2500dd0096006806f004a28940d74025801a01bc9c58157004900e61078164804b04f40128039001a01bc01f8065046a002c03fca3b01750196006806f02ea0194078800b02fe01ee06d802f00e501960bd825d001605fc8ca86db01b614b40fb821513d900fe006806f001605fc01f8055841e03c40b2919501a100fe01c807502f500e600684df00dd0096006806f001605fc0b38b15028205140bd803f24ba0ff425682a321ae1394371834901ce02fc06890c902c9003600681af001605fc8b4817c801f050c2d68085001e1dda006c013001605fc0b2908b0efe1e94006820f001605fc1608024801b04f40b2820f001605fc845877f0f4a0034012c1fd01b500360a1803901e200340d7807d02d60594005817f005a01fc3bd877104aa08a401281750c2e491c0f88fc902f900960128179001605fc016807f0efa1e743bb8f950a3e0b0409e804305720a1a012c025058204f2012c03901e2002c0bf800d035e01440ba802d00fe1df47de87d502f608a4012815b13b9009601c80f1001605fc00681af00a205d4016807f0efa3ef43ea817b0a5200940ad805b050a408c144824080a301f40b5816504aa185c68283010b7208a47bd9246807300340d78009003b0594009c05f02f90036005817f10ea1dfc3de800d00260056132820f048a0592009c00b03fe05fa006c07d001605fc43a877f0f620974059800d002a010c06d8eb70efa1e743bb80a1014a05f40af8413082a0e940bc81651b5e169c0ba9379016205ea006c07d001605fc43a877b0efe1ec43d2877704ba02cc01685a9007205f41d28047001a092c0098165016a42042e4801d023642dc07280db055641ba00ec167162a471c8d48179145204f2006c00b02fe21d403e825d016600e43bb8f9502ce2c54006819301b600ec20a90810b92029400e90b7238e46a40bc91b3027900e603e800b02fe21d43bb8f950efe1ec412e80b3047e47b488a800d0322036c01c803b82ca0ae4111403982ce2c5420a908104b246941998039003a015404e90b7021d00e60d880a3027a057c0ad92af02f5002e01c800b0012133c037823b00160024267803b007201bc04781af01e2020c3be879d0efe1ef4287804f1fce3e742a380510416002c00484cf007201bc09e87771f2a059c0f0804f02320ae499e805325fe02d485792af02be2eba028c6b302f6014402ec0b102e9014620a82110a26016a01dc03b023236a2025c19123b64c4a005c039011e002c02581af008a069c1d184cf006a16b4028813f01da048c0a18fd520790146005808f009606bc26783fb03360ab420984ad0c4e01940bb404b801601740b284cf07f61094047805d02ca133c025814701fe014202ec04b00ba002c2d6807b02ea0e8c26792e50eee02a40c58fd501da04a2054c04b00f6002c0ba8a99099d01ee03d805c8097002c6d1805d001614bc02584cf01e2059409e92a9048a050c3bf8fcd048e030c28787b103e21acc01e91b5049613842a38191199d012e005852f00ba0fec313844305ee012c0a080a90156030e06d915f02c902ae05581a5011102ae949877f0f621ddc01a85ad026a003c0f640a9801612bc1fb8187046e01e49a1867d05d60b9433c81bf02e62c2202ec00b007213f4037802b099e0fec054808d0156110c02583f700b902ae01c800b00de133c04784fd038e03fc3668050815300e40c980a8812b071c20780c2801700e402c81330016064c0088095015301bc08a81d4812b002c01c8059026600440c9814922be0b240b24011809e023c0d78045034e052401a85ad010a1dfc3bb87b1192a2b5c09f823f082602a4077815f1d62089a005c0590266023c01c800b035e01140d38011024616b4047839d01dd0046047800b058202e2005c059026602540058011269202ac958877f0eee1ec464a82c103d902ae2d6817925621274207877f0eee1e143d88c86802300e4160808c8017025401c80590266002c0e584a30202352c081400b812a16b402c813300160004958877f0eee) (ReplayFast.packedGroup 6 0x124406384e108010126017825d055a44742be841300721bf412a82d500d6187c77386430a0613fc06b844f091d006612a802f04ba0ab42098019002a03840ce80a7011e012402785b900a20e5c14a405188260c441898f7b2706182428183d7092d013e20981770a0200e2024c41304aa029c04783eb007213fc2818397052a0f5c52e403b803a023c045800280730954306402b8a8e0ae450f401d944a0072013c08900be041a010c011030900760808021031a00440e58001003a074c2d4806f145208f2010c01d03a616a401085290002040403783c700b61acc0008031003a17140e9402184560954015825d055a008407e81c6804300740e98197002201d40e5401d95520082008c027002202b49c68151045e2912008c01d004e00240e980030aa616a400881c7000208343f6850f0412065c0aa84b3247a023412e82ad04aa1054015803918d64f340384027803a0044047822b155202b428b861b07ae28ec36a80490022089428f853117ed007600e8009011e000401380031476113486d82c1246606ea013d349003a002404780031476436c013401d803a00de03e803f0005007601d800b003a055401b801125da0974156808f07f6157437280ed050211ec23e844b0006461c6908049040a026c0ee403ba126007201bc011082605b4294813b214500769a480370002089401985ed003900de019934900fa00440008037019207ec2988243007608c45088bb305122cba01bc49d00fa00440008531048600dc00e80c10c3610d43598231029a2aca024c011028e017c0744041823a078a01dc0e3036d004600886dd007500fe0f1816b2142048201dc0d5002100e616b82e302d2187a008c0110c32185c5128001000608cc01c91b9004f009c0c740398c32185c01c81e280234d2401d8a250022074c010c00904550046001803b0002004401f818f004206ea01fc3a30002002401f92530eee1dec7e99145019227ac044403f800248cc04c4011807600440c78009006500460478001000600c401d8027001208b41128a3b002212740a4814f0639009e0018001036e009c0dc403b944a00e401d403da372000a01dc003000246e41d185bd0002065c0c6820d093a1f940798100807316f404784b90006022c1194037800200dc0ea8121040e022201bc5190002017c08092530b5a1ddc4d493788067054c02f80f4805f03ac02f80fb0381005e8b6801700a500a601991ba803b00b400e402787a600b492881491a5900960b793728047050484681f4800b03ac20981210f4e00045548101029200b4929877b0ee23f4c001929d228a0c740838547000a044c02180ef045a1fa407b8ce505da471c124400580b228ec00240218292001a00dc263020d00560b88c4a8027008c0cc90b705d9004628c8224801703ac02f81c08003004c00089d50029000601093490026005401280210002006c009800b086a000c01b801101021dfc3be87b11f7a08e455f91a10265004604781a7017205840088132804b0634001801b03aa103c000808d0026023c02280210746133c012833902650096259815500ce0252010c01b0026002c010844d02650086000801b0026023c01081d504360112010c02103ea000400d8013001610d400193af0366002c21a93af078a0872010c013011e006c0008011017100764128abe8003004c00a801326fa004c00e801b004a04cc0a48021046e004c001801b026605240058435076a151c15e858500c24ebc0d9808f01b20f049498187009e111c2278bdb0c861b3c0e185e101fe00048e386f508d100063be8fbd157e1e0400082a5023d0086001800b086a0082012cd6d002500868ba93ae803b004c9be8013003600746b68132803b072c251801300060e8c047804500360754080840d18e9006e0098009002b133c001401381be000c2268013037a037c00a8127058233ec04f83190b52064c2ad91292535005600981bd002a037c28b81cd006a050c18b40158026018c00140139552037c1fd86e500264ea4093824d01ba07340a180df07f61b949d4800902b2457c069809e8027037c12680dd001205640ef81ad002601a404f80af004e01e2009c4350a8e000c554876d0399003605781ef13ee15840c14007a6024a4a001c00301b6004c0378a1b0006036c009806f000e00540d7802f02f605941ff80f102fa0e94206800d0b4e01049c582b9027a128c10c87cc801b05f41d2801300de003421a800301b6001c0b2802f02f640c41ff80f10b4e0fa40b38b1502f214642278447003604f47ea80f88037010405e9257064a025c4144013802600540d740138036004c7e7817e8037001c0b28055002b001c00e4013800e000c06d800d011e06bc01e804f02ca16b412280130efe1ef43d882210322065401480cb027a033c0a1803b01e200540f8820280274ac4009817a800f001c00180db0036420c037401b800e002400180db001a10d403e802f02f6100495880c50efe05e4287801b009e083c21a80c502f23dd429c8175007a059c58a806d089e044c15c8643215e41dc9e182688027059c95480490279001e006844d0006036c0b38b1502f6001c0a4814500de3ec409e40078006036c003823502ae01fa003c17b000e04f4107817f0006036c006843500de4ac401680c500421dec0bc85e30ee205d402881af21ce)) (q (ReplayFast.packedGroup 5 0x240008031001a458c0ea400d8002005c0068003000e45ac004801b0111003600b800d24f2005c006819f0001005e00192e50006001c00083c70ef61dc47e98d0b01220c1a00ac0070005004e080814901e900460e4908a800f001c031400f800e03ba006c0070171002e02280078002007401680110016001c09b8009002604e409885a9010204943bf850f003a000410985c0800f002c12e82ad001e00240e08007001a0572003c00f001200740a1800b002a022400e8007000100562548163003a050c00b8000801f00740a18001001e004c01d81b702c612a400a801780060f4c00e80010f1e482418e4015807600540dd4007800e000a00ac001007606e400e81430051003e01b801c801717ac005801d00020974156802d004200340078224801b00740018013000200b403e80210286007c01f877b0ee23f4c006805f078e342c1949131063a07c4084810d021610d436685470caa00cc2518437002a08b400b401583ca008400f87771f2a1dfc3d8801d00fa00fc02681430002097401381f30346153c18d821f012604aa006c0030026008400e807d007e00040a1800d002a001c0134015803e1df47de877b1fa6007411680150bc21acc6228d4501ea4d9c0744015803a023c128400d8026007403e8003001a00548508040801b000c00680230002007400380188047104c00e807d002205040118143217604ba00cc013004d003600e800300320034183822d082600aa006c22d003a104c00080110fde1e04929801f001a04ba00fd30b003900661e98000802b078c009c41300020074008825d00120ab400c80130a5212b40129085007604e40a18003000e06ec00a80768027006430b8013001200440ed81d703b201d40e24013803a000401e8012802b104c14480152799004e00e80090032185c0008011036a063c757852524a61dec3b88013003e06ec000801d03720f3488581f12511007e00089f10371004e00480110272007400092530efa3ef492684350f3a1dfc3d2825d055a0954016801f1f063dd40af816f0312042400981bb03f6012a00cc255008e18242a180390b7216ec00c802f04ba0ab4004801d0022000400191b907a604e40a19233063a06ec2a38ee70086190c15f81cf04f60742023c0390c061c04017825d055a002400e8011011e0004001803b07ae28ec09c8143000e0c740dd81130a8e4f345b14039a23a00e47fd8255005e0974156806b007203846778009003a000401d81b90376011c8b780f08073104c01c86fd223a0954511806b005e09741568009011e0b5402b81e70afa187c02784ff0a063b9c32180491fe2197c1eb801d00fa) (q (ReplayFast.packedGroup 1 0x1c001803501ea04840028013010e047a000c007001e005c0038001020207fc00880b101d1001e00680070016005e5548014800f000c0038aa9000e) (ReplayFast.packedGroup 0 0xa8017000e04040008009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32635 : (runProg 6 (evenMask 217) (s32635,get4 s32635 0) p32635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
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
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s32635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1010,(R Z4794 u8 8),Z1010,Z1010⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5775 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2841,(R Z6855 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z3976 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1242,(R Z4897 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2263 108),Z6026,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u52 Z3063 52),Z7308,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4288,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R Z5189 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R Z6372 u104 104),Z2424,Z2424⟩,⟨Z3257,(R Z7658 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z789 16),Z4580,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1598 91),(R Z5457 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2642 u116 116),(R Z6609 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4821 u8 8),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2064,(R Z5819 u56 56),Z2064,Z2064⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6924 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4040 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5047 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6064 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3132 121),(R Z7369 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z621,(R Z4364 u22 22),Z621,Z621⟩,⟨(R u94 Z1476 94),(R Z5307 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2449,Z6469,Z2449,Z2449⟩,⟨Z3283,(R (R Z7736 u98 98) u99 99),Z3283,Z3283⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1659,(R (R Z5477 u22 22) u56 56),Z1659,Z1659⟩,⟨(R (R u52 Z2672 52) u56 56),Z6664,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1149 21),(R Z4852 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5874,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2943 121),(R Z6973 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1362 27),(R Z5090 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2335,Z6094,Z2335,Z2335⟩,⟨(R Z3182 u30 30),(R (R Z7522 u98 98) u99 99),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u94 Z1540 94),Z5331,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2525 121),(R Z6546 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3304,(R Z7767 u98 98),Z3304,Z3304⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨Z1818,(R (R Z5499 u22 22) u56 56),Z1818,Z1818⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6726,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3864,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4874 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2197 108),(R Z5997 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R Z7004 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4204,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1387 91),Z5150,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,Z6269,Z2378,Z2378⟩,⟨(R u94 Z3202 94),(R Z7545 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u16 Z727 16),Z4516,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1560 27),Z5403,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z6577 u99 99),Z2585,Z2585⟩,⟨Z3331,(R Z7805 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z970 91),(R Z4759 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R Z6820 u99 99),Z2801,Z2801⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,(R (R Z4802 u8 8) u22 22),Z1026,Z1026⟩,⟨(R u37 Z1961 37),(R Z5779 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2854,(R Z6861 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z288,(R (R Z3992 u8 8) u22 22),Z288,Z288⟩,⟨Z1246,(R Z4902 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2267 108),Z6040,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u108 Z3094 108),(R Z7334 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨(R u91 Z1424 91),(R Z5214 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6384,Z2430,Z2430⟩,⟨Z3262,(R Z7664 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4592,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1623 16),(R Z5463 u22 22),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2649 52),(R Z6619 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3433⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u94 Z1132 94),(R Z4827 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u121 Z2093 121),(R Z5848 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),Z6930,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4056,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5060,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6072 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R Z7375 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4384,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1527 94),(R Z5317 u22 22),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2462 108),Z6489,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3292,(R (R Z7742 u98 98) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R Z905 u22 22),(R Z4659 u56 56),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5481 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6669,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1163 21),(R Z4856 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u74 Z2150 74),(R Z5922 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2948 57),Z6979,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4148,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1368 27),(R Z5096 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2342,Z6099,Z2342,Z2342⟩,⟨Z3187,(R Z7529 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z686 16),Z4464,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1544 94),Z5338,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 Z2542 52),(R Z6557 u98 98),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3309,(R (R Z7774 u99 99) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z930,(R Z4720 u56 56),Z930,Z930⟩,⟨(R u52 Z1824 52),(R (R Z5505 u22 22) u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2781,(R Z6769 u98 98),Z2781,Z2781⟩,Z3570⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4882 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),Z6005,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R Z7010 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4228,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1391 91),Z5155,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z6282,Z2382,Z2382⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z761 71),Z4532,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1570 27),Z5409,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6584 u99 99),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3341,(R Z7810 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4769 u8 8) u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),(R Z5748 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,Z6828,Z2805,Z2805⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1036,(R (R Z4806 u8 8) u22 22),Z1036,Z1036⟩,⟨(R u101 Z1998 101),(R Z5785 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z6872,Z2858,Z2858⟩⟩,⟨⟨(R Z296 u69 69),(R Z4008 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1250,Z4934,Z1250,Z1250⟩,⟨(R u108 Z2271 108),Z6048,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3106 57),(R (R Z7353 u98 98) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4324 u22 22),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1428 91),(R Z5221 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6398,Z2434,Z2434⟩,⟨Z3267,Z7675,Z3267,Z3267⟩⟩,⟨⟨Z830,(R Z4608 u56 56),Z830,Z830⟩,⟨(R u94 Z1634 94),(R Z5468 u22 22),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u52 Z2656 52),(R Z6623 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1136 94),(R Z4837 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u121 Z2106 121),Z5852,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R Z6950 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z391,Z4084,Z391,Z391⟩,⟨(R (R Z1332 u10 10) u30 30),Z5078,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u101 Z2310 101),Z6080,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z7386,Z3155,Z3155⟩⟩,⟨⟨Z645,Z4412,Z645,Z645⟩,⟨(R u94 Z1531 94),(R Z5321 u22 22),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6533 u98 98) u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3296,(R (R Z7747 u98 98) u104 104),Z3296,Z3296⟩⟩,⟨⟨(R Z909 u22 22),Z4672,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1734 u38 38),(R Z5488 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6710,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1182 71),(R Z4861 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u74 Z2162 74),Z5956,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2952 57),(R (R Z6993 u98 98) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4168,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1378 91),(R Z5101 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z6246,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u94 Z3194 94),(R Z7534 u99 99),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4480,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1548 94),Z5377,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 Z2552 52),(R Z6561 u98 98),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3313,(R Z7785 u99 99),Z3313,Z3313⟩⟩,⟨⟨Z934,(R Z4738 u8 8),Z934,Z934⟩,⟨Z1831,Z5529,Z1831,Z1831⟩,⟨Z2792,Z6776,Z2792,Z2792⟩,Z3578⟩⟩,⟨⟨⟨Z188,Z3879,Z188,Z188⟩,⟨Z1233,(R Z4887 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2255 108),Z6009,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4244,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),(R Z5168 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2395,Z6289,Z2395,Z2395⟩,⟨Z3234,(R Z7646 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u71 Z770 71),Z4548,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1584 91),(R Z5432 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2595 52),(R Z6594 u99 99),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3353,(R Z7817 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z989,(R Z4778 u8 8),Z989,Z989⟩,⟨(R u101 Z1896 101),Z5759,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),(R Z6845 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u116 116),(R (R Z4810 u8 8) u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5798 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2900,Z6918,Z2900,Z2900⟩⟩,⟨⟨(R u71 Z334 71),(R Z4024 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1254,Z5005,Z1254,Z1254⟩,⟨(R u108 Z2275 108),Z6056,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3116 57),(R Z7361 u98 98),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4348 u22 22),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u16 Z2439 16),(R Z6460 u99 99),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3274,Z7681,Z3274,Z3274⟩⟩,⟨⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1645 94),(R Z5472 u22 22),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u52 Z2663 52),(R Z6628 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z4844 u8 8),Z1140,Z1140⟩,⟨Z2134,(R Z5863 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2939 121),Z6956,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4100,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z5085,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨(R u101 Z2317 101),Z6090,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R Z7504 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R Z666 u69 69),Z4432,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1536 94),Z5327,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u57 Z2499 57),(R (R Z6538 u98 98) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3300,(R Z7758 u98 98),Z3300,Z3300⟩⟩,⟨⟨Z918,Z4688,Z918,Z918⟩,⟨Z1785,(R Z5493 u22 22),Z1785,Z1785⟩,⟨(R u101 Z2738 101),(R Z6721 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u71 Z1194 71),(R Z4866 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2191 u44 44),(R Z5990 u98 98),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2956 57),(R Z6999 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4184,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1382 91),(R Z5134 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R Z6258 u99 99),Z2365,Z2365⟩,⟨Z3198,(R Z7540 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u74 Z715 74),(R Z4500 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u94 Z1552 94),Z5383,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2557 52),(R Z6568 u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3317,(R Z7790 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4747 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1878 37),Z5710,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2796,Z6800,Z2796,Z2796⟩,Z3593⟩⟩,⟨⟨⟨Z192,Z3883,Z192,Z192⟩,⟨Z1237,(R Z4891 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2259 108),Z6019,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7026,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),Z5181,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R Z6366 u99 99),Z2406,Z2406⟩,⟨Z3245,(R (R Z7652 u99 99) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z781 16),Z4564,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1591 91),(R (R Z5450 u22 22) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2604 52),(R Z6605 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z4784 u8 8) u22 22),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5771,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2837,(R Z6850 u99 99),Z2837,Z2837⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,(R (R Z4795 u8 8) u56 56),Z1016,Z1016⟩,⟨Z1958,Z5776,Z1958,Z1958⟩,⟨Z2843,(R Z6857 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3980 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1243,(R (R Z4898 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u108 Z2264 108),Z6028,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u52 Z3070 52),(R Z7310 u98 98),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z5193 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6377,Z2427,Z2427⟩,⟨Z3258,(R Z7659 u99 99),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z790 16),Z4584,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R (R Z5460 u22 22) u56 56),Z1606,Z1606⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6612 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4822 u8 8) u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z5829,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6926,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4044 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5051 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6066 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R Z7371 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z628,(R Z4368 u22 22),Z628,Z628⟩,⟨(R u94 Z1477 94),(R Z5308 u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u16 Z2450 16),Z6470,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3289 u56 56),(R (R Z7738 u98 98) u99 99),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z887,Z4644,Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5478 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6665,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3820,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1150 21),(R Z4853 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5890,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2945 121),(R Z6974 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1363 27),(R Z5092 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2336,Z6095,Z2336,Z2336⟩,⟨(R Z3183 u30 30),(R (R Z7523 u98 98) u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z673 16),Z4452,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1541 94),Z5334,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u121 Z2529 121),(R Z6547 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,(R (R Z7770 u99 99) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z925,Z4708,Z925,Z925⟩,⟨Z1819,(R Z5500 u22 22),Z1819,Z1819⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6728,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3866,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4876 u8 8),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u108 Z2200 108),(R Z5998 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),(R Z7006 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4212,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1388 91),Z5151,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,Z6270,Z2379,Z2379⟩,⟨(R u94 Z3203 94),Z7552,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u16 Z728 16),Z4520,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1564 27),(R Z5404 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6578 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3337,(R Z7806 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z971 91),(R Z4761 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5736,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,(R Z6821 u104 104),Z2802,Z2802⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1027,(R (R Z4803 u8 8) u22 22),Z1027,Z1027⟩,⟨(R u37 Z1969 37),Z5780,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2855,(R Z6862 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z289,(R Z3996 u8 8),Z289,Z289⟩,⟨Z1247,(R Z4903 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2268 108),Z6045,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3097 108),(R Z7335 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z570 16),Z4308,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1425 91),(R Z5215 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6390,Z2431,Z2431⟩,⟨Z3263,(R Z7665 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4596,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1625 16),(R Z5465 u22 22),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2650 52),(R Z6620 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z1133,(R Z4828 u8 8),Z1133,Z1133⟩,⟨(R u121 Z2096 121),(R Z5849 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),Z6931,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 Z380 71),Z4060,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u37 Z2294 37),Z6077,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3143 121),(R Z7376 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4396,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1528 94),(R Z5318 u22 22),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2464,Z6490,Z2464,Z2464⟩,⟨Z3293,(R (R Z7743 u98 98) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R Z906 u22 22),(R Z4660 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5482 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),Z6670,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3833,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u7 7),(R Z4857 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u108 Z2155 108),Z5930,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),Z6980,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4152,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1369 27),(R (R Z5098 u22 22) u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨(R u94 Z3188 94),(R Z7530 u98 98),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u74 Z702 74),Z4468,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1545 94),Z5339,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 Z2544 52),(R Z6558 u98 98),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3310,(R (R Z7775 u99 99) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z931,Z4724,Z931,Z931⟩,⟨Z1825,(R Z5506 u22 22),Z1825,Z1825⟩,⟨Z2783,(R Z6770 u99 99),Z2783,Z2783⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4883 u8 8),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2251 108),Z6006,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),(R Z7011 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨(R u91 Z1392 91),Z5156,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,Z6285,Z2388,Z2388⟩,⟨Z3219,Z7565,Z3219,Z3219⟩⟩,⟨⟨(R u71 Z764 71),Z4536,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1571 27),(R Z5412 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u98 98),(R Z6590 u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3343,(R Z7811 u104 104),Z3343,Z3343⟩⟩,⟨⟨(R u91 Z980 91),(R Z4771 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),(R Z5749 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z6839 u98 98) u99 99),Z2806,Z2806⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1037 u116 116),(R (R Z4807 u8 8) u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5787,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2887,Z6873,Z2887,Z2887⟩⟩,⟨⟨(R Z297 u69 69),(R Z4012 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1251,Z4938,Z1251,Z1251⟩,⟨(R u108 Z2272 108),Z6053,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3110 57),(R (R Z7354 u98 98) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4328 u22 22),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1429 91),Z5228,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z6454 u98 98),Z2435,Z2435⟩,⟨Z3268,Z7677,Z3268,Z3268⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4612,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1636 94),(R (R Z5469 u22 22) u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u52 Z2657 52),(R Z6624 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,(R Z4839 u8 8),Z1137,Z1137⟩,⟨Z2112,(R Z5853 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2934 121),(R Z6951 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4088,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u94 Z1344 94),Z5079,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2311 101),Z6082,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z7387,Z3158,Z3158⟩⟩,⟨⟨Z647,Z4416,Z647,Z647⟩,⟨(R u94 Z1532 94),(R (R Z5323 u22 22) u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2488,(R (R Z6534 u98 98) u99 99),Z2488,Z2488⟩,⟨Z3297,(R Z7754 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z910,Z4676,Z910,Z910⟩,⟨(R Z1735 u38 38),(R (R Z5490 u22 22) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2729 101),Z6715,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,(R Z4862 u8 8),Z1183,Z1183⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨(R u57 Z2953 57),(R Z6995 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4172,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1379 91),(R Z5111 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z6254 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,(R Z7536 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z706,Z4484,Z706,Z706⟩,⟨(R u94 Z1549 94),(R Z5378 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 Z2553 52),(R Z6562 u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3314,(R Z7786 u99 99),Z3314,Z3314⟩⟩,⟨⟨Z935,(R Z4741 u8 8),Z935,Z935⟩,⟨(R u52 Z1834 52),Z5550,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2793,(R Z6796 u98 98),Z2793,Z2793⟩,Z3579⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1234,(R Z4888 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2256 108),Z6010,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7022,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4248,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5172,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3239,(R Z7649 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R Z773 u80 80),Z4552,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z5439 u22 22) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2597 52),(R Z6596 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩,⟨⟨Z992,(R Z4781 u8 8),Z992,Z992⟩,⟨(R u101 Z1898 101),Z5760,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u56 56),(R Z6846 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u116 116),(R (R Z4811 u8 8) u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5799,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6920,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z335 71),(R Z4028 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5017 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,(R Z6061 u98 98),Z2276,Z2276⟩,⟨(R u57 Z3118 57),(R (R Z7362 u99 99) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4352 u22 22),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u21 Z1461 21),(R Z5294 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2443,(R Z6461 u104 104),Z2443,Z2443⟩,⟨Z3276,Z7685,Z3276,Z3276⟩⟩,⟨⟨(R u65 Z866 65),Z4628,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1647 94),(R Z5473 u22 22),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u52 Z2667 52),Z6653,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3813,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u94 Z1141 94),(R Z4846 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z2138 u44 44),(R Z5869 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2940 121),Z6957,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4104,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u94 Z1351 94),Z5086,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u101 Z2320 101),Z6091,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3179,Z7506,Z3179,Z3179⟩⟩,⟨⟨(R Z668 u69 69),Z4436,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1537 94),Z5328,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2511,(R (R Z6539 u98 98) u104 104),Z2511,Z2511⟩,⟨Z3301,(R Z7760 u98 98),Z3301,Z3301⟩⟩,⟨⟨Z920,Z4692,Z920,Z920⟩,⟨Z1786,(R Z5494 u22 22),Z1786,Z1786⟩,⟨(R u101 Z2740 101),(R Z6722 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3547⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨(R Z1196 u85 85),(R Z4867 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2193 u44 44),(R Z5992 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7000 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4188,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1383 91),Z5141,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R Z6261 u104 104),Z2367,Z2367⟩,⟨(R u94 Z3199 94),(R Z7541 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4504,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1554 27),Z5388,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2560,(R (R Z6569 u99 99) u104 104),Z2560,Z2560⟩,⟨Z3321,(R Z7795 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z954 27),(R Z4748 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z5714,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,Z6803,Z2797,Z2797⟩,Z3596⟩⟩,⟨⟨⟨Z193,Z3885,Z193,Z193⟩,⟨Z1239,(R Z4892 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2260 108),Z6020,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),(R Z5183 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R Z6369 u104 104),Z2414,Z2414⟩,⟨Z3246,(R Z7654 u99 99),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z783 16),Z4568,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1592 91),(R Z5451 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,(R Z6606 u104 104),Z2606,Z2606⟩,Z3375⟩,⟨⟨(R u52 Z1005 52),(R Z4787 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1939 101),Z5772,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2838,(R Z6851 u99 99),Z2838,Z2838⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,(R Z4796 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1959 37),Z5777,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,(R Z6858 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z3984 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1244,(R (R Z4900 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u108 Z2265 108),Z6037,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R Z7312 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z558 91),Z4296,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z5201,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2428,Z6378,Z2428,Z2428⟩,⟨Z3259,(R Z7661 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z793 16),Z4587,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1614 16),(R Z5461 u22 22),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6617 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4823 u8 8),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),Z5841,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2915 57),Z6927,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4048 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5053 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),(R Z6068 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),(R Z7372 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z637,Z4372,Z637,Z637⟩,⟨(R u94 Z1483 94),(R Z5313 u22 22),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u16 Z2451 16),Z6474,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R Z3290 u56 56),(R (R Z7739 u98 98) u99 99),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z898,Z4652,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5479 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z6666,Z2700,Z2700⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u21 Z1152 21),(R Z4854 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2144 108),Z5898,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1365 27),(R Z5093 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2339,Z6097,Z2339,Z2339⟩,⟨(R Z3184 u30 30),(R Z7525 u98 98),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4456 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1542 94),Z5335,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2537,(R Z6550 u98 98),Z2537,Z2537⟩,⟨Z3307,(R (R Z7771 u99 99) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z927,(R Z4712 u56 56),Z927,Z927⟩,⟨(R u52 Z1821 52),(R (R Z5503 u22 22) u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6729,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3566⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4879 u8 8) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2203 108),(R Z5999 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),(R Z7007 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4216,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1389 91),(R Z5153 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,Z6273,Z2380,Z2380⟩,⟨(R u94 Z3204 94),Z7556,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u16 Z734 16),Z4524,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1565 27),Z5405,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u116 116),(R Z6580 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3339,(R Z7807 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z973 91),(R Z4765 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z5737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z6823,Z2803,Z2803⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,(R (R Z4804 u8 8) u22 22),Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z5782,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2856,Z6869,Z2856,Z2856⟩⟩,⟨⟨(R Z294 u69 69),(R Z4000 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1248,Z4910,Z1248,Z1248⟩,⟨(R u108 Z2269 108),Z6046,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3100 u116 116),Z7340,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z582 16),Z4312,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1426 91),(R (R Z5218 u22 22) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6392,Z2432,Z2432⟩,⟨Z3264,(R Z7666 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4600,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1626 16),(R Z5466 u22 22),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2651 52),(R Z6621 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,(R Z4833 u8 8),Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z5850,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z6947,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z382 71),Z4072,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5069 u56 56),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u101 Z2304 101),Z6078,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z7383,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4404,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1529 94),(R Z5319 u22 22),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u108 Z2467 108),Z6491,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3294,(R (R Z7745 u98 98) u104 104),Z3294,Z3294⟩⟩,⟨⟨Z907,Z4664,Z907,Z907⟩,⟨Z1726,(R Z5485 u22 22),Z1726,Z1726⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6672,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3519⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3835,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u71 Z1180 71),(R Z4858 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5946,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2950 57),Z6981,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4160,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1372 27),(R Z5099 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2348,Z6237,Z2348,Z2348⟩,⟨Z3192,(R (R Z7531 u99 99) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4472,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 Z1546 94),Z5375,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2548,(R Z6559 u98 98),Z2548,Z2548⟩,⟨Z3311,(R Z7782 u99 99),Z3311,Z3311⟩⟩,⟨⟨Z932,Z4728,Z932,Z932⟩,⟨(R u52 Z1828 52),(R Z5507 u22 22),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2790,(R Z6771 u104 104),Z2790,Z2790⟩,Z3574⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,⟨Z1228,(R (R Z4885 u8 8) u56 56),Z1228,Z1228⟩,⟨(R u108 Z2252 108),Z6007,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),(R Z7013 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4236,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z5159,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,Z6286,Z2389,Z2389⟩,⟨Z3221,(R (R Z7643 u98 98) u99 99),Z3221,Z3221⟩⟩,⟨⟨(R u71 Z765 71),(R Z4540 u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1572 27),(R Z5421 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6592 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3351,(R Z7815 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z982 91),(R Z4776 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1894 101),Z5754,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2817,(R (R Z6840 u98 98) u104 104),Z2817,Z2817⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u116 116),(R (R Z4808 u8 8) u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5788,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2889,Z6882,Z2889,Z2889⟩⟩,⟨⟨(R Z298 u69 69),(R Z4016 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1252,(R Z4948 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2273 108),Z6054,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3111 57),(R Z7356 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4332 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1430 91),(R Z5243 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R Z6456 u98 98),Z2437,Z2437⟩,⟨Z3270,Z7679,Z3270,Z3270⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4616,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,(R Z5470 u22 22),Z1641,Z1641⟩,⟨(R u52 Z2661 52),(R Z6625 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1138 94),(R Z4842 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2117,Z5854,Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,⟨(R u94 (R u74 Z1345 74) 94),Z5081,(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨(R u101 Z2313 101),Z6084,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3161,(R Z7502 u98 98),Z3161,Z3161⟩⟩,⟨⟨Z660,Z4420,Z660,Z660⟩,⟨(R u94 Z1533 94),(R Z5325 u22 22),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u57 Z2490 57),(R (R Z6536 u98 98) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3298,(R Z7756 u98 98),Z3298,Z3298⟩⟩,⟨⟨Z911,(R Z4680 u56 56),Z911,Z911⟩,⟨(R Z1737 u38 38),(R Z5491 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),Z6717,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3539⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1184 71),(R (R Z4864 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2181,Z5974,Z2181,Z2181⟩,⟨(R u57 Z2954 57),(R Z6996 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4176 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R Z6256 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R Z7537 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u94 Z707 94),Z4488,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1550 94),Z5379,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u52 Z2554 52),(R Z6564 u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3315,(R Z7788 u99 99),Z3315,Z3315⟩⟩,⟨⟨Z936,(R Z4745 u8 8),Z936,Z936⟩,⟨(R u52 Z1837 52),Z5616,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2794,(R Z6797 u99 99),Z2794,Z2794⟩,Z3589⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,⟨Z1235,(R Z4889 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2257 108),Z6017,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7024,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4252,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),(R Z5174 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2403,(R Z6362 u98 98),Z2403,Z2403⟩,⟨Z3240,(R Z7650 u98 98),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z778 16),Z4556,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1586 91),(R Z5445 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2600 52),(R Z6598 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3359,Z7836,Z3359,Z3359⟩⟩,⟨⟨(R u52 Z996 52),(R Z4782 u8 8),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 Z1899 101),Z5767,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u56 56),(R Z6847 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1057 21),(R (R Z4812 u8 8) u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5805,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6922 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z343 71),(R Z4032 u8 8),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5020,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6062 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3123 57),(R Z7364 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4356 u22 22) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1467 21),Z5295,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u16 Z2444 16),(R Z6462 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3277,(R (R (R Z7733 u98 98) u99 99) u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u65 Z872 65),Z4632,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,(R Z5474 u22 22),Z1650,Z1650⟩,⟨(R (R u52 Z2668 52) u56 56),Z6654,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u85 85),(R Z4847 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z5870 u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2941 121),Z6958,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4108 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5088 u22 22),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R u101 Z2322 101),Z6092,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3180 u30 30),Z7507,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z669 u69 69),Z4440,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1538 94),Z5329,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2516 121),(R (R Z6540 u98 98) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,(R Z7761 u98 98),Z3302,Z3302⟩⟩,⟨⟨Z921,(R Z4696 u56 56),Z921,Z921⟩,⟨Z1787,(R Z5496 u22 22),Z1787,Z1787⟩,⟨Z2753,(R Z6723 u104 104),Z2753,Z2753⟩,Z3550⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1201,(R Z4869 u8 8),Z1201,Z1201⟩,⟨(R Z2194 u44 44),(R Z5994 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7001 u99 99) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4192,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1384 91),(R Z5144 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R Z6262 u104 104),Z2376,Z2376⟩,⟨(R u94 Z3200 94),(R Z7543 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4508,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u27 Z1558 27),(R Z5399 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2561,(R (R Z6570 u99 99) u104 104),Z2561,Z2561⟩,⟨Z3322,(R Z7796 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4753 u8 8) u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),Z5716,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2798,Z6805,Z2798,Z2798⟩,Z3613⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1240,(R Z4893 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2261 108),Z6021,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7029,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R Z5187 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,(R Z6370 u104 104),Z2415,Z2415⟩,⟨Z3251,(R Z7655 u99 99),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z784 16),Z4572,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1596 91),(R Z5453 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2633,(R Z6607 u104 104),Z2633,Z2633⟩,Z3376⟩,⟨⟨(R u52 Z1007 52),(R Z4789 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1940 101),Z5773,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,(R Z6853 u99 99),Z2839,Z2839⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1021,(R (R Z4801 u8 8) u22 22),Z1021,Z1021⟩,⟨(R u37 Z1960 37),Z5778,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2853,(R Z6860 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z287,(R Z3988 u8 8),Z287,Z287⟩,⟨Z1245,(R Z4901 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2266 108),Z6038,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3090 108),Z7314,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z560,(R Z4300 u56 56),Z560,Z560⟩,⟨(R u91 Z1423 91),(R Z5213 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z6380,Z2429,Z2429⟩,⟨Z3260,(R Z7662 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z796 16),Z4588,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1616 16),(R Z5462 u22 22),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2646 u99 99),(R Z6618 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4826 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2076 57),(R Z5847 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2917 57),Z6929,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4052,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5058 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),(R Z6070 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R Z7374 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4380,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),(R Z5315 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2455 16),Z6482,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3291,(R (R Z7740 u98 98) u99 99),Z3291,Z3291⟩⟩,⟨⟨(R Z904 u22 22),Z4656,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5480 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z6668,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1161 21),(R (R Z4855 u8 8) u56 56),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5918 u99 99),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2947 57),Z6977,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4140,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1367 27),(R Z5095 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2341,Z6098,Z2341,Z2341⟩,⟨Z3186,(R Z7528 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z680,Z4460,Z680,Z680⟩,⟨(R u94 Z1543 94),Z5337,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2541,(R Z6552 u98 98),Z2541,Z2541⟩,⟨Z3308,(R (R Z7773 u99 99) u104 104),Z3308,Z3308⟩⟩,⟨⟨Z929,(R Z4716 u56 56),Z929,Z929⟩,⟨Z1822,(R (R Z5504 u22 22) u56 56),Z1822,Z1822⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6730,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3569⟩⟩,⟨⟨⟨Z179,Z3873,Z179,Z179⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4880 u8 8),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R Z2222 u99 99),(R Z6000 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),(R Z7008 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4220,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1390 91),Z5154,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z6274,Z2381,Z2381⟩,⟨Z3205,Z7558,Z3205,Z3205⟩⟩,⟨⟨(R Z750 u7 7),Z4528,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u27 Z1566 27),(R Z5408 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6582 u99 99),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3340,(R Z7809 u104 104),Z3340,Z3340⟩⟩,⟨⟨(R u91 Z977 91),(R Z4766 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),(R Z5747 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z6826,Z2804,Z2804⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z4805 u8 8) u22 22),Z1032,Z1032⟩,⟨(R u37 Z1972 37),(R Z5783 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,Z6871,Z2857,Z2857⟩⟩,⟨⟨(R Z295 u69 69),(R Z4004 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1249,Z4914,Z1249,Z1249⟩,⟨(R u108 Z2270 108),Z6047,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,Z7342,Z3105,Z3105⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4320 u22 22),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),(R Z5219 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6393,Z2433,Z2433⟩,⟨Z3265,Z7673,Z3265,Z3265⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4604,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1628 u30 30),(R Z5467 u22 22),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2655 52),(R Z6622 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1135 94),(R (R Z4834 u8 8) u56 56),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u121 Z2102 121),Z5851,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),(R Z6949 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z385 71),Z4080,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1331 u10 10),(R Z5073 u22 22),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2307 101),Z6079,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),Z7385,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4408 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u94 Z1530 94),(R Z5320 u22 22),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 Z2473 108),Z6492,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3295,(R (R Z7746 u98 98) u104 104),Z3295,Z3295⟩⟩,⟨⟨(R Z908 u22 22),Z4668,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1733 u38 38),(R Z5487 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6681,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1181,(R Z4859 u8 8),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5954,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2951 57),(R (R Z6992 u98 98) u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4164,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1377 27),(R Z5100 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),Z6238,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u94 Z3193 94),(R Z7533 u99 99),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u74 Z704 74),Z4476,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1547 94),Z5376,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2551,(R Z6560 u98 98),Z2551,Z2551⟩,⟨Z3312,(R Z7784 u99 99),Z3312,Z3312⟩⟩,⟨⟨Z933,Z4732,Z933,Z933⟩,⟨(R u52 Z1830 52),(R Z5508 u22 22),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2791,Z6773,Z2791,Z2791⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1232,(R Z4886 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2254 108),Z6008,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7014 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4240 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R Z5161 u56 56),Z1394,Z1394⟩,⟨Z2392,Z6288,Z2392,Z2392⟩,⟨Z3233,(R (R Z7644 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u71 Z768 71),Z4544,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1580 91),(R Z5424 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R Z6593 u99 99),Z2594,Z2594⟩,⟨Z3352,(R Z7816 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z985,(R Z4777 u8 8),Z985,Z985⟩,⟨(R u101 Z1895 101),Z5755,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,(R Z6842 u98 98),Z2824,Z2824⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u116 116),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5796,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2894,Z6883,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z331 71),(R Z4020 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1253,Z4988,Z1253,Z1253⟩,⟨(R u108 Z2274 108),Z6055,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3112 57),(R Z7359 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4344 u22 22),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1446,Z5276,Z1446,Z1446⟩,⟨Z2438,(R Z6458 u99 99),Z2438,Z2438⟩,⟨Z3271,Z7680,Z3271,Z3271⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4620,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u94 Z1643 94),(R Z5471 u22 22),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u52 Z2662 52),(R Z6626 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1139 94),(R Z4843 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2122,(R Z5857 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2938 121),Z6954,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u74 Z1347 74),Z5082,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2316 101),Z6089,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3170,(R Z7503 u99 99),Z3170,Z3170⟩⟩,⟨⟨(R Z665 u69 69),Z4428,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1534 94),(R Z5326 u22 22),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u57 Z2493 57),(R (R Z6537 u98 98) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3299,(R Z7757 u98 98),Z3299,Z3299⟩⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨Z1773,(R Z5492 u22 22),Z1773,Z1773⟩,⟨(R u101 Z2734 101),Z6719,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1193 71),(R Z4865 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨(R u57 Z2955 57),(R Z6998 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4180,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1381 91),Z5120,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),(R Z6257 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3197 94),(R Z7538 u99 99),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4492,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u94 Z1551 94),Z5381,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2555 52),(R Z6566 u98 98),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3316,(R Z7789 u99 99),Z3316,Z3316⟩⟩,⟨⟨(R u27 Z941 27),(R Z4746 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z5689 u56 56),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2795,(R Z6798 u104 104),Z2795,Z2795⟩,Z3591⟩⟩,⟨⟨⟨Z191,Z3882,Z191,Z191⟩,⟨Z1236,(R (R Z4890 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u108 Z2258 108),Z6018,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7025,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4256 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z5180,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2404,(R Z6364 u98 98),Z2404,Z2404⟩,⟨Z3241,(R Z7651 u98 98),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z780 16),Z4560,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1590 91),(R Z5448 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2601 52),(R Z6600 u99 99),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3372,Z7841,Z3372,Z3372⟩⟩,⟨⟨Z1001,(R Z4783 u8 8),Z1001,Z1001⟩,⟨(R u101 Z1901 101),(R Z5770 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2834,(R (R Z6848 u99 99) u104 104),Z2834,Z2834⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4813 u8 8),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5814,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),(R Z6923 u99 99),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u71 Z346 71),(R (R Z4036 u8 8) u56 56),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5038 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2281 37),(R Z6063 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3124 57),(R Z7367 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z618,(R Z4360 u22 22),Z618,Z618⟩,⟨(R Z1470 u30 30),(R Z5299 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u16 Z2445 16),(R Z6464 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3280,(R (R Z7735 u98 98) u99 99),Z3280,Z3280⟩⟩,⟨⟨(R Z878 u85 85),(R Z4636 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1657 u80 80),(R Z5475 u22 22),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6662,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3475⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3816,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1148,(R Z4849 u8 8),Z1148,Z1148⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5871 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),(R Z6972 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4112,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1353 74),(R Z5089 u22 22),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,Z6093,Z2329,Z2329⟩,⟨(R Z3181 u30 30),Z7509,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z670 u69 69),Z4444,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1539 94),Z5330,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2523 121),(R Z6545 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,(R Z7766 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨Z1788,(R Z5497 u22 22),Z1788,Z1788⟩,⟨(R (R Z2774 u38 38) u56 56),Z6725,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3551⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3863,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1206,(R (R Z4872 u8 8) u56 56),Z1206,Z1206⟩,⟨(R Z2195 u44 44),(R Z5996 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),(R Z7003 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4196 u22 22),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1385 91),Z5148,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z6264 u104 104),Z2377,Z2377⟩,⟨Z3201,(R Z7544 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,(R (R Z6572 u99 99) u104 104),Z2574,Z2574⟩,⟨Z3326,(R Z7803 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z967 91),(R Z4755 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1883 37),(R Z5734 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,(R Z6819 u98 98),Z2800,Z2800⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3891,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1241,(R (R Z4894 u8 8) u56 56),Z1241,Z1241⟩,⟨(R u108 Z2262 108),Z6022,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3052,Z7034,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z554 91),Z4284,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z5188 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z6371 u104 104),Z2418,Z2418⟩,⟨Z3252,(R Z7657 u99 99),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z787 16),(R Z4576 u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1597 91),(R Z5454 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6608 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3378⟩,⟨⟨(R u52 Z1008 52),(R Z4793 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1941 101),Z5774,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2840,(R Z6854 u99 99),Z2840,Z2840⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32635 ok32635)
