import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s15750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (node (lf 134702591025301) (lf 129750962896976) (lf 134702591025301) (lf 134702591025301)) (lf 64328208785445) (lf 11678081070)) (node (node (lf 82814444134824463330082835) (lf 129754385448992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 288263915149099036) (lf 62129856929895) (lf 1144021518205829148)) (node (node (lf 10537353364) (lf 129749620490248) (lf 10537353364) (lf 10537353364)) (lf 387352453672615942) (lf 2023639) (lf 1035923581135798318)) (node (node (lf 11745419427) (lf 90168543707168) (lf 11745419427) (lf 11745419427)) (lf 16711950551) (lf 3391763) (lf 1135030264486920288))) (node (node (node (lf 1335435) (lf 1135023665873649748) (lf 1335435) (lf 1335435)) (lf 1466519) (lf 16040911015) (lf 17046790270)) (node (node (lf 7822122132367603810436) (lf 12013142084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139101174472877) (lf 9372022478413690945710) (lf 107213927809064)) (node (node (lf 122606218043535) (lf 738668409583337486) (lf 122606218043535) (lf 122606218043535)) (lf 1794243) (lf 2072701) (lf 1080962875944468532)) (node (node (lf 7114014766) (lf 1071978764487606304) (lf 7114014766) (lf 7114014766)) (lf 8255168603) (lf 3408183) (lf 1135043458626453624))) (node (node (node (lf 11074183301) (lf 666610813599121422) (lf 11074183301) (lf 11074183301)) (lf 8120639513) (lf 1974441) (lf 1008889888743620632)) (node (node (lf 31338296188937) (lf 129750358917200) (lf 31338296188937) (lf 31338296188937)) (lf 12953575611) (lf 2056437) (lf 1116999921246863400)) (node (node (lf 53330676293657) (lf 6051225691885624573972) (lf 53330676293657) (lf 53330676293657)) (lf 6375989263) (lf 140204578824415) (lf 954870336271843392)) (node (node (lf 131404458745999) (lf 103358791188540) (lf 131404458745999) (lf 131404458745999)) (lf 53332690034719) (lf 3424613) (lf 11678351406))) (node (node (node (lf 1171595) (lf 81371847065620) (lf 1171595) (lf 1171595)) (lf 8254873627) (lf 68727060930661) (lf 864776899690758172)) (node (node (lf 2214830107) (lf 4563664904) (lf 2214830107) (lf 2214830107)) (lf 4362543137) (lf 16712114389) (lf 136350985707640)) (node (node (lf 450388552522678276) (lf 1071938082557263892) (lf 450388552522678276) (lf 450388552522678276)) (lf 5704933397) (lf 70926889590897) (lf 1117009268907638868)) (node (node (lf 483379) (lf 130849266335812) (lf 483379) (lf 483379)) (lf 6510338081) (lf 3539315) (lf 138550948364346)))) (node (node (node (node (lf 548899) (lf 8265006119719660945432) (lf 548899) (lf 548899)) (lf 134702322458773) (lf 13134604253569890156580) (lf 12886040640)) (node (node (lf 10403111059) (lf 8590909472) (lf 10403111059) (lf 10403111059)) (lf 106115557187765) (lf 69826438291503) (lf 878297595452440606)) (node (node (lf 1302559) (lf 1071986461069115400) (lf 1302559) (lf 1302559)) (lf 745551) (lf 2040053) (lf 1116999921649516590)) (node (node (lf 1384489) (lf 103362683437088) (lf 1384489) (lf 1384489)) (lf 2040021) (lf 3490073) (lf 1117018065000661092))) (node (node (node (lf 1597603) (lf 9372026976508780085344) (lf 1597603) (lf 1597603)) (lf 2023591) (lf 1974503) (lf 711652313336627224)) (node (node (lf 7822230220957885309060) (lf 130853897093188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100905971869) (lf 8657969263) (lf 878300894658461736)) (node (node (lf 999903581552459926) (lf 78070694838286) (lf 999903581552459926) (lf 999903581552459926)) (lf 1925259) (lf 8389500989) (lf 1135014320561684532)) (node (node (lf 15839109284) (lf 90165322743844) (lf 15839109284) (lf 15839109284)) (lf 14967070875) (lf 3359035) (lf 1144052856904466556))) (node (node (node (lf 2617319431) (lf 135799215751182) (lf 2617319431) (lf 2617319431)) (lf 16711622837) (lf 893035) (lf 1134990678310223896)) (node (node (lf 101165338640532) (lf 130849870561360) (lf 101165338640532) (lf 101165338640532)) (lf 12819325103) (lf 2007157) (lf 107214062059566)) (node (node (lf 432380750814478360) (lf 81369229426708) (lf 432380750814478360) (lf 432380750814478360)) (lf 16040714383) (lf 1148555360443547838) (lf 1026927930309902400)) (node (node (lf 130854635823246) (lf 999902477678067772) (lf 130854635823246) (lf 130854635823246)) (lf 140202833862871) (lf 3457383) (lf 16107536496))) (node (node (node (lf 42884040613894) (lf 84667764465690) (lf 42884040613894) (lf 42884040613894)) (lf 855787295844221082) (lf 139104396091621) (lf 963856091493089308)) (node (node (lf 33537051025429) (lf 90165322481672) (lf 33537051025429) (lf 33537051025429)) (lf 106115624304824) (lf 16980549813) (lf 139649520590974)) (node (node (lf 125906229469349) (lf 84670985535514) (lf 125906229469349) (lf 125906229469349)) (lf 14295916693) (lf 70926889525313) (lf 1008923973604081750)) (node (node (lf 1532083) (lf 122052099571782) (lf 1532083) (lf 1532083)) (lf 8657838113) (lf 3506553) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 8855247889082935050268) (lf 1204357) (lf 1204357)) (lf 93696104730989123072213014) (lf 16443613413) (lf 15033983072)) (node (node (lf 29139004497941) (lf 90167940087844) (lf 29139004497941) (lf 29139004497941)) (lf 139100906021045) (lf 132507192058031) (lf 1008893187278503966)) (node (node (lf 34636831121423) (lf 8781343811501069385742) (lf 34636831121423) (lf 34636831121423)) (lf 1695949) (lf 8389615707) (lf 837768496066019380)) (node (node (lf 2751766537) (lf 8590491680) (lf 2751766537) (lf 2751766537)) (lf 16711950489) (lf 3375401) (lf 1135033563021803622))) (node (node (node (lf 2483101701) (lf 5369126920) (lf 2483101701) (lf 2483101701)) (lf 3825639465) (lf 1892521) (lf 107213927677976)) (node (node (lf 2080563219) (lf 7986610246) (lf 2080563219) (lf 2080563219)) (lf 1564735) (lf 8657969233) (lf 878307491728326696)) (node (node (lf 18144022470681) (lf 1062927584633339918) (lf 18144022470681) (lf 18144022470681)) (lf 5436465223) (lf 1139548161054703804) (lf 1008908580441292858)) (node (node (lf 385063) (lf 90165322760228) (lf 385063) (lf 385063)) (lf 8389402653) (lf 3359063) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 98415820800014) (lf 4764917767) (lf 4764917767)) (lf 12416524441) (lf 876643) (lf 756690508633669660)) (node (node (lf 405355854314045467) (lf 78067473170440) (lf 405355854314045467) (lf 405355854314045467)) (lf 17114325167) (lf 8121131061) (lf 107215270019136)) (node (node (lf 811043) (lf 846758099175309332) (lf 811043) (lf 811043)) (lf 61579094270030) (lf 70927023841377) (lf 1116998270033264704)) (node (node (lf 7583834153) (lf 1062952873400860732) (lf 7583834153) (lf 7583834153)) (lf 140202699579551) (lf 3441009) (lf 102266661453876))) (node (node (node (lf 927837190347636870) (lf 12013043744) (lf 927837190347636870) (lf 927837190347636870)) (lf 1548349) (lf 139104127393965) (lf 1026927927893983260)) (node (node (lf 2214830101) (lf 4698177544) (lf 2214830101) (lf 2214830101)) (lf 1597507) (lf 9298276040562678857908) (lf 837765197531136046)) (node (node (lf 8412526037914533249156) (lf 84667764604954) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 52232641470535) (lf 70926620958785) (lf 1135024763170685014)) (node (node (lf 33538930286629) (lf 122054381387846) (lf 33538930286629) (lf 33538930286629)) (lf 7181475939) (lf 3441023) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 783720904437121064) (lf 1204359) (lf 1204359)) (lf 1515671) (lf 1892455) (lf 16644137080)) (node (node (lf 3099179118368320012292) (lf 103362079621180) (lf 3099179118368320012292) (lf 3099179118368320012292)) (lf 106115557138605) (lf 9372026984762366017710) (lf 1134993976845107230)) (node (node (lf 87421577519247) (lf 78070023454734) (lf 87421577519247) (lf 87421577519247)) (lf 1679499) (lf 17114816747) (lf 954870335466537012)) (node (node (lf 12416524453) (lf 122052099571744) (lf 12416524453) (lf 12416524453)) (lf 745555) (lf 3424565) (lf 1135039056821846128))) (node (node (node (lf 565253) (lf 8590352392) (lf 565253) (lf 565253)) (lf 4362543129) (lf 2040037) (lf 837753102903230488)) (node (node (lf 1253401) (lf 8590909510) (lf 1253401) (lf 1253401)) (lf 4228341807) (lf 958563) (lf 1035920282600914984)) (node (node (lf 53328528793625) (lf 1071934784022380558) (lf 53328528793625) (lf 53328528793625)) (lf 6375989319) (lf 2089087) (lf 1135009370007896122)) (node (node (lf 7449468943) (lf 1062939679261327396) (lf 7449468943) (lf 7449468943)) (lf 68176164110364) (lf 3539287) (lf 11544018974))) (node (node (node (lf 13194743562244) (lf 98416223059988) (lf 13194743562244) (lf 13194743562244)) (lf 67624193466427) (lf 16040943843) (lf 783712106397941788)) (node (node (lf 8043618171440365453450) (lf 81369229328392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4362592289) (lf 7852564533) (lf 123158389948512)) (node (node (lf 55528088969251) (lf 81369229738004) (lf 55528088969251) (lf 55528088969251)) (lf 3320801289020732096530) (lf 70927023808577) (lf 1144019867797536832)) (node (node (lf 7516717102) (lf 129749620408388) (lf 7516717102) (lf 7516717102)) (lf 9371950412022486253726) (lf 3391859) (lf 138550545711156))) (node (node (node (lf 1812111379) (lf 12013142048) (lf 1812111379) (lf 1812111379)) (lf 68723570860085) (lf 9298240007368015970476) (lf 1116999920441557020)) (node (node (lf 4093911069) (lf 122052099489800) (lf 4093911069) (lf 4093911069)) (lf 1859779) (lf 974935) (lf 954870335063883822)) (node (node (lf 3154452519) (lf 84670985928730) (lf 3154452519) (lf 3154452519)) (lf 15101255893) (lf 3449251) (lf 1080987068958376032)) (node (node (lf 93091568025198314593337364) (lf 1062971565098647632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 59930162520133) (lf 13087522846) (lf 131956697071716))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (node (lf 103915996881045) (lf 130850474541136) (lf 103915996881045) (lf 103915996881045)) (lf 13134604257418382426180) (lf 13087653934)) (node (node (lf 10134659219) (lf 130849266098208) (lf 10134659219) (lf 10134659219)) (lf 558481542260146204) (lf 69826572574823) (lf 756691608145297438)) (node (node (lf 12617752730) (lf 130849266335752) (lf 12617752730) (lf 12617752730)) (lf 459410047710543878) (lf 2039929) (lf 1035935128356700206)) (node (node (lf 11745419399) (lf 103358656905248) (lf 11745419399) (lf 11745419399)) (lf 1843413) (lf 3490067) (lf 1144037459983581280))) (node (node (node (lf 1597579) (lf 1080987067414872160) (lf 1597579) (lf 1597579)) (lf 1564839) (lf 1108016365720846502) (lf 17047249022)) (node (node (lf 7822230220957885309074) (lf 7986610244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 139101174472861) (lf 1974385) (lf 783718703467708456)) (node (node (lf 122608365592719) (lf 846754799835119630) (lf 122608365592719) (lf 122608365592719)) (lf 1925315) (lf 8658067565) (lf 1080971125033140276)) (node (node (lf 7114014754) (lf 122054381387808) (lf 7114014754) (lf 7114014754)) (lf 6376087579) (lf 3424567) (lf 1144050654123114616))) (node (node (node (lf 1105927) (lf 693632411363393550) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 2039977) (lf 1080947482781679640)) (node (node (lf 10330428900450345598996) (lf 135805524607056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12953575599) (lf 2056439) (lf 1134999474403246120)) (node (node (lf 288248520107065368) (lf 693635711039127572) (lf 288248520107065368) (lf 288248520107065368)) (lf 7449731087) (lf 140203773386943) (lf 1008911878976176192)) (node (node (lf 104465350049934) (lf 103359462277180) (lf 104465350049934) (lf 104465350049934)) (lf 69825364418591) (lf 3457381) (lf 12081004596))) (node (node (node (lf 1269899) (lf 84665818152986) (lf 1269899) (lf 1269899)) (lf 94905178124558541550665754) (lf 61579966890084) (lf 878307490923020316)) (node (node (lf 33537319477275) (lf 4697882632) (lf 33537319477275) (lf 33537319477275)) (lf 8657575969) (lf 16712114357) (lf 136352529481848)) (node (node (lf 99517413499043) (lf 81372451045396) (lf 99517413499043) (lf 99517413499043)) (lf 46734814781461) (lf 70926889590881) (lf 1135023667417153620)) (node (node (lf 417827) (lf 8590590020) (lf 417827) (lf 417827)) (lf 70925010329633) (lf 3375481) (lf 123158187999296)))) (node (node (node (node (lf 297256268312133636) (lf 954857689472204828) (lf 297256268312133636) (lf 297256268312133636)) (lf 9002857885867424759972) (lf 13134604257418382180388) (lf 13087801408)) (node (node (lf 14161207443) (lf 90164651515940) (lf 14161207443) (lf 14161207443)) (lf 106115557187757) (lf 4132570630350539702318) (lf 810734803673841694)) (node (node (lf 18144022454287) (lf 129750962896904) (lf 18144022454287) (lf 18144022454287)) (lf 876623) (lf 2039993) (lf 1135002772938129454)) (node (node (lf 2751782949) (lf 5369266208) (lf 2751782949) (lf 2751782949)) (lf 16711852185) (lf 3359007) (lf 1135032463510175844))) (node (node (node (lf 7158066364012550996100) (lf 78068748238856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653869361316282518) (lf 16175128745) (lf 756688309610414104)) (node (node (lf 1237015) (lf 135805658841156) (lf 1237015) (lf 1237015)) (lf 139100905906333) (lf 7584211025) (lf 837761898996252712)) (node (node (lf 999903581552459918) (lf 1071934784022282254) (lf 999903581552459918) (lf 999903581552459918)) (lf 8634058124478226382986) (lf 139105067180221) (lf 1144021519816441908)) (node (node (lf 15839232173) (lf 1062939679261229092) (lf 15839232173) (lf 15839232173)) (lf 16846119067) (lf 3440955) (lf 11543969816))) (node (node (node (lf 4764803079) (lf 738668407637180430) (lf 4764803079) (lf 4764803079)) (lf 12953526441) (lf 7449960547) (lf 1135014318682636312)) (node (node (lf 1269787) (lf 8590590003) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 8389599349) (lf 107214464712756)) (node (node (lf 1335331) (lf 738671708118220820) (lf 1335331) (lf 1335331)) (lf 61579094270030) (lf 1148553160883421374) (lf 1035935129564659776)) (node (node (lf 4362461225) (lf 1062952873400778812) (lf 4362461225) (lf 4362461225)) (lf 123710025162911) (lf 3506535) (lf 16644407416))) (node (node (node (lf 96217938911367) (lf 98417296834592) (lf 96217938911367) (lf 96217938911367)) (lf 1126004373065261234) (lf 132507057823917) (lf 963877533110681628)) (node (node (lf 4093878299) (lf 90168543707144) (lf 4093878299) (lf 4093878299)) (lf 12953567420) (lf 16443547861) (lf 139651064365182)) (node (node (lf 6641602578041397330052) (lf 6936714446720102334490) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16443416725) (lf 70926889394241) (lf 1080981567642140758)) (node (node (lf 1466531) (lf 129749620490310) (lf 1466531) (lf 1466531)) (lf 70925010214945) (lf 3416479) (lf 139650862661696)))) (node (node (node (node (lf 1335429) (lf 8855274910680699322396) (lf 1335429) (lf 1335429)) (lf 1515699) (lf 15906676901) (lf 15302418532)) (node (node (lf 46731190542357) (lf 135800692539428) (lf 46731190542357) (lf 46731190542357)) (lf 103916399599773) (lf 140203907735727) (lf 1080950781316562974)) (node (node (lf 52229017165839) (lf 738668406630514702) (lf 52229017165839) (lf 52229017165839)) (lf 1679555) (lf 8255135803) (lf 864790093830291508)) (node (node (lf 3825541129) (lf 5369282592) (lf 3825541129) (lf 3825541129)) (lf 2039961) (lf 3457321) (lf 1144040762276560998))) (node (node (node (lf 4630585349) (lf 12013142024) (lf 4630585349) (lf 4630585349)) (lf 3825639449) (lf 16712081637) (lf 783709907374686232)) (node (node (lf 5838725143) (lf 130853897093190) (lf 5838725143) (lf 5838725143)) (lf 4362592315) (lf 13577380161132323242064) (lf 954870334661230632)) (node (node (lf 35736342749213) (lf 1071934784022298638) (lf 35736342749213) (lf 35736342749213)) (lf 6376005711) (lf 139105000128700) (lf 1035930178205564986)) (node (node (lf 516143) (lf 1062939679261245476) (lf 516143) (lf 516143)) (lf 8389304349) (lf 3408215) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 1062947927880466446) (lf 10134610055) (lf 10134610055)) (lf 9150449853405299277976) (lf 1007723) (lf 878294296783290396)) (node (node (lf 405355854179819538) (lf 78070023307272) (lf 405355854179819538) (lf 405355854179819538)) (lf 17114325151) (lf 8389566565) (lf 116559776407636)) (node (node (lf 11208532131) (lf 81369229721620) (lf 11208532131) (lf 11208532131)) (lf 7516979281) (lf 70927023841345) (lf 1116999922857476160)) (node (node (lf 4295344168) (lf 1071960072789819452) (lf 4295344168) (lf 4295344168)) (lf 9371954918371161194702) (lf 3457393) (lf 105565196386356))) (node (node (node (lf 927837191354310794) (lf 16576446496) (lf 927837191354310794) (lf 927837191354310794)) (lf 35738222026805) (lf 9298240007368016167116) (lf 1035913685531148316)) (node (node (lf 33537319477269) (lf 5369266184) (lf 33537319477269) (lf 33537319477269)) (lf 565315) (lf 991351) (lf 878304193596047406)) (node (node (lf 8412526040113556504708) (lf 84667764621338) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12618104422856248672278) (lf 70926084087873) (lf 1135024766928781398)) (node (node (lf 33538661720085) (lf 1071986461069115462) (lf 33538661720085) (lf 33538661720085)) (lf 6778806307) (lf 13087473688) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 7084333443002902364200) (lf 1335431) (lf 1335431)) (lf 2023609) (lf 61029808365639) (lf 16644595832)) (node (node (lf 3099287206958400159748) (lf 135802303152188) (lf 3099287206958400159748) (lf 3099287206958400159748)) (lf 106115557138589) (lf 8855513644349823500462) (lf 1135014319085289502)) (node (node (lf 122606218076311) (lf 78070694543374) (lf 122606218076311) (lf 122606218076311)) (lf 1695939) (lf 17114816731) (lf 1008905281906409524)) (node (node (lf 101166412513444) (lf 129749620490272) (lf 101166412513444) (lf 101166412513444)) (lf 1007707) (lf 3473717) (lf 1135039060579942512))) (node (node (node (lf 2483200005) (lf 12013535240) (lf 2483200005) (lf 2483200005)) (lf 8120705081) (lf 16711983273) (lf 864774700667502616)) (node (node (lf 13745439023113) (lf 122052099571763) (lf 13745439023113) (lf 13745439023113)) (lf 4228341791) (lf 958547) (lf 1035935127954047016)) (node (node (lf 53330676293663) (lf 78073916162062) (lf 53330676293663) (lf 53330676293663)) (lf 7449731143) (lf 70927023726687) (lf 1135014320964337722)) (node (node (lf 3154436111) (lf 1071946878650286116) (lf 3154436111) (lf 3154436111)) (lf 68175761408028) (lf 3514795) (lf 131951999451166))) (node (node (node (lf 21990836584452) (lf 98416223354900) (lf 21990836584452) (lf 21990836584452)) (lf 4094124059) (lf 16846282987) (lf 878297595318222876)) (node (node (lf 8043618172539877081226) (lf 81372450553864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4362575905) (lf 7852433461) (lf 125357413204068)) (node (node (lf 55528894308389) (lf 1071938082557181972) (lf 55528894308389) (lf 55528894308389)) (lf 8043744303020015894674) (lf 70927023743073) (lf 1144021520621748288)) (node (node (lf 7516717096) (lf 8590508100) (lf 7516717096) (lf 7516717096)) (lf 1843297) (lf 3424627) (lf 105565599039546))) (node (node (node (lf 5570207763) (lf 7986610208) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 9298226494919463764140) (lf 1134992877333479452)) (node (node (lf 237589) (lf 129749620408328) (lf 237589) (lf 237589)) (lf 46184119418884) (lf 2040055) (lf 963877534318641198)) (node (node (lf 6912548903) (lf 1071941382300352538) (lf 6912548903) (lf 6912548903)) (lf 1761493) (lf 3514795) (lf 1117015862219309152)) (node (node (lf 93091568007182266614972436) (lf 1071978764487606352) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 55531981545509) (lf 11275427880) (lf 136355548954736))))) (node (node (node (node (node (lf 286727) (lf 7084252369413516525592) (lf 286727) (lf 286727)) (lf 134702859460773) (lf 13134604257418382426148) (lf 13087703092)) (node (node (lf 10403094675) (lf 8590352416) (lf 10403094675) (lf 10403094675)) (lf 558479892791328796) (lf 69826572574767) (lf 878294296917508126)) (node (node (lf 103364630364308) (lf 8590589960) (lf 103364630364308) (lf 103364630364308)) (lf 459414445757054982) (lf 13872528070710259515448) (lf 1080959577409585198)) (node (node (lf 15503581351) (lf 103359462211616) (lf 15503581351) (lf 15503581351)) (lf 16711950549) (lf 3375385) (lf 1144037463741677664))) (node (node (node (lf 1335443) (lf 1135030262943416416) (lf 1335443) (lf 1335443)) (lf 1564823) (lf 15504023721) (lf 702645114081869848)) (node (node (lf 7822230218758660702340) (lf 16576544836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996946589) (lf 7584211053) (lf 878297596123529256)) (node (node (lf 855771350710796430) (lf 846754799969337358) (lf 855771350710796430) (lf 855771350710796430)) (lf 1925339) (lf 70926889492541) (lf 1116999922052169780)) (node (node (lf 130304812884133) (lf 129750962896928) (lf 130304812884133) (lf 130304812884133)) (lf 14967070931) (lf 3506487) (lf 1144050657881211000))) (node (node (node (lf 1006706695) (lf 78068748386318) (lf 1006706695) (lf 1006706695)) (lf 12416622761) (lf 1117024664420122792) (lf 1080971123154092056)) (node (node (lf 10268893333) (lf 130849266335795) (lf 10268893333) (lf 10268893333)) (lf 12953575583) (lf 2056371) (lf 1135014319756378152)) (node (node (lf 432363708182921240) (lf 846758097832902676) (lf 432363708182921240) (lf 432363708182921240)) (lf 16040845519) (lf 1148555360443678942) (lf 1008913531800387648)) (node (node (lf 130854635823270) (lf 103362683502652) (lf 130854635823270) (lf 130854635823270)) (lf 4649011904371877330974) (lf 3359079) (lf 12886310976))) (node (node (node (lf 1171471) (lf 846761396367941658) (lf 1171471) (lf 1171471)) (lf 138001394393243) (lf 68177238007914) (lf 954848892238331932)) (node (node (lf 2214830107) (lf 5368971272) (lf 2214830107) (lf 2214830107)) (lf 106115624304824) (lf 16980549861) (lf 138550008963196)) (node (node (lf 99517413531813) (lf 84667093221402) (lf 99517413531813) (lf 99517413531813)) (lf 7852433477) (lf 70926889590849) (lf 1144030862913814612)) (node (node (lf 417811) (lf 1071986461069115460) (lf 417811) (lf 417811)) (lf 8657838161) (lf 3408249) (lf 131954281152576)))) (node (node (node (node (lf 1106053) (lf 1008900885000749084) (lf 1106053) (lf 1106053)) (lf 9002857885867424759956) (lf 15906676963) (lf 14228676692)) (node (node (lf 1220629) (lf 90165322604580) (lf 1220629) (lf 1220629)) (lf 106115557187741) (lf 4649083970763082022958) (lf 864777999202385950)) (node (node (lf 52229017165851) (lf 130850474541064) (lf 52229017165851) (lf 52229017165851)) (lf 876635) (lf 8523849851) (lf 1135014320159031342)) (node (node (lf 2751782921) (lf 129749620391968) (lf 2751782921) (lf 2751782921)) (lf 2040033) (lf 3440927) (lf 1144039662764933220))) (node (node (node (lf 73733) (lf 12012748808) (lf 73733) (lf 73733)) (lf 1515577) (lf 2040039) (lf 878294296514854936)) (node (node (lf 2080579607) (lf 5369282611) (lf 2080579607) (lf 2080579607)) (lf 9298023808194401697948) (lf 8657969261) (lf 878304193193394216)) (node (node (lf 999903581552427150) (lf 78070694854670) (lf 999903581552427150) (lf 999903581552427150)) (lf 1933517) (lf 139104664527037) (lf 864793392365174842)) (node (node (lf 129754989961380) (lf 1071946878650187812) (lf 129754989961380) (lf 129754989961380)) (lf 8389402709) (lf 3506491) (lf 11544002588))) (node (node (node (lf 1543626759) (lf 846754799298174990) (lf 1543626759) (lf 1543626759)) (lf 12953526425) (lf 8255299691) (lf 1144021517937393688)) (node (node (lf 32437673631771) (lf 12013535312) (lf 32437673631771) (lf 32437673631771)) (lf 17114325179) (lf 8121131109) (lf 107214867365946)) (node (node (lf 303139) (lf 846758098370002964) (lf 303139) (lf 303139)) (lf 6443114574) (lf 70927023841401) (lf 1080969473014235200)) (node (node (lf 7583686697) (lf 103362683519036) (lf 7583686697) (lf 7583686697)) (lf 140202833862863) (lf 3375473) (lf 16912842876))) (node (node (node (lf 783713206178758790) (lf 103358119960608) (lf 783713206178758790) (lf 783713206178758790)) (lf 9224227824150620029082) (lf 139104396091565) (lf 1008892087766876188)) (node (node (lf 237595) (lf 103358791122952) (lf 237595) (lf 237595)) (lf 12953567416) (lf 16443547829) (lf 810743599766863918)) (node (node (lf 8412526040113757855906) (lf 738675006653104154) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 134154714497172) (lf 70926621089889) (lf 1080981571400237142)) (node (node (lf 1466515) (lf 130849266335814) (lf 1466515) (lf 1466515)) (lf 1843422) (lf 3359103) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 8265006121918684200988) (lf 1597573) (lf 1597573)) (lf 1564857) (lf 16443547813) (lf 16107266160)) (node (node (lf 46732801155093) (lf 103359462211635) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021037) (lf 140203773452463) (lf 1080971123556745246)) (node (node (lf 86441664369572614550798358) (lf 846754799298019342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1794253) (lf 17114833147) (lf 878307492533633076)) (node (node (lf 10920724715757726105608) (lf 129749620408352) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1117015867253227672) (lf 3375413) (lf 1117024658312331376))) (node (node (node (lf 172037) (lf 7986610184) (lf 172037) (lf 172037)) (lf 8120639541) (lf 1974501) (lf 810731505138958360)) (node (node (lf 14429708439) (lf 8590508083) (lf 14429708439) (lf 14429708439)) (lf 4362592287) (lf 16175194349) (lf 1008898684836642856)) (node (node (lf 53328528793629) (lf 78073916080142) (lf 53328528793629) (lf 53328528793629)) (lf 7449747535) (lf 139105000063164) (lf 1080966174479351866)) (node (node (lf 385039) (lf 90168543985700) (lf 385039) (lf 385039)) (lf 68176164110420) (lf 3473751) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 98415821193230) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 16040960235) (lf 94568470110236)) (node (node (lf 6862900449933387776138) (lf 78070694395912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1581121) (lf 8389566517) (lf 117660831809622)) (node (node (lf 15235063971) (lf 1062930883168206868) (lf 15235063971) (lf 15235063971)) (lf 5839167571) (lf 70927023808625) (lf 1135012668542779456)) (node (node (lf 61576946499624) (lf 103362683600956) (lf 61576946499624) (lf 61576946499624)) (lf 8265145767599913156766) (lf 3482023) (lf 123157382692916))) (node (node (node (lf 7600842271574514024582) (lf 12013060128) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 68723839311931) (lf 9298240007368016167084) (lf 1080949681804935196)) (node (node (lf 4093911069) (lf 8590491656) (lf 4093911069) (lf 4093911069)) (lf 581699) (lf 1040503) (lf 864786795295408174)) (node (node (lf 8412526040113757855876) (lf 1062934181703188506) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14967038163) (lf 4759827492747350900800) (lf 1026943869671735392)) (node (node (lf 64325524299813) (lf 129750962896966) (lf 64325524299813) (lf 64325524299813)) (lf 8634112179769926238370) (lf 10470121500) (lf 138553498501216)))) (node (node (node (node (lf 1597575) (lf 1135012670757371968) (lf 1597575) (lf 1597575)) (lf 1564851) (lf 13208400242012121219110) (lf 16912572540)) (node (node (lf 117110136316053) (lf 1071960072789655603) (lf 117110136316053) (lf 117110136316053)) (lf 139101174472885) (lf 9372026984762365821102) (lf 1144021518340046878)) (node (node (lf 105014032031887) (lf 1062927584633028622) (lf 105014032031887) (lf 105014032031887)) (lf 1925327) (lf 17114816699) (lf 1026919680415924276)) (node (node (lf 3892690978) (lf 130849266335776) (lf 3892690978) (lf 3892690978)) (lf 745499) (lf 3522869) (lf 1144046256076603504))) (node (node (node (lf 4630683653) (lf 8590909448) (lf 4630683653) (lf 4630683653)) (lf 3825541145) (lf 2040049) (lf 954846693215076376)) (node (node (lf 18143619768329) (lf 129749620490291) (lf 18143619768329) (lf 18143619768329)) (lf 8523341883) (lf 811091) (lf 1080956278874701864)) (node (node (lf 35736342732825) (lf 1062927585975828494) (lf 35736342732825) (lf 35736342732825)) (lf 5302181903) (lf 115457138711704186634747966) (lf 1144021520219095098)) (node (node (lf 7449468943) (lf 90168544067620) (lf 7449468943) (lf 7449468943)) (lf 68176164061212) (lf 3375461) (lf 11544100904))) (node (node (node (lf 21991843241990) (lf 81369229582356) (lf 21991843241990) (lf 21991843241990)) (lf 8254890043) (lf 1941613) (lf 810733704162213916)) (node (node (lf 1286173) (lf 84667093172232) (lf 1286173) (lf 1286173)) (lf 8657575997) (lf 16980582645) (lf 131952939196528)) (node (node (lf 234209173339127812) (lf 999880487445594132) (lf 234209173339127812) (lf 234209173339127812)) (lf 1744981) (lf 70927023743041) (lf 1026937272601968724)) (node (node (lf 1466419) (lf 122052099571780) (lf 1466419) (lf 1466419)) (lf 6510338129) (lf 3473779) (lf 123157785346106))) (node (node (node (lf 1812127763) (lf 16576544800) (lf 1812127763) (lf 1812127763)) (lf 35738221977629) (lf 9298240007367613317292) (lf 1135014318951071772)) (node (node (lf 499741) (lf 8590508040) (lf 499741) (lf 499741)) (lf 54980212441092) (lf 2089207) (lf 1008901983371526190)) (node (node (lf 6912598055) (lf 90164517175328) (lf 6912598055) (lf 6912598055)) (lf 14430150809) (lf 3547567) (lf 1117015865977405536)) (node (node (lf 103916265447589) (lf 122054381387856) (lf 103916265447589) (lf 103916265447589)) (lf 64328745918533) (lf 1409163) (lf 138554572243056))))) (node (node (node (node (node (lf 286739) (lf 8264843990133075312664) (lf 286739) (lf 286739)) (lf 134702859460757) (lf 13134568224772871192612) (lf 13087752250)) (node (node (lf 14161191059) (lf 12013535264) (lf 14161191059) (lf 14161191059)) (lf 558481542260097052) (lf 69826438324327) (lf 107213927727134)) (node (node (lf 12617752724) (lf 122054381387784) (lf 12617752724) (lf 12617752724)) (lf 3763523143490421145606) (lf 1693419988264583224) (lf 1080971124630487086)) (node (node (lf 8486285992611741450374) (lf 1062952873400696864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101239449) (lf 3408153) (lf 1080989264223535204))) (node (node (node (lf 1597587) (lf 8855446067257749012544) (lf 1597587) (lf 1597587)) (lf 2023615) (lf 16712081639) (lf 878287699444989976)) (node (node (lf 7822230220957683957892) (lf 129754385449028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971885) (lf 70926084202577) (lf 810740301231980584)) (node (node (lf 999886538786652302) (lf 846754800640425998) (lf 999886538786652302) (lf 999886538786652302)) (lf 1794187) (lf 8658067517) (lf 1135006071473012788)) (node (node (lf 12617883812) (lf 846766895268331556) (lf 12617883812) (lf 12617883812)) (lf 16846151899) (lf 3522871) (lf 1144052853146370172))) (node (node (node (lf 1543577607) (lf 98415820406798) (lf 1543577607) (lf 1543577607)) (lf 12416622745) (lf 7449976939) (lf 1116999920173121560)) (node (node (lf 12416393365) (lf 130853897093200) (lf 12416393365) (lf 12416393365)) (lf 17114341567) (lf 9224480056518695862450) (lf 1144021519011135528)) (node (node (lf 432380750814494748) (lf 81368424120340) (lf 432380750814494748) (lf 432380750814494748)) (lf 14966972559) (lf 1148555360443678910) (lf 1026926277485690944)) (node (node (lf 130853629116558) (lf 103359462293564) (lf 130853629116558) (lf 130853629116558)) (lf 140202833862875) (lf 3408231) (lf 15033794656))) (node (node (node (lf 42882966872070) (lf 84667093377050) (lf 42882966872070) (lf 42882966872070)) (lf 138001528610971) (lf 68177238007908) (lf 954870333855924252)) (node (node (lf 1946378261) (lf 8590196744) (lf 1946378261) (lf 1946378261)) (lf 106115624304824) (lf 16980549845) (lf 138551552737404)) (node (node (lf 125905692598437) (lf 84667764310042) (lf 125905692598437) (lf 125905692598437)) (lf 5704818709) (lf 70926889525345) (lf 1144030866671910996)) (node (node (lf 1482931) (lf 129750962896964) (lf 1482931) (lf 1482931)) (lf 6510223393) (lf 3449251) (lf 136352327729216)))) (node (node (node (node (lf 1138821) (lf 1135001674567352348) (lf 1138821) (lf 1138821)) (lf 9002857884217955877012) (lf 15369789605) (lf 15033524320)) (node (node (lf 46730922074131) (lf 98417297195044) (lf 46730922074131) (lf 46730922074131)) (lf 103916399665325) (lf 140203907735783) (lf 963857191004717086)) (node (node (lf 18144022421519) (lf 666610812324053006) (lf 18144022421519) (lf 18144022421519)) (lf 58280156708930) (lf 8389615723) (lf 1144021519413788718)) (node (node (lf 3825541157) (lf 130849266237472) (lf 3825541157) (lf 3825541157)) (lf 1843353) (lf 3490079) (lf 1117019164512288870))) (node (node (node (lf 1409359877) (lf 90163376324616) (lf 1409359877) (lf 1409359877)) (lf 4362543157) (lf 16711999657) (lf 94568201674776)) (node (node (lf 5838675991) (lf 12013142086) (lf 5838675991) (lf 5838675991)) (lf 9298023808194401632412) (lf 7584194641) (lf 864783496760524840)) (node (node (lf 8191210140077751713934) (lf 999877188910628878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1695823) (lf 139105000128748) (lf 963872584167505978)) (node (node (lf 1433647) (lf 90168543969316) (lf 1433647) (lf 1433647)) (lf 6510256157) (lf 3547567) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 98415820718094) (lf 4764852231) (lf 4764852231)) (lf 16711688377) (lf 909419) (lf 711654512359882780)) (node (node (lf 405340461017030674) (lf 129754385612908) (lf 405340461017030674) (lf 405340461017030674)) (lf 12819226783) (lf 8121131093) (lf 105564660129856)) (node (node (lf 319523) (lf 846758098504220692) (lf 319523) (lf 319523)) (lf 7516856398) (lf 70927023841393) (lf 1080971125838446656)) (node (node (lf 7583834159) (lf 999902477678149692) (lf 7583834159) (lf 7583834159)) (lf 140202833862815) (lf 3408241) (lf 105564793733166))) (node (node (node (lf 927828394254614662) (lf 103366105989152) (lf 927828394254614662) (lf 927828394254614662)) (lf 1126004372998078618) (lf 139104127590573) (lf 1008913529384468508)) (node (node (lf 4093878299) (lf 103359462211592) (lf 4093878299) (lf 4093878299)) (lf 12953551032) (lf 16443416757) (lf 878300895061114926)) (node (node (lf 8412490009117514285188) (lf 846761397710192666) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1761367) (lf 70926621089857) (lf 1117010368419266646)) (node (node (lf 1482805) (lf 8590590022) (lf 1482805) (lf 1482805)) (lf 6913040483) (lf 3383707) (lf 126458870415456)))) (node (node (node (node (lf 1138823) (lf 8855301932278463594524) (lf 1138823) (lf 1138823)) (lf 1515687) (lf 1099008066820260004) (lf 16107724912)) (node (node (lf 46732801187861) (lf 103366106153020) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 9372026984762366017742) (lf 1116999920575774750)) (node (node (lf 86441664369572614550765582) (lf 78069889237006) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1925325) (lf 16980598971) (lf 954862086377865268)) (node (node (lf 11342766245) (lf 8590508064) (lf 11342766245) (lf 11342766245)) (lf 778331) (lf 3391797) (lf 1117024662070427760))) (node (node (node (lf 303109) (lf 16576544776) (lf 303109) (lf 303109)) (lf 4362543145) (lf 16175112361) (lf 878300893584719896)) (node (node (lf 7895918115861830975622) (lf 12013535302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523358271) (lf 16175186156) (lf 1008913530189774888)) (node (node (lf 35736342749209) (lf 1062927584633421838) (lf 35736342749209) (lf 35736342749209)) (lf 5436465167) (lf 139104597409980) (lf 1116999922454822970)) (node (node (lf 909359) (lf 999889283538616356) (lf 909359) (lf 909359)) (lf 52782598619164) (lf 3490135) (lf 131951865233436))) (node (node (node (lf 180157179838382084) (lf 81367283269652) (lf 180157179838382084) (lf 180157179838382084)) (lf 4228358203) (lf 15906726115) (lf 107213927710748)) (node (node (lf 8043492070650799079562) (lf 81368558239752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4362592317) (lf 7852564565) (lf 123156846174304)) (node (node (lf 1351717) (lf 81372450947092) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 70927023808609) (lf 1135014321366990912)) (node (node (lf 7516569640) (lf 5369282628) (lf 7516569640) (lf 7516569640)) (lf 9371954918371161129118) (lf 3359091) (lf 131953475846196))) (node (node (node (lf 1204243) (lf 5369126944) (lf 1204243) (lf 1204243)) (lf 33539064504349) (lf 8855504637150434525356) (lf 1080971123422527516)) (node (node (lf 270365) (lf 5369282568) (lf 270365) (lf 270365)) (lf 1728707) (lf 974951) (lf 878307492130979886)) (node (node (lf 1368103) (lf 1071941381092147226) (lf 1368103) (lf 1368103)) (lf 14967038103) (lf 3416479) (lf 1080987065200279648)) (node (node (lf 93091568025198314593337380) (lf 130850474541126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1876069) (lf 13087506460) (lf 139653010145376)))) (node (node (node (node (lf 1204363) (lf 1008922876307046484) (lf 1204363) (lf 1204363)) (lf 1466535) (lf 16040911075) (lf 16913031292)) (node (node (lf 6641530511650192507012) (lf 5369266227) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557073053) (lf 9372026984762097385646) (lf 94569275416616)) (node (node (lf 122606218076303) (lf 78073915768846) (lf 122606218076303) (lf 122606218076303)) (lf 1695883) (lf 9372081034554964132026) (lf 1035935128759353396)) (node (node (lf 7113916450) (lf 8590589984) (lf 7113916450) (lf 7113916450)) (lf 6376087635) (lf 3359031) (lf 1144046259834699888))) (node (node (node (lf 4630814725) (lf 16576937992) (lf 4630814725) (lf 4630814725)) (lf 8120639529) (lf 16712081577) (lf 963853892469833752)) (node (node (lf 18143619751945) (lf 129754385449040) (lf 18143619751945) (lf 18143619751945)) (lf 4228243487) (lf 111830139851395718072385586) (lf 1080971124227833896)) (node (node (lf 53328528777241) (lf 693635708623208468) (lf 53328528777241) (lf 53328528777241)) (lf 7449862223) (lf 115457138711704186634616894) (lf 954868683447631936)) (node (node (lf 131403384938639) (lf 8781713118765142343716) (lf 131403384938639) (lf 131403384938639)) (lf 1826911) (lf 3391845) (lf 123156577386536))) (node (node (node (lf 21991843241988) (lf 98416223453204) (lf 21991843241988) (lf 21991843241988)) (lf 4228341787) (lf 68726792478821) (lf 837755301926486044)) (node (node (lf 18143888236565) (lf 84667764260872) (lf 18143888236565) (lf 18143888236565)) (lf 70922862567457) (lf 16712114405) (lf 131954482970736)) (node (node (lf 450381955452911620) (lf 1062930883168305172) (lf 450381955452911620) (lf 450381955452911620)) (lf 5704933445) (lf 70927023611969) (lf 1080980471888609364)) (node (node (lf 434227) (lf 129749620490308) (lf 434227) (lf 434227)) (lf 8657838175) (lf 3506547) (lf 131953878499386))) (node (node (node (lf 5570256915) (lf 122052099334176) (lf 5570256915) (lf 5570256915)) (lf 68723839311925) (lf 1957999) (lf 1144000076588236828)) (node (node (lf 103914386186389) (lf 122052099571720) (lf 103914386186389) (lf 103914386186389)) (lf 450406146856468484) (lf 2023655) (lf 1008913530592428078)) (node (node (lf 11745435815) (lf 90165322481696) (lf 11745435815) (lf 11745435815)) (lf 1843415) (lf 3383707) (lf 1135030260728823904)) (node (node (lf 101716973625493) (lf 1071986461069115472) (lf 101716973625493) (lf 101716973625493)) (lf 59930162274341) (lf 1597612) (lf 139654083887216))))))
set_option maxRecDepth 524288 in
private def p15750 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb4415884f30a0e178c2bf859f042205e430041dd802e049c28a84fd09e609bc2a3854908fe123c24983bf079212ec120813f03ba0ae4159c1e10e5a072c37841dd80c61abc35586a30d061ae40f082b3026e05f4108859f0b4615fc2bc85850b1a030c08a808d019a04042fa4017824e128c28a85210af60e5427e8a33079229cc163826f077e151c24784bb027e090423f82b903ba077c00b82430b490ae627984bd0e021ccc0bc82b90c8112f6279817b0a0e178c2bf859f0b621714108841d097a0dcc39782bb0d1d169627986ed0e2205e415c81e10c81164e2f785e28af7132426684d10a6614bc14e84690e3912ee279862b0c5218cc31c863f047e05e415c81e1016608442cf85a50afe15ec2f185b70a0e12ec1b940b5816a164a281c4f30a05164e2b3861d0aca1822235c5d50b2502d605a85fc830f024c52b412780c601841e78126802f13f400f80170a8e15243108187079e2922137c06303d2147413740b58156007c00780b505320a7c04f846b0c6a189452b8097070618f2235c00f003e02d414c829f013e159c235865104d219ec2b086748ca31c9c2b0872088d7003c00f8299053e027c14582c714e611ac1768a4f0c921974327c0fb14ad192612084f303be134413486590cbe193c0bc82b9015a1906108859f0a6b15fc281c5e30a0d11ae007801f06f7027c13bc6a70ca209a60488a56816b0b1c2b38277016a1b0c2b082690d7909de32485610c8609a61348104816b159c163837b016a09a612182e6827f02bc056868e816b04141348179027e02bc05682770ac21dac05a869286f701840e1821705cd09a638285610e15041608281aa827f08fc13484f300c61ce40f082b90422167c2bf85950bc6040c09f87990e4219d42658279012207e209fc23f09e6158439384d10a0d0416010800f08d605c40d340ab8ace008400780ab0d6a190436b823f020a1a4409f8a5914e20b1c53986fd02f20dec0d581a705ce11ac121817086f71dfc2658a5909e609c414c829f0516297c336873103be024415c8a1903f104fe36b81050c821ad4010801f001e145409f87430ade1ddc23685350a5e298c53084e50e3619b404f81710eea02440ad8940827f0a84260853309d22992082ca770f061554535837b0eed02ae2b3856d0ac6155c0558395020a29d437482a1027d0e56361869f0d7a0dee150893e820b159c2b181050c3909de05780ad0ee202d434c41058156159c2b680630042003c28a837b0dba0a8413484c114de14cc082873508de13a433a81710f0e1c8413b815b12d50dee05582c709fa14542a385670a060dec1ca84e7096a14ba1bdc0ab058e13f428a85470ace0dec36984b509811b4e53082a10da60ebc32a40ab8ace15c42ab856d003e003c52c86cf0e9a1abc3ac846d047e145429a82ab14c6027c05547698eb215c43c143d585a60dd41ea4691815e02b43b480b50d2129de53a87830a9a1dfa53ac5630aae1e9a539c06114d1061e0108017091e124c0c34a7194e21ddc2b1879894e315842b6877e8e731ce42b087349283018c076894092d7018c4b54a6789fa130428a8a6692d703b44b54a6f803e003c28a853309ce13a40524a6d8eee15543c14a6185460aac530420f83ce083a535c5570ab21d0a534c493038d09a603181e904d1299e25a854694cb008400781a708de05c209fc79d127e1ba2095c13f025524fe23681aa827f15b42ab85710eb21b3c3a6851508da14c2055c27100c6018438986cf0eb218ec33081df09a20a54048813f0e5a07e449f8597019a15dc346858705a6049405580c294c70a741538a618d9e15c436b4a5f8e36158c3934a5d8a0e07dc52dca510bc92966095877f0aca1d0a095c5630ae21d52093c127044a04aa52bc0630b1102d616980b494ab13a42994a538a2a14ca277c2c705d909a61608268825f13bc14e8532816b018c03080b5025d17262da85d50b91175e2bf85d7097d29462f58596949f086410a806300c20492523c51d0a9128e62bf859f0421285e2f785c48c43008400b85470a92124c2478377148d183e0618211142e16122b3c5670bf5174e2ea85d28acf28e42b3860f0c4129362b9855b0eb11886304855d0c41186615181028c1f18842a7861d14a20baa2b3ca3909460ca418c8a4d058e293c30c860f0a16142421c856705ce1874150851508ee14ba262c4c50455294615085fc94430b1c5104a4f871a1862526ca391497074430447518ea215cc3bd4a49816e08aa523c1870455162607680f7127d0f462bd8588825f0f440974a0f83d2283a522c1e909fa14742634a43843a131a520c1e7041528fe1018170947b14542974a0f8a3a283a51dc1a9053205c251cc615087a186251bc55f0e9928d622484648a6f17bc2d841c98a2a151a0e3c1c7044607220a9c153030d130629b84c10a690bbe0f4826885d70bbc10a82ea94670b1c2a44a318f461dec2af8750945f01840384a2d85e60ffc01f82fc945706e40344a2987520caa513c03702bd289601f81910096016a511c44f036e067a510c24d05d9287e1b984bf0b6628762f585d8943712942314a198422165450bc5ef0b3d2856027806894230b4c28a8a1094270d541b94a1189fa0f3c2a44a0f859a09ba136c2cd0a3a09b2506c34900e9282e27e8495141306142114a0787de1012502c3ef0839) (q (ReplayFast.packedGroup 6 0x6ac3e645a7842216bc2d345a5804a02922cec59d13d6167e25889f48b3b12b425789ee8b2f01841d4811f0b2d166629189c4897b018c25e426d83d209b22cbc0d7003201ba28dc51b0561164e18485270b1f0fa41dc458b842e071202fc5290b15017602e833100be274418584650662274429189d48b1b176425f458b8a4e280225dc01b02dd038e16e899e80bf017419c83310616017c1bd89f880bf017419e83310616017c1bd893680bf017419880e305b60cbc02f805d0662038c16d81ab05d61304294881c872b16ec2c740e386160dec4cd405f83b206bc0398109023e25d407183090729017625d858b1396148c4e6400180be000402e458b8976149c4fa8529097509ae0f4826a8aff116c22c84c680e70184039457d85b6051a2bdc1ab02dd15e608481468aef05c40ff822a8acf06dc0ec4549804e0caa2a2c0b9014114d617c84c68a030f7c1dc44cf83fe0292264c1af033d12ee25d830b08ca27aa25dc4c9061611941f384ba8993265c185846507ca12ea25ec0850752035a25dc9cb061203f41dc449586161192206c50109fa0f621e9c50109fa0f4a1eac02d00b5077607081dc872b096c068437b8a521192194c1ed03d600aa193c19102b90c7e01c82fa863305ec50242b987ce0d4a159c4fd059a291a158c4fd0a9109de0a68a2684df0b1c12782ec84c70784066826284d30784131424184320854092420b8bde17b20fcc22505d9077603c80ce830f0e74067417f867a013c03341698bce166208bc095025d02d62f785a880470b3c0e1400f816a003c031838f022e040401140b58706003a011c64f0be900864a380e11285007e20684c6802f296c097400f82d2003c00f831f002e05a4007818709f6137421780230652008421d83f500c202d424d82d102fd003e00782a102d21b7400782a103ba1b842b686d683bb110c00b412b83be134409541bb858a0bb20bfc17f038505a62208016825713cc11a8a5c816b14542a38a430a2a0c9c18f80b507aa151a007c017025610fc00784e914a6003c00b81e7048a13a410581650dd21b842ab86d68257005c00781e7048a13a4105816902ca0ca418c84770981003e00b8443001d02ae168849a801f005c0078187049606ec095877b0ab602ac3d1412b802e003c0c3824b025506ee00b800f030e092c3ca812b815604aa0c3c1870eee1e542b8874c830f1d440c3856d0e85061e2b785710eed003e00b8021001e061c111893f042a066c21b8172830f299c17581dd146104ae536856d0aae1e7200fc12b0e86007c3c1412b949a28dc3ce40ab858e0b9a00fc55d0eed005e2b381bb015615c400b801f030e07e4273812a83f31cfc1d78660803f06ec2b3801f002e02ac2b886af0ada1d340fc8a630e2507e6138823f09e6077c26885070d9e179423685770b2e07dc0ab81a8802f159c05581bb002e28842ab82eb05421ba2082c4f3099e284c28385930b6102ae0dd801f002e159c0fc82690f0615543bb8105037602ac0fc41058482041436b4269849a0b1c174824185421b5a0fcc567003e1ad40ee87430ade1ddc0e58a730df9077653587688377005c2b3801f14b2288453b418780c6040a09fc57d0b3904be0ef81f8816b13f428a854481570a74175401f871e005e2b380ab002e02d400f812f0a9a1872097c38300c604043b287a7076619fa00fc567002e02d4055801f001e04fc3d385650eb204bc031801f001e027c081829f0dd104fe2b380b50156018c00f800f0ab215343aa813f013e040c14f86e4827f007c007812f87060284093c29b05d502d605a812704de0baa093c0b5024e17d40dd813f025e09a40c341bb816a02ac00f800f024e0e0c050413f83ce0a7412184e9041904be1c180aa824f018c30c40b5802e02ac2b380b50706045e031801f001e028405282a9020502d60dd806302021564327867e802f159c05580b5002e018c09381170c561abc163812f14de0ba4081824304ed04be315801f001e0a8c14e837a822f159c05580b5002e045c1e783bf0792049c09781bb027e29ba0ddc0630202193c330413f827e1c4c15386ce827f007c00781ef013e0aac367412f8a2a007c00782b1027e09040dd84e7025e14cc34582a30542027c0ee42b18a2a0b1c031826f14de0ba4081853304861894273863514ae025c31e426f854218ba120c0ad070606ea0eec2690ca906ee28a84fd058e151c23f826f047e007c00781dd05460a7405081870376077c2688269092a12f433941dd858e1454279806314de0ba408185330486132428385e30afe16c40c382690cca284c33441bb80c6040414e8649030f1c5c0c3865c824f15bc30a41178a2a13f4519854905620b3416982d1022e06ec093863b0ade190a0ddc6af0ade1af2093c0ad0482049c272852f08de1b3c2b786dc824f13cc0dd856f0e5a1bd40938746837713cc39a87050f0e049e0f08179099a190208bc68d0ade1a4a00bc515002e132426684cf0a5e11a41c1875c802f005c093851509fa13cc0ee82b1059a0b441ca8545077e0f24159862b0d5e1aac3518683048204fc0f081370a6a162c2cf811703760842159c51509fa07741ca854507920b4416682b1002e049c279823f0566141c2f1857f0b3e0ae431486330c7e05e405982108573145427e85450792049c09f82b8872b150c1f642b9847e) (ReplayFast.packedGroup 6 0x258237ac413062d1bc607b83b88ddb0cc44ad46e9839e051a347c2330d1d183e05985c08b53047c06d425d84ba16a211ec045066e01a4033805b0d5e02b415f8179047a183a372c04b00b101260248a388b4b01042d281728dc312c41a946dd817e052236bc18d0c811b4e28385bf0bc915262a480d88d9f0cd4361c4ab069d009602080a5004a05c2129c2eb04a50c0619e83008d7b0cdc1a646b9879e0b4c2a546b58fae1f9413987de8d5f00cc02c44bf866e01a209fc13f097d141626885048d5700e417d46a789fe13f424b46a38062011402d42fd85e60bf22d0c4af06a111f62528464830f03b40c3447581f60eda180c04f060111ae0258300865311ac2d0419582f6065218bc475062e11f20c0c02b06520604115469f836e068234cc4d10a0d1a4e291898c8d230b4424981c88d1f0254061468d895e177a345c515056114061cb850086970f94253834a8d0713dc1ccc04b072e0e62165c2cb0c1119fe19284768cf70cc4319467381da0e741db465589f6111231cc1af00e518ce1f3834c876b00b41da415f829a057a310c0050af517661d4812c8b97115424e44bd823e12f22d9c12100dd151601f83ff05fd0e6e01982fb0a8a01621ccc39b073200cc1808059015e16ca2a2c35d0a8916ce17d85d506020c0c1b283ef143d16060da819c8af711240cf43bd8a460fa41de4505846a141201ec03d099f012c1da42cd8a3a0b342a342cb85960362243c3ff06af111c50d432f837e0704115431f8242048c11541dd87c218820acc0bf0322015a08ec10d07460772067c10d0746033a065c0cb138d040e06384ce819723bc4e1898505e60c7c1af8365005a175431988951132012c02f8059017a040c065811d07f6056400580810b02172c2ed85b307360cbc18c833b089a0c3a197c303060a0ce41b9411d91de270c081811d08ba012c17989850bb2249c1978109023e273c1f08339072e0f1418185c7090e0c3a197c8ef13860bcc3198951134e00b402580590172040c042831f06ba010405281ff023a11742ec8927112e225444c889b065e014c02a822b06ae274c1a48361838201ca197c8ef13860bcc08e845d0bb2249c037832f06c2171c1868634820723bc0818a25134d0dbe227819e820725bc1ce810311de00b44c280f70096016405c82f3063e0d7431989510bb2249c02080a1003201dc31c80cf13a604241a4806e823b23bc016898501ee012c02c80b905e60c7c1ae863312a217542ec8927112e226c4e88a2d134e19cc020836f023a021405281ff0caa273c1a3811f07520f6406d857b059a19d60298055045519561f08339072e0ee422f830e8af727442ec892700ba01bc1a4865506c10476179863312a2274451689a7008200b402580590172017c0c485d507ee0c7c1ae8103014200942bd4119823a0462339c05d060119b6271850b148119a60a6800a8bb323bc4c28045005a03dc44a889900b2016c05e80c1138e197c19e85d90602019c0bc81110272169c2dc83730b820e641db46658afe1632330c5a70b71197e1a086588cbb01e404c46598226019a1adc37506b5042e027833d0216019a32ac44713a51636031858c8ca3011402c43b5817e0162130c3df0769097e12f82610b51193e17986328c930c0c0d784190935190e1cb833f0c6918fe0c4805a8c7b00940b741758322017a054c1750419028e0548011014518ee0c883d48b8f012c0168303083b017c2ea82fb07de05ec20e84d70b8e16fc202463985ea18cc4a8833b010a25bc1ce8635889e0c3a319c367063d18be1b3809886af0bd417d83570ba918660a68a22803f104400f4513867e18621abc4d7089e0cec0db8a23061e06840a883570a2618ae20285c30b4118a6188831d08ed17f61a185fc8c4b0e740694621872e0eda30ec41302dd13262648a2e8bdf05340cf458d868a28a2207c523095a11920aac155081d0dc62c685c686c30d1c4e789c7072e17ba1acc39d01a101ee1b0837100f60d6230cc397061d182604280d68c030114033440f881e107c1fa45fd808a28aa2fac51d059a09aa0dcc1b90bb117be17a830e8bdb01a4002819e8bd706d42ec45e7808a17860da806885fb00e417e45df86620d3a2c9c0f90b250c6627b83188bbb13dc502441d89ee107217dc2f305f50bfe17982fe8bab0bcc17e437389f20dca2e0c4f91425141627985048a0f13cc283453f89ea14fa29ec4f50a790c1e17a8306860b0bd4182430385ea0c0a0fbc1df03ed07ee0ef81fa86030bd41804597868e165a2d1c5e70b4508462f382108b77179c2e040818b7602022e1c5d50b8516362f5858c8b0317ac2c045bf8bd616fa25fc5e1097d176e2ef84be8b47176c25f45a18bba12fa108c5a30421160e2d082108103160c04045818b0202022ecc33d1429072627e81c88b8b13f451940d580c6035206cc06301b1036e03180da80db018403645b780c2283203ac06100e9151e27e854681af018c06b435b85ee0d6a2a5c4fd0a9508360f3820c8b6313fc504442389fe108a1fac2f907e901be030806e80e30d2403845af8a7612320bac04102dd017e02583d480bb017402f817513a212b44ea45a9842212fc50e85a082eb017419884af139505b60cc822a802705d4009816c80e3018402a81bf00e1046608c822a8b3b001c069405f80ba167419884c100be))) (q (q (ReplayFast.packedGroup 6 0xcec51286ab0e1612f42ea83ef06aa135c226839880bb27ac51289b9009600e4179847f0d560d7402f80590baa171c0c4818d01720fdc26b833900ba1e541828355015e0dcc2da85c3080a0fcc005808f09551f3617181488dd30ce4374479d891a252a3bdc4ad0ee107f60d581fd04551d7615281ac8b3f038406744ab8f3a257a0a0c84b0281076e3ae88e28283167c0ed8141095626fc4f98a251211076e0a084b103b611fc01c86ab0baa135c4088a2513e9076e3e681418bbe0d4c47d89951366208c0a081da8b3f167c0ab877b102e12ac4f985c71211205e3bd834e8b3f167c258847f02ae00e435585d509ae205c3ebc7d711f5167e2ef859e909712bc355834f06a60eb424a459f932a167c15c47a784b6019a235c04b08d517263d385b488d700cc02d846b06061abc05785c88897112c226484583fa06aa1ccc2f307320c3a421c44706760c3a2a5c2c70a950e8602c805b01720624012408786d2021a1b8c3a106e121060028043145e20be0d7857a81df006c31740d181de0342043c08706b520ae25889a48b9317042e4831890471abc00081911365204640889b2903b06240b84817902227d2409c45108a618aa408c33100961bf402d818d0f291f7e16d85668faf0cc41a787cd8962242a3d3c5c308091e8e020862e8f3b080c0124503942e140a3caca070bba285c2de4783854a05c23bfc14b0af507ae0f381eb02e11dee19a833113e51dae2588770836306c40d985828ecb06bc246462f82de05c410181aa891b11242f742c985920712245ca2d11d103960728033017e01e43174487868e047c3d380da88cb112439f42b791d2121c481420b894a111c0db8465091a122c0eb81d9046e0adc10581948ebb0fac47e475985c60f8c0a3416d832e05b2044c08901b51ba622483a282a710840a9469987521e0a31fc44f036e122a31ec3e90b6f0b7c0a3458981f61622008c0110c7916ce43c885f106602fc0004377808618fc25d432580a616ca090c315064a11e205bc0fd01f62512041c05302420ddc04180c5016d0f761ee83e513450dbe0a6836e8b4b03dc0ee44bd867611aa08ec8d911be047447f43a387460c3a18ec2030b4a004c05c818900010a160f681e901b1068e2c081a3108a068c14285810eb221340d2884b0d3220aa0d1c75d0c4a1dfc18e87a300720bcc0f181e50016010c0f081df0eea288c0ce830b035e12f43ac82811106073c2db811f034512f60f081e3033a21b425e83e70d3e0424374475d8c4a1d743b288690cf6219a3aec76b050a06940f081e303be1e5443b885d111a1dec07b80ff033a1d7446281cb039a12d440888130512205a3cac03905e6078c0f2800b0f2a1a64025888a8f2b1e5401c81e303c2077c0ce81cd02ba20ba3cac1a30cfe1e52142c581050a2114312876b01ee210c42087590f3a21323d3c01900dd1e8e07e80f710d91e6604280ff0082080c05342858e420a1225ec1e103c6288c0ce87a311390a1625e82850eff032c3ac8876850b12f43128799050a0c76432875910c50a161428521063a128c0f081e30346047c3bf80728f4706bc2db44bd850a12f443b86250ed603dc434885d0f3b03fc3d644bd894618943ca84bd0572218a3cac76b0572215a25ec0ff097a068e0d1864910fd068e0f081e30d3e0c2c0d14285862e14843ca8799019607840ef82848f3307840ef879910da0a1607e82848f2b0c5c2908795119621dc312876b01ee21a442e80ff097a140445d47958a4218943b587950f3303dc1f3863306120ee23cac88510c6215c25883e501fe208c25e83ec8f0f07f40094783810a036a18ec311063a11ea32ac4ff0ca91dfe0d7819c8ecb189443145af867e16ba397c203002519a601b866886970cd41a5407b85ea01ea34cc0310ec914fe26685068103079404042b7856e14fa0fdc4d103f50e9611a869886b70e941ad4459853a1cba0aac45902a91dee0f081e30eef113c0d140a98152004a3bac1e103c6068a3b8c2e303b1189607681e503c21892055c0ab092d1dae01c81e503be0d9c07d809a8ed30d9c2a2476583c6077c193475d83c6077c01b815c8eb307840ef80f505b60a022c0c1e103c61602357c04b0d5d188619886fc8bc318842f047518ea226223aac3330e851d4606586330662273232ec397077114d617b853481bf02fc06f865c8e9b06443a3c1b703ad1d0e1ee834c8e7f0bd41cb8339061d127e19b86328933127c18e84988e7313640974735849613ba399c38b013d1cc626a812e8e5f090c396c4e9148114fe2a9850d0a7d1c9e164849c8b3b06840ce830d0b391c861fb82fc8e3b0b14174459184920832034c33d00d1082e105859081a70e74069471b853e0baa2bac2dd0a4e15d211bc1d7046e07620edc19103b51c5e1f283508dbb0fa417186dc8e270cec31a44db825e136c26a83ba8093011c024471193b2128c2ef89de82d707f40cc816a8d3f0f9c1a840d1873a096c069800701a1043e19184a080cf113c34f404d809a043c03344bb801a12ea385c33b0df9034e12d80ef01a51c1607c857c8cff03fc25e464987ba0ccc1a84549862a19fa0fdc23503f50eae0f082bb0b4d0446088860084cb018c1d582650a911136223844d0c5501a6027864900d118e616d81da81a303440ce81090c711c0601982fa8dfb012c18146ed8dda) (ReplayFast.packedGroup 6 0x22da22bc33d08ad16763ec82730fc10afe15f80ad14710a6e1f283e91315091e1f483e507be2662064c22705d9027614d809d048e032214ec0f701f6251a14dc38f05d60a6414d829d0b3a17842ec88248bc30ecc1d8881e8bb30ebc41045c785860bb22d9c313064611ea131c2bb04c5043e18d810e87af0c4418a83d68273149c2cc81388b3f12bc25289e08b3b203440783ad1015163e24981c48af302ac345457781ee05222a2c1650a09146617986428a2300c402b450f821a03840a24069894601a2282c2450e5910560b2866c802f134400b850482a7065c0a94103882a040a0a7c2f5029d0f761f383dc80f70e5c03d42cb810a0b2a280c001117d097e0f0825e827304e406544f18a320caa09cc9cb130e0cc409c869e899f0bd442144c583221a8a172c9c905ca032a261c0ab038512ee1718750888f12a4223447586ce11d2255c78302dd117e01c82fe88af06d42f040098012288a223c1b70ee1103e179839d061d0b26105811f08fa0154164807286f7111c252837a8283103c186814087e30fc422f850f0c5505ce020820302e50fd622b83f4879b0f9437043c7879a0f1c195448b87d21f32243c00111410ae616382c10a3d0a1601985d483370cdc2f340018002066c02c88a7095e177c15c8874833700040cd8853095e211c142884e833706d4000848b03b2121c1f380011102066c4234487890e0b8c18e8846890f215418ec33706a10006243831d00021a7c19a83311165121e000831d0d3e0cc419b8487116e213c1f582e301ee15e424cc34900e5121e0d780010ed6000433d88b6863b0c742588331116d0c76319800085cb177c09cc4b10ea1000643880390272079c41687010baa0d741fb82e5034a004c18e87c30312216404a800085cb20b44358a2510e904e6437813905ba221a09cc86f043a084c17284870f8a11b409c87e4891712c425788ce827312c44434135826a04e40988814826b202409a8804890f07a40f384818fa61f6c13c87e8850b0cc434f4221843a08840f481ed01aa1764142447d8752121a235c3e113f911362c2853706e5112e1eb837907b10ff620c818908890fe612a80da852f0a5c18b43a38752047c06b439f84aa0e6608f869884b7096c4b843778d96056c36d4325868e0c921b8c4a3069d0d8e26184c483070a9405241818302060c115436189ae0d7c225434389ba14ca194c2550eed08f607e85270a0102c62ef83310c4211ac2408398810302c404041bd889e06f2104c039041208f215bc087098d0946163849c846f03fc304420b868e047c03741eb808207ac00d80530aed082619b86510c0204e435e415380aa054a0fec4fd093107ee2918a34837b0d0c0de85ec83370cdc2f04199882a13a4009419584b603ae075859c828303dc0a0416381c204343ac41418a46163a081c50904120dac278408f8322000202ec3e10cb9016602e808f0282016415b8a2d1362223444889bb088e0cec1cc405982820174047810300b2264c4f684a506ae06dc51183f703ae00140a58189076a1e8c4ac40598282017404781030072012c02f82fd0d5606241fb835d00b2010431783a10296006c0b1820303fe20bc03687c103961c743e240598072012c02c82f308921dd40ca86fd0d060c3a0cac33b0dda02fc4ce410382ae0bcc41a883111ee240c223833b10860d5c23e851107fa0fe425281b70c7e082c0eb8237032a0e7c19440ef8892103a047c05d028201c404780ef011a040c0cd822d0a16092c122848b03521f2c3e287c309a2141c2f28a5103f604bc51282db1325040e077814100ba023c0cc8103145a25fc0298043001a006401c80710d5628b41ea805907360d744478893017202943ae81fd00d607043dc822b026e090c3e241fd8f82072c09387c48333050402e808f069228bc24581a9035e1ef40c8897f0ef626f2077c08f00ba05040388349033228bc077848b035206bc0cd879d04a209143d587c3017e02542a2897e8333023c02e81410086040c01c8a2d00b225fc05f894a8207050424540ef80720d24517848b035206bc3de879d032225fc26789b081770104081408f828201741a482f305fa0fdc04780bb031203bc42083d481df0664038834911ca20dc41988f701de014c0b681c100e6046409188df0dd223fa0a7c339074503be419883700e20d240378a2f023206bc167857b11be08ac003859f010623fa05dc04101de01041a48a2f0c5e06bc3bf408f80ba050417e83fd07ee00e41a4808f129223644ac804b00be016405e8963095a1dec0d78a2f01760dda08ec29905d502ee1a481af145e006c0c483f7001a05c44a4896305c6064c430885d035606cc14c86d70fca10f43f3408f80ba050417e83f907fa1aac01c834908fe0bcc1b1814f00e20d240218053011e06240cc83d50b66239441b811d06c205b2047c0530086006c00683f700e20d2425d817103ce023c1da805910fa024c05d8073038207f205dc04308fe0f540c683b510ee06ac22482a5051e02ec3d7408f803600340b881e70976014c038834911ca023c0398845023b20dc08c822b024604720a7c06f145e06bc22487750af60684002814f011e02ee1da83d500b221ec4c981930176097c4b3811f13320ce437e830f06e20c62047c1af11ca1dec482405d828224044f5805d13fe240446088bd0072)) (q (ReplayFast.packedGroup 6 0x93412184230c5a1aa435d83a50bc611840e286a488c700f425086c506460c4c2138433049e11ec269846305cd134e14f865307620ecc35b83850d65128636286bf0ac2153c360826f0d8d127e2b2856b0ef912562df849488c71aec00e831b05860b1c16286a50d8e043c03a84890bd9103636285530d8d0f6e27e85150a690f4e191831b0e6a092c2e384a08773187c30d85650c150d9e0db85ec86b3168437b42f185e21b121a9c7070e12158438642e185c21e42178c6b10aca1b02170c78f0aca1d2a0bbc32306260bdc23b81770a2a007a15cc3230642093c15c82e8818b03143cd87970aca1d3a10cc67d0cee158433c41b981ce1e7c2ac879682ef1bac36f85550dc5039e073855d0ade1e920a2c1450aba15a43d441458f3e154c3cd40e78eb615543a940c581621d5c2b08752816315bc2b487a080d3186c2b0861e807b00f42ff403f8496171a01ec03d016201a40628219007e241c2d280b100d2031410c803d120e1804084803f08c60054013835d01ee0d9c1f088db02ee051201ec0b1037200fc2318039002a009c33d803d0dca1aac05c835d01ce258a062c0c5037200fc33d897882ef02e407340c5818a0d743558462818b00fc07080c5020217da062c03f01c206e40348463007202c413882f1002a009c04680e701721b940bb845f0cce0aac152829f0ec61c643a0883f107a20e4269822f025e0e741dc80c5018e294409d8353030e1be403e81b082ef005401380b101ce118c01c81b901721b9401f806906be0d941dc83ad08c600fc03481b9007202e437283b907b60c6c19080e107c2241c1e9839d0c4a0234058827105e2007441e883b018a031c1a9807502120c7c1ac8187028605dc170800700fa0b642c18a51025e097c228819f0396073c0ae8a3511d60694485435390760d4a1dcc39d01c202e419082f1003a0c6c0a2850f021201d4483840d107603140638353865e1c4c4864219823e18020dcc9ef08c600e42ea83f700d2019401f832306260f9c1a683530612128c07b83b90a4211cc10c406980d224d44f7849f007d01a601f80b10c56042c0bf81b9021218044bd806912f118ae01f867b127518061908600807f265c01f846300b202c42318997034a260451288e688c718ac0d489e70162118c47a899113b600a400a804b076a017c4ab8189147d118e22483f708c612bc4f1462b93b602c40d289af02ea23d201fc5eb007d02c6317862b110a22244cb899100721aac2ea80b111cd18ae31587508c5f1d444cf862b85d60b6c305460987661d02139c6d104e61b2a10cc059126a1a3449e406986620c8c18d8069069d07e610c81f88c03009c06b829301b517f619c804f0cb117b60da892a8b5b1f243de81cd0f81168638685650e1102de07b80b68a8b0f3c1f644ed815e1a3a275c2a70a8904560668114897319d403a449784661cc2010c0fb004112562f283a488c313dc0be82be875702b41d5440b84860a641734185892e061424e42ff895e148c1f282fe880f115425a849687ff101c25c840a86e3052c40e42ff892a16820c1c1b503ad047604b812e81cf060c050403f922e1c8448b80e7123a00fc5168912807f118401f8029002a05bc08e817081cf246448d833101ce0dc41fb803f06460c4c23b8473040b0a8417541ab872a0baa073c2fd122d00fe0d5891701ce244c01f85d4835724640d584a30bbe246a0d5c0e71226245c1ff891d07ee0bfc19183131092211c23983950355039e0738721122d039e17f8029002a039c2308171040a13a42d640e785f20bdc4248847098e039c0d5828f872a06942d94173834a05ca073c0e7121e00a400a846102e2080c0d5c91505ba247a073c91d051e039c0d5446189da2462147c91900520054276816e81cf1804191832106260c6c152828f054e0594132851f0b52039c33e86710ca611840e5867714d2196a17fc32306260be417b831b1092211c2fe84eb121e17b417f8601040a131c36882a50cc6099407385a885ff13ac487891706ce0bfa2f6c4eb121e17b448e89170ed2244a275c5fd04e217b448e891705f20234275860912260ffc3a486d1082e0a9415584df0e2a1d5c3a98523002f08d400b46098bfa09c40ab82030e2a180409584390ea5180648c8029002a1802275c5fd123200a400a802709d6080c053835d05fe18060b884ed8312017c46842ff922e00e41fb82fe89d717b448e891705f20054013891307fe1d2420b84eb09da029a2fec5ed098216b211fc23f02f6140c2ee45ed8da217b4236874f123e12c448d45ed8b5a245c48c81a51226289446845ad922a247c293891f122a0bac16e8756872b14ac296853484c30e5c2918260841b13a4106426982fa12242ee4115857609a408a83950b5904b6162812c8bcf0ea406b40b18eaa02c21f8c4d307e1176636787950c4116a64b389650bbe12c44b442498a56131a054c24909c602a43364591855229520f6c4e30b2107a60f481ed075216a21d0c3f706ba0e8210fc5d90002087c0c484a30e8e231a10fc001043e176425181e7118e20cc0c8888f1142179c02c8413119a004c0d281b70196076616e81d88bcf20cc2fe8850843f176410f821d042612dc00088c7119a07140db86191032223c0d282e701960b7440d45e18c46156430d45d9894612d428085d903f623322ecc68d03f6) (ReplayFast.packedGroup 6 0xa6626f8416851f17dc01f803d09820a3c2ae82ab146a1c4436f428f8bee00fc26082ab09ba14bc28a86ea84e7137451e42518a461c42127c7970f3e15343cd4223870a02820d5c2c304a1043e087803d0642005401382eb03561c6c14c828b0542036411182ed049e093413942238646007418d82c3058e0b1424e807506ce1c1c387854f0e1906ae087803f007a0c8c17c801d063606ac176822305860b1c162849d00ea0d9c21187070e1e1c0c24184ad13c906ae175824d048606ac01e810f049e096e37386e30ac21b7a109c0cd026216a20d5c015004e0a8c32b809f0539043e08782eb007a0c8401385ff0e360a6414582a101b206aa087c01d049e171c18d8a2f087e109c219803f0052005417584ef021e0d9c51d86c883ab19f433c85630cdd07162b186d883570054013861b0c3e17dc2a680210c46288404f4177879e0aca064c015004e027c1c380a6807f05dc25a81d5038e075410981c5035605dc25a80c9007e00f41b386ef0e1a1c240ef823109a215342b1870f0dfe0b1c2a3854b07921ae428e86fb0d121bcc05982bb05da13cc17c821708461c0c0bd864083ab05dc25a80c903aa0b0c2c585c6843b087412d87850a9a1e0212dc5570ac61ea210ec7a10f4a15443be4213843a07140bb821f01920a6412185b304260bb210ec2eb0191084e191832105ee089c16382c10a3e007a0e2c177096a032401f8189007a11b4234825b08b20ddc4d4834b135906ae0bb821f019213ec0d5817709f6087c0e285090a6907160bb80c908660c8c189847b049e0c84109417781920714127821d06460c4c0bb847308220714064824f09f611e4190853504270ae4145828e838b0c8c189817708e61044064803d05ee084c1a982e7038a007a173c2e705d50d4e064821d843a0bb20e2c3230636089c11486a7115607140db835285cf0c8c189847905160c84147c4ef0a3d084e191831308f2032401e80150636009c10d8213049a090c29a82eb053e0994139c09f004208620bbc03d04e60a3c173821b042605da173c0c9007e1b7c0e685c70d910a3e191831304e610e423b4273840a032212dc029002a1872064c0c90c15072617c84910b6106e612d80ca81cf10d421c80c48193039c01f803d03960b741718983019206e4209897d032223820dcc87106460c4c239828f096a25f41b7898e8307060c3d4855f0f01060e2b585530f09041624f87a10ae21e02073c03d015203241ca82e310e103261718872815300f423082dd007900fe01e80c9039209cc01f83890152039c22186b28153137427d802903ce0e5429a866d0a2a104c08280a90d8e11b42ae86be820b105424240e7888613ec00a80270d52041435b83910c5a029404a82dd01cd04162b9855f0d7e1a4436340e7929a216c1ca403f84e60724064845d007a0c8c18982f9037200fc3488a0b05a211dc222868b09d60efc073823b0ae215bc3bc8a1107921a543b680b3020a0e0c3af40e7877e1e243cb878f0e4a15cc1f784d90efa100c50883c90b7a1a5c3b785370706183c3b0403f837209cc0e480c9007e117401e82f901ce060c25a846d0b621b8c11d85590f1a1e4c26683ef0da6100a0c1c323062611dc0c18796837309cc0e4803f007a11a40dc81c905ee13f428a8487003d09ce01f86d1007e1ac40e4803d08da1d3c139844301cd09ce01f81c90d6213ac38a846f0e921364064845d05f213f450585150e960fbc20185bf0bca0e943a984dd090e14d20e4c03f007a072413984410189073e3d285530f41072601f803d0d621b141788569087a1afa064c03f007a007418d80c90d621a940e786c5081a15a42b586bf0d6e12d435c81c8839f00fc06486b10d4a0b9c0e786be85cf032423141c980ea0d9a0c1c5650ab21ea4236879e819300fc01e80c903061bdc0e4827306b1072601e82e70e1e13f4191831b072a087410f81c90e0e126c2b7842f0e110b9e2ae85590e0e10fc3844183819200fc01e83230636060c1dc82e709f610fc1ca849d036e22a2173c0e705ce1d3c3ad821f096a10ac1ca874b091222aa1dcc4fd090e0e52173c0e705ce15643cb846d0dc50b9e3cf846d0dd5060e01f803d003a0c6c212827306ce01d40c182e70f4215c42ac87810d721ea2173c03d093e15942a986b90f49060e01e87570ea615342b1875b0d721d12064c03f007a03240c1427386460c4c21f843b08e5060e00e831b034e121425086d10dc614142b885590ade1b6437585f514221b3403a82730306248a064c03f007a032417383b889a70b74230c2e313050ee63058617039e180a173c46d0bfd075600e831b145d03262098323062611cc21f83b8807f0bac173846109420b5401e81a5019200fc21289ad095206dc0ea442586460c4c18d84b50936109423940c981920b9c23084a10516092c191832106260bdc00e831b05da171c10e82c7058a147c03a801f08e6128c25a8619030624aa064c2e704960322250c323062611e421b85b288c30b9c125846105d912161918313087e10ec23b4461844e08740d542e788c2118c17386c70942007418d86bf05da0b0c16285cb0d4a01d424285ec85cf128423082c705ce0a8435044a188c2086c10981aa88c711b43504461807a0be436284a1096a118c360854d0ac61b1c35b82c70a8e1ae428e86850d5a07842778217045a)))) (q (q (ReplayFast.packedGroup 6 0x7dc38f401f807e007c01080d70e361514343402180d201d401f801d0f4a1a7416282eb05da09c412582430d8e1cac21a812b02b61e3200fc03f003a008400a802701221a7416281f905da049402c801f04861a0404f8588803f00fc176821b05d601a410f832306420c4c17b871b051a147c00f847a812300fc03484ef054609042fc4069812201d401e80690f2d024601e8561007e007403a80a1058e0bac1768271049a090c3228723074a096c2f2829f14a20864048849681431e942b0879e813b13bc10b82c70b1d01d61c6803f003a09bc3c28389075a1d9a01fc03f0c15007601f803d0a72029c10e80a9049e02842a68753013a00f42a6801d05d60a2c371401d807a1534392850d09ea0c8400e831b004e1cdc15e82eb015a0a7c33c80d901661b04125842b07a6171c176878f0e120b14244869700ea03340da8910816707e413c84d503be08c405a870902f2031417682c50d2e098c06685ab0b5205a41088131023a02cc323876106fa1dba062c1df042a093432380910e62165415f80c5147102d6118827903be0b0c0e485c70f1e09340bd864701221cc42ca80b51472098c062c0af0d2e1dbc1e58128815b00f42a686e2813b029c01f803d014215343a98539043a049c12180e7007a153439b867905da07e4162809d0d2e191c05681310189039e12182c105120ba2062c50d04f604541e1876f07660de43b040a1807a029c29c803f0eae0284121821d06420c6c1f6837f03760f62050c0a70f4200fc3ab803d0a7202a41278729046a0284125842b0f2210dc3c5853f0bc6285c13485c70e1902860538729007e1d5c06286c50f16056c3d084d1046a14fc2f28a5101410316053803d0a7202a421a824e815315542a787a0814f00f421e838d014e153c2a88778814f1e6c2ad8780814307dc13882ea807f00f416a803f0a7205c41c681ce807f00fc3d4803d01420b543d0823b014e1e2c26680a90a06039a054c03f0f5200f4050810505aa1e8411d80a70f160dfc3b984cd09e61ae4166869b0e760ad40f080b30c8200f406280a908820bc2073c0c508fe124c247835905c202c60be85dc815303140bd817905c207241ac40a1807a10f41c68166807f00f401f80a102ed029e01e82d501cd02861c6803f807a159430d4021807a00fc09c80210306051438880a10a461ea2050c03d0042060c05880a70142154c39480a9027a192a054c0a9007a04e4010810f072205c20c1c0210272043c01f803d0eb61d5c2a782510e9d05c60c1875b0eae15443a240218152137405380b101ba00fc19183130636130429782650041029e05080a90162037400a8027014d028605480b101ba043c01f803d0642009c050829501b21304153802102e2088c368855f0db1088e00a80270722088a050c03d02720284054843d0289028605484fb03ce138c29a813901620374087803f007a0c8c189831b0eb61d5c2a8854f0e8a1d3c050871104ca14942cc4139815202c406e810f06420be417b802704e609b43ab813909c6291406c80a107621d12053c733014d04e6087827304da1d5c05480b101ba00fc01e82f905ee04e41568a4509c21822139c0a9007e09ca136c0a9016200fc01e828f071609b42b482990e220ecc3af426d8162037400a826d004e02a4147838b014e1d8c1d7878101ae0082147c28f016203741368015004e027c01f803d0ad20a6438889550e46024432242998a4600f2147c0b101ba09b400a8027013e192c394813d827a02444a3426d815202c406e803d06420be417b802709c6291406c80a102ef10f40b3c1670f3615cc3c041678ad215ac3bc40a1815202c406e8015004e0e441c280a10041032627483da8153043c054803d0192059c3ab40a98162037401e80c9020a073c06b8a0f02ee032405880dd021e0ab405441778162037401e80c9020a073c06b810f007e00840bb80a9055e080c0d4417785f20bdc13682071489035e190802701b205dc06b41cf839e15942ac87a881930a3c064803f021e00f426082a702e21564368417183ce13a41ed82a70dd50326064829882cb13f428a821f0a69032605880dd002a009c05384e7021e00fc01e852f019214540b881650e890a6614e80b0852b13a428b82910a610a3e01e80b1021e1d4c14780dd007e0bdc260829509ce0db415080c8852b00fc26080b1052a145c14c82a1854e1b8a14cc0dd002a009c0538298852b00fc26080b101ba0054013852f09d2029c14c82950dc50a6606e8321004e0364010428f82e21df427e8515051e087c29a84e7075e1d82147c5730ae21e5a0b8c1710f0a15643be41718ae2157c3d241658aae1d6a058c5f70162043c0b28757007e130415586d082cb00f401f8165054204e4087828f05321d2422186b102b61b44152871482cb00f401f8521021e059401e803f027214840878171054a1b420b8c10f007a00a400a80e7088605c2058c03f007a02c417186928543148c4d5428f807a14840878167807e059612880c4816317dc058803f09820aac2ff40b1851e17dc087803f007a02c4062871105421b9c0b28029002a134c25583f708cd05960ab87a1018a05940b3842b0e521e2c17084d107de125420442a185421b9a151c01d063601bc51784930d710a8601f81a8851f0a3c150429985f20a62150c03d071a1e042b9843d0f35) (q (ReplayFast.packedGroup 6 0x107c11580c700a201f4094805f050a0e6c0c483f701fe16b401081a680c7006c25a845d08fe06bc03d807d00961abc02f82850d5606341b2835f0f2a1bf4182830b067202bc1b98063033d01f60d1845d021e20d447288e911fe03dc209873f00ba169422884530a420d941af85d70152204c2e680cb0ff208f4259407b838206bc03884b508aa0d24353801b021e020c115822d0a160154474889112fe1abc02f80bd0d5604c40c6836506be0c2c0cf81a102a2095412f839912d9015628580c7082605b40ff80e704a5006e00d810f00aa01a62f5892880ab043c51280278bd6235200dc10f004e006a028c055001a00641a480870a86150404b84c706d608040524027804e228200dc10f00fa010c028898b11e6064428880b90036003400c84b508aa0d243538037029a057c0ae83f703de0324052835d06d60da42d284c713ba0e9c2a0849d00d6112a028c043021e289447280f7106a00dc17a8069011a11fc334805111fe0ce41cb83e10e7e1694228845306ca0d7c2ed85a30be202d4086808080a3043c51288e501ee117423f8051035e1264084807a80a305340878a25106a0234028819d073e237a03ec349006e117423f810f00de28bc08481af00fa262c47980f7026e05342f7819108a2057c0ae81d709b212cc20185bb0ba101f6084810f144a239407b807b826e2412028c5ef08a61144186814d033a03dc01b810f032a01ec200805102ba074c0eb822f05c61ce425985d30b3501460a6803705ea062c0c78051001601fc03e825e80a3014412f835f0d5501ee01b845f144e05841b2835f031e04fc26d406387e6172200ac5eb002900d61d485e70276036a00ac139027a005401a810f0202018c087807a80c703ec25a87b708ba11fc03187b507fe16fc2e784b311e61b744c54015827a04e408780151251016e087806313520d2425a8455021e00fc47989dd0096016c19c81890dfa106420380ab088a0acc158851b0a1602241b14015806a043c00a807b91e6262c0258158802b00d407d84b5021e005403188f31146227c4c589dd009602fc02e83e10e7e01ec2bb805707e207443fc4063882626a200ac4b508aa0d24353806303d2047c23e820b0b2e0c9424c8019001a006c0838293135207040b58014827b193c09c413b820e0a4c14b4139821e23644a9804b021e218442e845d08fe289402f86ab050a064c0c6836506be1e5435786fd060a02bc185833906e616d42dc85c30b4e10140d983f3033d04de17183e9028d02d63ac83c5028e0b6429e403980721aac1d082fc805302d401441358bf6292c30a402b80c6021401541338986126a071c0cb014e038a074c015097101e603c80e9013504c617e83f700be0ff437e412783b206bc2ba85390b9504962588716823b12c432441178f6e0a7c3f2411589620f9418e410f8cf60252082c543093903e61f38094815b14cc1a280ac81cf069439740d7814e1f8a056c3a708b602b2066c1b70af5032620f83f4814f0b6c25d4095812a029c47140c58212061a00ac015030102d600a83c68167005433240b1802a1632056c015065500ae00a802a814f025405340a9834a1bd2053c5df0962239a04fc579080d027627f81fc812f0c7c25c4095812a025c346833110560d3a04bc097012a177c258802d0eaa264425a809508aa012c310841900b61c8425880010312073432a8445097e268c48f850b068a0c94197849a812f02540ba845d00960cc404b828507aa1aac26b818d0bb1025e361898e812b0f344cb4093889e06dc2d7406983c60794005403d826a04ec09b8133100d00a600a851b09e20ac2013ca2510650076000888e802b027c1c680150c1a009c10f801d09ce0f6c05385e100790056053809f071a0dfc1c78015047208ec3234015803a005401484e50c2500a60538027007a00a42ac84350f1100a6013821f003a0f6c21a878c802b009c00e809d002a025c04a862700d218c200ac09d011a0fdc013801d0052005405487250c8e13a4049867900d20aa4106820f048a05ba054c0a7007a1564056803d014e156405440ad804e087c00e863701921932054c01d0126188c2fb86050a2a164204ec027043e007404e861b015a02a41ed40ad807a029c2ac8622813b186c26b80a7004e00f400e85070bca17a452883d10e7209c416f827d013a19ac03486d4813b009c00e84ed127e18c2013c03d013e027400e8015004e02c430586170c0a02b42b78a110c3617e41c284dd072218341ed85f3014a025409b8858816300740f384e907b602b601e809d0c16185c2ae8622814314541a1409f807a0274050860b013e1842050c01d09ba028430840a989d21812053c09d0c15028604e860b003a15cc2af861702ca188a04fc5710c35027600e82050bfd0246119811680eb0bd43894069855624fa01fc1bf02a5008602a81ea803f03e431e401d8c3e007c01e8075003a0714371401f807e00f403a801d043a0b1c1908015004e1c6c20584ef05d60754126828b013e03642c4401d871e00fc00e801f0042193437582eb02121c6c14586010d02084c39e4021803e042401f82eb00421c6c14586010be6181c10985f6804301d4371803f00d2027427782430e6a08b4265803f05d609c40348429086a141c2d986db0bc6179425b8a1714a211fc01086bb01621a92010c3770632) (ReplayFast.packedGroup 6 0xd600f891a8063007c4904029803e2352013c01f126d008649d801f8042007c08782ff13b5008600f810f0042276200fc84b003e00843eb401f8336212c01086cf00b2043c00f40218d9e043c00080f90dc227da00fc933000224c200ec20700a1005600a89e700b20054002801d066600e4319891c803b280400ac015000a12bc3244015803a0164179801500090076002846513ad005622483970e7e003c18740138012144a002c9fd021e27c2001c003000200144fd84471331001600283ed07d612c43f84005800600044d08335094e01f41a84003800a047400180cb07c60e5c29386f08007047400283ed0002004c00a853b07c600741718002803b0fb4254801587c600041cb80f70de211d4290896102c604dc2458977021202e407f8085046e00f406a828b0241004e1f189e109520b8c29d8002800b0474000899d0952024a001c8290a96209a000c003002a0004002801d012a029c1758455096a004c00f803f0042041c05b87b0803b115425a80050026007c00a800106921a9c001803f064a007200fc3490382041200ec413045605b400e40138026009c1754013803e001400a8029002602d425a80468053007c0028349085a023a013c003034a008e03e8048803f000c25a80a9002a01f404a83ed01ad004e4f7875513e10016009800500060bac25a8455068a06ac209808105d9004e0028003096a104c00982eb08aa069429586290b8a0242009c005000612d405482ea802308a4009400f804e27a41a0892c800b00140018345001e12d422a8197086204ca007c005068a00440018015096a055c22a801f0a86150401885f500460174007853314aa06642388029006a01a2018c541096a11541a286a70006055400a8001014217d40188509056d00c60f680310145007e00a84b5003e011c011c9ef126a276c47e88b9116a00da00fc005068a12d42e58455030a004400184130086008c00f847309ba04d4056401f868a0c541eb8381003d00d6044807f0d69004e11381c30139001601a80150022004c00284b5013e011c159851514aa1ad403f83ed011100d600a8005096a017404f4005802a004425a80050142027c1f6807d00f500162858003002a004420984b508aa11cc188800500260fb403e805a8027032c04b8924800b018c02a82250009004625a8003034a05542098015000218a404184550d4e15240098375010e007c00880c302da022c01a80c9820216243d64035823600d2061c455096a104c0d286290a920dd400f84450842070c2d6401188aa12d40018413034a18a40088197085e04ca008c4b50006104c0d2862902aa00540008083002600441c4835a802712d400a8013013e0fb403e8088813f27bc49a803913e1004e25a80030152104c0d28629011e10bc009408f896a115404f4013896a000c20981a50a9202a4009801101ce0aa414880d907da01f404740b58d160b4c16884988003000445740ab8b820eac2dc4095812a264a051c9c10c9e253a04bc03905c902460d58042811f16243d940898fc61fcc2b787f080fb091c03e408388aa1a9c18b852d0491007e00f854307b1017602e80830ad215bc40040838fce15843f4408184960072034c0690fe21fec2b887e480d301a403fc5730ada1f9a03ec3dd08d6267a03dc7e30fe215743fb40698fe604ac3ea40638bea010a023c04700c615bc2ae880280c71fec2ac87fe80bb1ff43fd85650fc9016e3ee87e304ea1fd2002c0050a3a099c0c2836280ab17d439382ee80a30dac051404987da1f1a023c7e50fce15543f54043830a070c24e40318902167413a827f0fa1007e16982cf093900162fa872704d5000e0028003002a26c2001c005000600544eb801511ee22b44588271032209dc1fd8031029a057426c863b011e1aac023809104660d7c2ca8a510bae06c422985ee8007001400a80cb11ee064425a845d08fe069c13b83f713ae0c5c2a48521006206440a6815d03e6256413b83fb03e207d407e88b1115a18ec355800306be034c02489730b9a02144c986390966149c00f82df02120fe4141401b822603d400d4039866e1d0a002c005002a0f344da40378c9e0822002c0370072005402880550346193c02183e707ca064417e808f07aa1aac20083fb000a011c1af83af075a0574119868f0b0a161c528812f1172012602485d705ae09641414043807201441a4819107aa0d3400280430616132202ac01500aa0f944ed4055802a1b844ed4051802a076c00a805111f223c425a834911fa12c40928127061223b423a88d70cfe2374076809505c6045c3e44051802a0ccc09288fc8073005401c84c5079a24d201cc8d3022a23f2013c333066e24ba00ec1a50f0d006e1f185b6802b0054087801b003a0144013808d021e117423f85eb00720bf402f86ab12420fdc26b8189031a039c3ca80cb0dfa164c49d4051821e01a200ec01d002900e602586ab00be0a141af8365031a064c3ca8303060a1abc19c80af089a030a00ec01b021e01c400e88a1131626a401c80210382048c24c4039821e26a4479802d01ee0d2425a89dd07c2017429080a90196034438289710212016a010c4b508aa0d24353808300aa08aa00ec01b021e00840f3801d1066012c01c402180e212d422a83490d4e006c23f8063093228bc24d85cb05a60064006804300a6))) (q (q (ReplayFast.packedGroup 6 0x1fa002c009000900460148015000e00340d18a25000200e400b80110033007400c4015800e0034209845d034600840148157009603dc17e86ab06ba0d7c02f86af002a06240c9818d017202f427c80e7004a032c0f782db050e0a041f883ad0e7e02ac2be402781a60034013800b01a20d741304027801a035a010c00700520034000811d0676045c08d8a25050a017c355803f07ee135c0c48193031a039c25e86fd0d5e032c033825706aa02bc20d825c80270b8c1f4801280330064010401f8086008200ec3470041006e00f802080330004164401780ba022419d840f061600b402585d5144a0bec02a8360802b00cc25e841d0609004e05f85768023011c02e8039072e01d2007c03d0e9a029a006c0590041001e061800d01e2036401680190142002c1ae800f005e037c03b8007011e169406983a9023e0ca406d400d816a030c07b80110092003406580c30032002c1ae80130f5a03fc04781350ce5004e02081a5002e035a006c0190142003c00d845d001a00ac03382550732004a008c0c3002203640ab801c802300540ab800b06ba030c018808f01c2009c00883bd01a100c61ae800f0cfe16940694015802a02d4065815700160d74061800f01ea07740698035011e0e6412a812f006100d606180f500160d740ab839d077614a4018c011004d005606580c300160d74046803b01e607cc03c809b011e01dc005835d0186003c2d281070746034a005c00f002a034c061800b01ba03842cb808e802b0efc00a803108ba042a018c01509460efc06b800301a100ae138808f024e03aa00ac015014200660188010802b024c068400d802206dc050400b80160044050800d0ace002c00880a109520342006c2e301a1002e06c802d001602d405f801501aa012c02b80190396003200cc00f01aa050c0a48109093201cc0508347099e0f040694015835e00363bd80d08017002c006804100921d94007806d145e04241a380d30eb20342005c0d9005a003c224801501aa0bd40258019019a002c050807700e2126401580c70176029402481ef064d00ae0568487001e0c7c08c80d3029e023a00cc00f002a02b42438007029a012400b834900e21264517801901760c7c08c80d3019e023a00ac1af0af61234003814b0092005400bc0a10b3e1f7c02d8016802b02b4243800f06920704015801900a601ac05d80148057003c015806f018a023a007c00f016d00c6061814101a1009e02486190141004e227801301a500860078031004e00d40a080208063003c01a8001006e00c406582db038e06dc17587ce8063003c00081c7006e06dc22785ef0f8206940184029801e0114014805901b1011602280ed00020274007802900ce095423e8083073a01d40314045872e000404e833f01b20bcc31a402f805e02fc04c401d816a02fc00e400f837a0144007809d0b02049402283bf00c201fc19e817f06021abc02f8111009a1bf4355860f018205ec3304061801e047202dc203019501160de805b001e027c022865f0239016e007809c80ab13dc27c83070241014600780a0809f04a404f4043852611f4080401f868e0b2200ec0d9009203540c8804b0a21006e06b837b0141005e0db84a506ae075c51183f706e1005603080e880130cfc1cb80090c69004600080d6801f003c000801102661c42008c011001e0004251810d03f6016a008c47f00d2003c0008011065a006c00a8a25021e00fc0a08042802b005c08a401180fa0fb4220843d085210d43df87f30fde1fb4266823e801f00040078069065a006c00881ad05d6007c3e24011803601940088015011603f200bc05102820152008c271010e023407f83a9059602c411081a9002215fc3e4801d0a12081c06387cb0f860bb400b856f0f89006e04380150246140407e8103011500562f581310129003e0328069002a003c06180d701a60b8c089810b0259003e007801b00fa0fb43f8812b009e02cc082865901f904ae085810c816728b401f805d0bfa011a00dc157003609c4101807d07da1f5409587f307120e4c21c84430049006e00a80cb05d6007c3f2810b020a006c07e401d810e03fc00e80b2801f019419e800e826b0a6c068410381660dac3cc84c1020501a6000806901ae01a4099c45701a901a6034864f01f101a6099845700d104ce099804508ae0ed404a41338bd6018a098c14100b504b63dd87e503f204b2097c2db0a520a0a085c4ad0029022e086810b011504a630c804681c7064401f401f803e038a093c01f0371049600f88c88247007c46140cb803e032a090c01f1161047600f899c8237007c43b4117803e21ea08ac01f1201043e00f89b8821b007c4f54105803e27e207ec01f133503e600f895e81db007c47f40d9803e23ca06bc01f13bd035600f89d681a7007c4ee40d1803e278a061c01f131502de00f8928816b007c4a940ad803e2292054c01f12b9029e00f89608147007c4b140a1803e278204fc01f13f5027600f8902812f007c5014091803e267a047c01f12e1022e00f89748113007c4b64085803e25e2041c01f11bd020600f897280ff007c4f6407b803e27a2034c01f12b1018e00f88f680bb007c4d8405b803e27ba02ac01f1209014600f88e48093007c4d44047803e26da021c01f137900fe00f897e807b007c4a54039803e26ea01bc01f1271) (ReplayFast.packedGroup 3 0x7ec07e400b800600a425680210013004c07e40038002000c012801901f600740048016800700040148003002e004c08e40038006069401484a9088e038c3a340038006032c16e82eb0f61000e01380010022007c001809f009e12a40db81a503b2032a001c02901ba009c0008011003e0f7c11e839701960edc0d2835d0006003c23a800a8007128c00140278022007c013400d801a001a007c011001d009e0068026803f007c083402580221622010c01101f1007600880a8802f004405340158146004600880d5001a000403f801500ba104c511814b02e6032c3d380810032146403d40158022035400680010c32)) (q (ReplayFast.packedGroup 1 0x3400a800100360214072800680130244001c0090002000c008802300360322004c0ef0042002401440038052000c005814100260082005c00b0006) (ReplayFast.packedGroup 0 0xc0068001012e001400180090052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15750 : (runProg 6 (evenMask 217) (s15750,get4 s15750 0) p15750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h80 h85 h100 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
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
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u72 := (R (R (R (R (R Z405 u68 68) u70 70) u80 80) u88 88) u104 104)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s15750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4901 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1349,(R (R Z7816 u104 104) u128 128),Z1349,Z1349⟩,Z2561,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z429,(R Z6338 u80 80),Z429,Z429⟩,(R (R Z1521 u22 22) u158 158),Z2807,Z4188⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R (R Z6860 u68 68) u104 104),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,(R (R Z1787 u36 36) u163 163),(R u121 (R u91 Z3041 91) 121),Z4402⟩,⟨⟨(R u91 Z973 91),(R (R Z7410 u80 80) u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2255 108),Z3403,Z4668⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5479 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1385 91),(R u116 Z2627 116),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z507,(R (R Z6538 u98 98) u104 104),Z507,Z507⟩,Z1541,Z2858,(R Z4256 u22 22)⟩,⟨⟨Z768,(R Z7087 u104 104),Z768,Z768⟩,(R u101 Z1898 101),Z3158,Z4454⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R Z7481 u80 80),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,(R u37 Z2290 37),Z3574,Z4724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1404 27),(R u116 (R u100 Z2692 100) 116),Z4094⟩,⟨⟨Z582,(R Z6619 u104 104),Z582,Z582⟩,(R u91 Z1580 91),(R u121 Z2931 121),Z4304⟩,⟨⟨Z796,Z7174,Z796,Z796⟩,(R u37 Z1973 37),Z3251,Z4520⟩,⟨⟨Z1194,(R (R Z7688 u98 98) u99 99),Z1194,Z1194⟩,Z2386,Z3778,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6203 u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u21 Z1467 21),Z2764,Z4146⟩,⟨⟨(R u6 Z673 6),(R (R (R Z6783 u68 68) u80 80) u98 98),(R u6 Z673 6),(R u6 Z673 6)⟩,(R u24 Z1623 24),(R u121 Z2975 121),(R Z4358 u22 22)⟩,⟨⟨(R (R Z908 u22 22) u146 146),(R Z7270 u104 104),(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,(R u46 Z2124 46),Z3275,Z4612⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7746 u98 98) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 Z2439 46),Z3841,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5005,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1353,(R Z2565 u52 52),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R (R Z6347 u80 80) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1527,Z2824,Z4200⟩,⟨⟨Z724,(R Z6881 u68 68),Z724,Z724⟩,(R u37 Z1879 37),(R u116 (R u108 Z3092 108) 116),Z4412⟩,⟨⟨Z989,(R (R Z7443 u80 80) u128 128),Z989,Z989⟩,(R u108 (R u100 Z2263 100) 108),Z3437,Z4684⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5849,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1391 91),(R u116 (R u100 Z2679 100) 116),Z4054⟩,⟨⟨Z511,(R Z6562 u98 98),Z511,Z511⟩,Z1545,(R u24 Z2868 24),Z4264⟩,⟨⟨(R Z773 u80 80),(R (R Z7129 u98 98) u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1903 101),(R u46 Z3178 46),Z4464⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R Z7523 u98 98) u104 104),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,(R u101 Z2317 101),Z3589,Z4732⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6112 u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1424 91),(R u37 (R u21 Z2710 21) 37),Z4114⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z6623 u104 104),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R u91 Z1590 91),Z2946,(R Z4316 u22 22)⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z7194 u80 80) u104 104),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,(R u101 Z2000 101),(R Z3260 u128 128),Z4532⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z7700 u99 99),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2414,Z3789,(R (R (R Z4809 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z6261 u104 104),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,(R Z1494 u85 85),Z2790,Z4158⟩,⟨⟨Z677,(R (R Z6798 u68 68) u104 104),Z677,Z677⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z2979 121),(R Z4366 u22 22)⟩,⟨⟨Z924,(R (R Z7306 u80 80) u128 128),Z924,Z924⟩,(R u108 Z2147 108),Z3279,Z4622⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7771 u99 99) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u46 Z2451 46),Z3863,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1377 27),(R u116 Z2578 116),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z471,(R Z6371 u104 104),Z471,Z471⟩,Z1533,Z2839,Z4226⟩,⟨⟨Z732,Z7066,Z732,Z732⟩,(R u101 Z1889 101),(R u57 Z3111 57),Z4422⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z7452 u80 80) u98 98) u128 128),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u108 Z2268 108),Z3508,Z4704⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5997 u68 68) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1396 27),(R u116 (R u100 Z2683 100) 116),(R Z4064 u22 22)⟩,⟨⟨(R u27 Z524 27),(R (R Z6571 u99 99) u104 104),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1553,(R u24 Z2879 24),Z4272⟩,⟨⟨Z778,(R Z7142 u99 99),Z778,Z778⟩,(R u37 Z1959 37),(R Z3206 u128 128),Z4486⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),(R (R Z7531 u99 99) u104 104),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,(R u46 Z2345 46),Z3716,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6138 u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1428 91),(R u37 (R u21 Z2719 21) 37),Z4126⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z6733 u68 68) u80 80),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,(R u91 Z1597 91),(R u57 Z2950 57),(R Z4328 u22 22)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7240 u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),Z3267,Z4542⟩,⟨⟨(R u24 Z1219 24),(R Z7709 u104 104),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2427,Z3828,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R (R Z6310 u80 80) u98 98),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1500,Z2799,Z4168⟩,⟨⟨(R u6 Z682 6),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u6 Z682 6),(R u6 Z682 6)⟩,Z1659,Z2998,Z4374⟩,⟨⟨Z933,(R (R Z7354 u98 98) u104 104),Z933,Z933⟩,Z2181,Z3283,Z4642⟩,⟨⟨Z1318,(R (R Z7790 u99 99) u128 128),Z1318,Z1318⟩,(R u57 Z2493 57),Z3883,(R (R Z4885 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5313 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1381 91),Z2594,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z481 u138 138),(R Z6503 u104 104),(R Z481 u138 138),(R Z481 u138 138)⟩,Z1537,Z2854,Z4246⟩,⟨⟨Z761,(R (R Z7073 u80 80) u99 99),Z761,Z761⟩,(R u101 Z1893 101),(R u121 Z3142 121),Z4436⟩,⟨⟨(R u116 Z1030 116),(R (R Z7463 u80 80) u104 104),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u46 (R u37 Z2281 37) 46),Z3566,Z4714⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z6025 u68 68) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u27 Z1400 27),(R u116 (R u100 Z2687 100) 116),Z4074⟩,⟨⟨Z565,(R (R Z6599 u99 99) u128 128),Z565,Z565⟩,(R u27 Z1564 27),(R u57 Z2916 57),Z4294⟩,⟨⟨Z784,(R Z7150 u104 104),Z784,Z784⟩,(R u37 Z1969 37),Z3211,Z4506⟩,⟨⟨(R u24 Z1158 24),(R Z7543 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R u46 (R Z2353 u38 38) 46) u174 174),Z3724,(R (R (R Z4769 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R Z6174 u80 80),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,Z1451,(R u101 Z2738 101),Z4134⟩,⟨⟨Z669,(R (R Z6756 u68 68) u104 104),Z669,Z669⟩,(R u24 Z1614 24),(R u57 Z2955 57),(R Z4344 u22 22)⟩,⟨⟨Z887,(R (R Z7257 u99 99) u104 104),Z887,Z887⟩,(R Z2086 u169 169),Z3271,Z4550⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),(R (R Z7738 u98 98) u99 99),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152)⟩,Z2434,Z3835,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6318 u80 80) u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1507,Z2803,Z4180⟩,⟨⟨(R u46 Z687 46),(R (R Z6851 u68 68) u99 99),(R u46 Z687 46),(R u46 Z687 46)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 (R u27 Z3015 27) 57),Z4388⟩,⟨⟨(R u27 Z941 27),(R (R Z7376 u104 104) u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2250 108),Z3333,Z4660⟩,⟨⟨Z1330,(R Z7809 u104 104),Z1330,Z1330⟩,Z2547,(R (R Z3984 u8 8) u72 72),(R (R Z4890 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1350,(R (R Z7817 u104 104) u128 128),Z1350,Z1350⟩,(R Z2562 u52 52),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),(R Z6341 u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1524 u22 22) u158 158),Z2811,Z4190⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R (R Z6861 u68 68) u104 104),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,(R (R Z1788 u36 36) u163 163),Z3052,Z4404⟩,⟨⟨(R u91 Z979 91),(R (R Z7434 u80 80) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 (R u100 Z2260 100) 108),Z3408,Z4670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5490 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1387 91),(R Z2646 u99 99),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z508,(R (R Z6539 u98 98) u104 104),Z508,Z508⟩,Z1542,Z2859,Z4258⟩,⟨⟨Z770,(R Z7118 u98 98),Z770,Z770⟩,(R u101 Z1899 101),(R u46 Z3172 46),Z4456⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R Z7482 u80 80) u128 128),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,(R u37 Z2291 37),Z3575,Z4726⟩⟩,⟨⟨⟨Z88,Z6105,Z88,Z88⟩,(R u91 Z1421 91),(R u116 (R u100 Z2693 100) 116),Z4106⟩,⟨⟨(R Z588 u44 44),(R Z6620 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1584 91),(R u121 Z2935 121),Z4306⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z7178 u98 98),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,(R u37 Z1974 37),Z3257,Z4526⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R (R Z7689 u98 98) u104 104),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2401,Z3780,(R (R (R Z4800 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z6233 u80 80),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1470,(R (R (R Z2776 u22 22) u38 38) u182 182),Z4148⟩,⟨⟨Z674,(R (R (R Z6784 u68 68) u80 80) u99 99),Z674,Z674⟩,(R u24 Z1626 24),(R u121 Z2976 121),(R Z4360 u22 22)⟩,⟨⟨Z914,(R (R Z7271 u104 104) u128 128),Z914,Z914⟩,Z2126,Z3276,Z4616⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7747 u98 98) u104 104) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2445,Z3858,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R Z5093 u22 22),(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,Z1355,(R Z2567 u52 52),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z6365 u99 99),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1528,(R Z2829 u183 183),Z4202⟩,⟨⟨Z726,(R (R Z6882 u68 68) u128 128),Z726,Z726⟩,(R u37 Z1880 37),(R u116 (R u108 Z3098 108) 116),Z4414⟩,⟨⟨(R u24 Z990 24),(R (R (R Z7445 u80 80) u98 98) u104 104),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u108 Z2265 108),Z3460,Z4688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5957 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1393 91),(R u116 Z2680 116),Z4058⟩,⟨⟨Z512,(R Z6564 u98 98),Z512,Z512⟩,Z1546,(R u24 Z2869 24),Z4266⟩,⟨⟨(R Z774 u80 80),(R Z7135 u98 98),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 Z1904 101),Z3193,Z4468⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z7528 u98 98),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,(R u101 Z2322 101),Z3593,(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6113,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1425 91),(R u37 Z2712 37),Z4116⟩,⟨⟨Z618,(R (R Z6625 u104 104) u128 128),Z618,Z618⟩,(R u91 Z1591 91),(R u57 Z2947 57),(R Z4320 u22 22)⟩,⟨⟨Z830,(R Z7207 u104 104),Z830,Z830⟩,(R (R (R Z2032 u36 36) u38 38) u168 168),(R Z3262 u128 128),Z4536⟩,⟨⟨(R u24 Z1206 24),(R Z7702 u99 99),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2415,Z3791,(R (R (R Z4810 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z343,(R Z6294 u80 80),Z343,Z343⟩,(R Z1495 u85 85),Z2792,Z4160⟩,⟨⟨(R u6 Z679 6),(R (R Z6805 u68 68) u128 128),(R u6 Z679 6),(R u6 Z679 6)⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u121 Z2980 121),(R Z4368 u22 22)⟩,⟨⟨Z930,Z7309,Z930,Z930⟩,(R u108 Z2159 108),Z3280,Z4634⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7773 u99 99) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2455,Z3875,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1378 91),(R u116 Z2580 116),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z472,(R Z6372 u104 104),Z472,Z472⟩,Z1534,Z2841,Z4238⟩,⟨⟨Z733,(R Z7068 u80 80),Z733,Z733⟩,(R u101 Z1890 101),(R u57 Z3124 57),Z4426⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z7453 u80 80) u99 99) u104 104),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u108 (R u100 Z2269 100) 108),Z3512,Z4708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5998 u68 68) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1397 27),(R u116 Z2684 116),Z4066⟩,⟨⟨(R u27 Z531 27),(R Z6594 u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1554 27),(R Z2880 u52 52),Z4280⟩,⟨⟨Z780,(R Z7143 u99 99),Z780,Z780⟩,(R u37 Z1960 37),(R (R Z3207 u110 110) u128 128),Z4494⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),(R Z7536 u99 99),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,(R u46 Z2348 46),Z3718,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6158,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1446,(R u37 (R u21 Z2720 21) 37),Z4128⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z6739 u68 68) u99 99),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,(R u91 Z1598 91),(R u57 Z2951 57),(R Z4334 u22 22)⟩,⟨⟨(R u65 Z859 65),(R (R Z7249 u98 98) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z3268,Z4544⟩,⟨⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R Z7710 u104 104),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,Z2429,Z3829,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R (R Z6312 u80 80) u98 98),(R Z350 u72 72),(R Z350 u72 72)⟩,Z1501,Z2800,Z4170⟩,⟨⟨Z683,(R (R (R Z6840 u68 68) u98 98) u104 104),Z683,Z683⟩,(R u37 (R u1 Z1666 1) 37),(R u57 (R u27 Z3003 27) 57),Z4376⟩,⟨⟨Z934,(R (R Z7362 u99 99) u104 104),Z934,Z934⟩,(R Z2193 u44 44),Z3284,Z4644⟩,⟨⟨Z1324,(R Z7794 u99 99),Z1324,Z1324⟩,(R u57 Z2497 57),(R (R Z3976 u8 8) u72 72),(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5329,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1382 91),Z2606,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R Z484 u138 138),(R Z6504 u104 104),(R Z484 u138 138),(R Z484 u138 138)⟩,Z1538,Z2855,Z4248⟩,⟨⟨Z763,(R (R Z7074 u80 80) u104 104),Z763,Z763⟩,(R u101 Z1894 101),(R u121 Z3143 121),Z4442⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z7465 u80 80) u104 104),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R u46 (R u37 Z2284 37) 46),Z3568,Z4716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6026 u68 68) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1401 27),(R u116 Z2688 116),Z4078⟩,⟨⟨Z567,(R Z6609 u104 104),Z567,Z567⟩,(R u27 Z1565 27),(R u57 Z2917 57),Z4296⟩,⟨⟨Z787,(R (R Z7151 u104 104) u128 128),Z787,Z787⟩,(R u37 Z1970 37),Z3219,Z4508⟩,⟨⟨(R u21 Z1160 21),(R Z7544 u104 104),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R u46 (R Z2354 u38 38) 46) u174 174),Z3763,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R Z6194 u98 98),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,(R u21 Z1455 21),(R u101 Z2740 101),Z4136⟩,⟨⟨Z670,(R (R Z6763 u68 68) u128 128),Z670,Z670⟩,(R u24 Z1620 24),(R u57 Z2956 57),(R Z4348 u22 22)⟩,⟨⟨Z898,(R Z7263 u99 99),Z898,Z898⟩,Z2112,Z3272,Z4552⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R (R (R Z7740 u98 98) u99 99) u128 128),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152)⟩,Z2435,Z3837,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z6319 u80 80) u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1510,Z2804,Z4182⟩,⟨⟨(R u46 (R u6 Z689 6) 46),(R (R Z6853 u68 68) u99 99),(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,(R (R (R Z1734 u36 36) u38 38) u162 162),(R u121 (R u91 Z3029 91) 121),Z4392⟩,⟨⟨(R u27 Z945 27),(R Z7397 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 (R u100 Z2251 100) 108),Z3337,Z4662⟩,⟨⟨Z1331,(R Z7810 u104 104),Z1331,Z1331⟩,Z2551,(R (R Z3986 u8 8) u72 72),(R (R Z4898 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4910,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1351,(R Z2563 u52 52),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z6345 u80 80) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1525 u22 22) u158 158),Z2815,Z4192⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z6862 u68 68) u104 104) u128 128),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R (R Z1789 u36 36) u163 163),(R Z3074 u52 52),Z4406⟩,⟨⟨(R u91 Z980 91),(R (R Z7436 u80 80) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2261 108),Z3432,Z4672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5492 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1388 91),(R u116 Z2677 116),Z4050⟩,⟨⟨Z509,(R (R Z6540 u98 98) u104 104),Z509,Z509⟩,Z1543,(R u24 Z2863 24),Z4260⟩,⟨⟨(R Z771 u80 80),(R Z7119 u99 99),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u101 Z1901 101),Z3173,Z4460⟩,⟨⟨Z1139,(R (R Z7487 u80 80) u128 128),Z1139,Z1139⟩,(R u101 Z2313 101),Z3578,Z4728⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6109 u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1422 91),(R u116 Z2695 116),Z4108⟩,⟨⟨(R u108 Z595 108),(R Z6621 u104 104),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1585 91),(R u121 Z2941 121),Z4308⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z7191 u80 80),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,(R u101 Z1998 101),(R Z3258 u128 128),Z4528⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z7696 u98 98) u128 128),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2406 u175 175),Z3784,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z300,Z6249,Z300,Z300⟩,Z1483,(R (R (R Z2777 u22 22) u38 38) u182 182),Z4154⟩,⟨⟨(R u46 Z675 46),(R (R (R Z6785 u68 68) u80 80) u104 104),(R u46 Z675 46),(R u46 Z675 46)⟩,(R (R Z1653 u80 80) u88 88),(R u121 Z2977 121),(R Z4362 u22 22)⟩,⟨⟨Z920,(R (R Z7298 u80 80) u99 99),Z920,Z920⟩,(R u46 Z2134 46),Z3277,Z4618⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7766 u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u46 Z2449 46),Z3859,(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5095 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1356,(R u116 Z2568 116),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z459,(R Z6369 u104 104),Z459,Z459⟩,Z1529,(R Z2830 u183 183),Z4210⟩,⟨⟨Z728,(R (R Z6883 u68 68) u128 128),Z728,Z728⟩,(R u37 Z1885 37),(R u57 Z3106 57),Z4416⟩,⟨⟨(R u24 Z995 24),(R (R Z7450 u80 80) u98 98),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u108 (R u100 Z2266 100) 108),Z3463,Z4692⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z5970 u68 68) u80 80),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1394,(R u116 (R u100 Z2681 100) 116),Z4060⟩,⟨⟨(R u27 Z518 27),(R (R Z6569 u99 99) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1549,(R u24 Z2874 24),Z4268⟩,⟨⟨(R Z775 u80 80),(R (R Z7137 u99 99) u104 104),(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R (R (R Z1957 u70 70) u98 98) u104 104) u110 110),Z3202,Z4470⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z7529 u98 98),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u46 Z2341 46),Z3595,(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6125,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1426 91),(R u37 Z2714 37),Z4120⟩,⟨⟨Z621,(R (R Z6626 u104 104) u128 128),Z621,Z621⟩,(R u91 Z1592 91),(R u57 Z2948 57),(R Z4324 u22 22)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7238 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z3265,Z4538⟩,⟨⟨(R u24 Z1208 24),(R (R Z7704 u99 99) u128 128),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2416,Z3826,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z6305 u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1496,Z2794,Z4162⟩,⟨⟨(R u46 (R u6 Z680 6) 46),(R (R Z6830 u68 68) u99 99),(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u121 Z2981 121),Z4370⟩,⟨⟨Z931,(R Z7312 u104 104),Z931,Z931⟩,(R (R Z2168 u98 98) u110 110),Z3281,Z4636⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7774 u99 99) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z3880,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1379 91),(R u116 Z2582 116),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z475,(R Z6501 u104 104),Z475,Z475⟩,Z1535,Z2850,Z4240⟩,⟨⟨Z747,(R Z7071 u80 80),Z747,Z747⟩,(R u101 Z1891 101),(R u121 Z3132 121),Z4428⟩,⟨⟨(R Z1013 u52 52),(R (R Z7458 u80 80) u99 99),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2272 108),Z3563,Z4710⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z5999 u68 68) u104 104),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u27 Z1398 27),(R u116 (R u100 Z2685 100) 116),Z4070⟩,⟨⟨(R u91 Z557 91),(R (R Z6597 u99 99) u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1559 27),(R u116 Z2886 116),Z4286⟩,⟨⟨Z781,(R (R Z7144 u99 99) u128 128),Z781,Z781⟩,(R u37 Z1961 37),(R (R Z3208 u110 110) u128 128),Z4498⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R (R Z7538 u99 99) u128 128),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R (R u46 (R Z2350 u38 38) 46) u174 174),Z3721,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6166 u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R u101 Z2729 101),(R Z4130 u22 22)⟩,⟨⟨Z665,(R (R Z6740 u68 68) u104 104),Z665,Z665⟩,Z1606,(R u57 Z2953 57),(R Z4340 u22 22)⟩,⟨⟨(R u65 Z866 65),(R Z7254 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u57 Z2067 57),Z3269,Z4546⟩,⟨⟨(R (R u24 (R Z1223 u22 22) 24) u152 152),(R (R Z7711 u104 104) u128 128),(R (R u24 (R Z1223 u22 22) 24) u152 152),(R (R u24 (R Z1223 u22 22) 24) u152 152)⟩,Z2430,Z3830,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨Z352,(R (R Z6314 u80 80) u99 99),Z352,Z352⟩,Z1504,Z2801,Z4174⟩,⟨⟨(R u6 Z685 6),(R (R (R Z6847 u68 68) u98 98) u128 128),(R u6 Z685 6),(R u6 Z685 6)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 (R u27 Z3012 27) 57),Z4378⟩,⟨⟨Z935,(R Z7374 u104 104),Z935,Z935⟩,(R u108 Z2197 108),(R Z3288 u192 192),Z4650⟩,⟨⟨Z1325,(R (R Z7795 u99 99) u128 128),Z1325,Z1325⟩,Z2537,(R (R Z3978 u8 8) u72 72),(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5462 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1383 91),(R Z2616 u52 52),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z501,Z6525,Z501,Z501⟩,Z1539,Z2856,Z4252⟩,⟨⟨Z764,(R Z7079 u80 80),Z764,Z764⟩,(R u101 Z1896 101),(R u121 Z3144 121),Z4446⟩,⟨⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R Z7466 u80 80) u104 104),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,(R u46 (R u37 Z2285 37) 46),Z3570,Z4718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6027 u68 68) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1402 27),(R u116 (R u100 Z2690 100) 116),Z4086⟩,⟨⟨Z570,(R Z6617 u104 104),Z570,Z570⟩,(R u27 Z1566 27),(R u57 Z2926 57),Z4298⟩,⟨⟨Z789,(R Z7171 u128 128),Z789,Z789⟩,(R u37 Z1971 37),Z3233,Z4512⟩,⟨⟨(R u21 Z1164 21),(R (R Z7545 u104 104) u128 128),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R u46 (R Z2355 u38 38) 46) u174 174),Z3775,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R Z6201 u104 104),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,(R u21 Z1456 21),Z2753,Z4138⟩,⟨⟨Z671,(R (R Z6770 u68 68) u99 99),Z671,Z671⟩,(R u24 Z1621 24),(R u121 Z2973 121),(R Z4354 u22 22)⟩,⟨⟨(R (R Z904 u22 22) u146 146),(R Z7267 u104 104),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,Z2117,Z3273,Z4598⟩,⟨⟨Z1254,(R (R Z7743 u98 98) u104 104),Z1254,Z1254⟩,(R u46 Z2437 46),Z3839,(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z6320 u80 80) u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1512,Z2805,Z4184⟩,⟨⟨(R u46 (R u6 Z691 6) 46),(R (R (R Z6855 u68 68) u99 99) u128 128),(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,(R (R (R Z1735 u36 36) u38 38) u162 162),(R u121 (R u91 Z3038 91) 121),Z4394⟩,⟨⟨(R u27 Z954 27),(R (R Z7401 u80 80) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2253 108),Z3339,Z4664⟩,⟨⟨Z1344,(R (R Z7811 u104 104) u128 128),Z1344,Z1344⟩,Z2558,(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z4899 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4914,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1352,(R Z2564 u52 52),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z6346 u80 80) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1526 u22 22) u158 158),Z2817,(R Z4196 u22 22)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R (R Z6877 u68 68) u128 128),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,(R Z1791 u163 163),(R (R Z3076 u44 44) u52 52),Z4408⟩,⟨⟨Z985,(R Z7441 u80 80),Z985,Z985⟩,(R u108 Z2262 108),Z3433,Z4678⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5734,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1389 91),(R u116 Z2678 116),Z4052⟩,⟨⟨Z510,(R Z6558 u98 98),Z510,Z510⟩,Z1544,Z2867,Z4262⟩,⟨⟨(R Z772 u80 80),(R Z7120 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 Z1902 101),(R u46 Z3174 46),Z4462⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z7514 u104 104),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,(R u101 Z2316 101),Z3579,Z4730⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6110 u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z1423 91),(R u37 Z2703 37),Z4112⟩,⟨⟨(R u108 Z607 108),(R Z6622 u104 104),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u91 Z1586 91),(R u121 Z2945 121),Z4312⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R Z7192 u80 80) u98 98),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,(R u101 Z1999 101),(R Z3259 u128 128),Z4530⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z7697 u99 99) u104 104),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2411,Z3786,(R (R (R Z4806 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z6257 u99 99),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,Z1489,(R (R (R Z2779 u22 22) u38 38) u182 182),Z4156⟩,⟨⟨(R u6 Z676 6),(R (R (R Z6792 u68 68) u80 80) u128 128),(R u6 Z676 6),(R u6 Z676 6)⟩,(R (R Z1654 u88 88) u128 128),(R u121 Z2978 121),(R Z4364 u22 22)⟩,⟨⟨Z922,(R (R Z7299 u80 80) u104 104),Z922,Z922⟩,(R u46 Z2135 46),Z3278,Z4620⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7767 u98 98) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u46 Z2450 46),Z3861,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5100 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1358,(R u116 Z2571 116),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z463,(R Z6370 u104 104),Z463,Z463⟩,Z1531,Z2837,Z4222⟩,⟨⟨Z729,(R Z7038 u80 80),Z729,Z729⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R u57 Z3110 57),Z4420⟩,⟨⟨(R u24 Z1000 24),(R (R Z7451 u80 80) u98 98),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u108 (R u100 Z2267 100) 108),Z3465,Z4700⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5973 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1395 27),(R u116 Z2682 116),(R Z4062 u22 22)⟩,⟨⟨(R u27 Z522 27),(R (R Z6570 u99 99) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1550,(R u24 Z2875 24),Z4270⟩,⟨⟨Z776,(R Z7140 u99 99),Z776,Z776⟩,Z1958,(R (R Z3205 u110 110) u128 128),Z4482⟩,⟨⟨Z1148,(R (R Z7530 u98 98) u128 128),Z1148,Z1148⟩,(R u46 Z2342 46),Z3620,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6134 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1427 91),(R u37 (R u21 Z2716 21) 37),Z4122⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z6706 u128 128),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,(R u91 Z1596 91),(R u57 Z2949 57),(R Z4326 u22 22)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7239 u99 99),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z3266,Z4540⟩,⟨⟨(R u24 Z1210 24),(R Z7707 u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2418,Z3827,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z6306 u80 80),(R Z348 u72 72),(R Z348 u72 72)⟩,(R Z1499 u85 85),Z2797,Z4164⟩,⟨⟨(R u46 Z681 46),(R (R Z6831 u68 68) u104 104),(R u46 Z681 46),(R u46 Z681 46)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u121 Z2982 121),Z4372⟩,⟨⟨Z932,(R Z7345 u104 104),Z932,Z932⟩,Z2170,Z3282,Z4640⟩,⟨⟨Z1307,(R (R (R Z7775 u99 99) u104 104) u128 128),Z1307,Z1307⟩,(R u57 Z2490 57),Z3881,(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1380 91),(R Z2592 u98 98),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z478,(R Z6502 u104 104),Z478,Z478⟩,Z1536,Z2853,Z4244⟩,⟨⟨Z749,(R (R Z7072 u80 80) u98 98),Z749,Z749⟩,(R u101 Z1892 101),(R u121 Z3138 121),Z4434⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7460 u80 80) u99 99) u128 128),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u46 (R u37 Z2278 37) 46),Z3564,Z4712⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z6000 u68 68) u104 104),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u27 Z1399 27),(R u116 Z2686 116),Z4072⟩,⟨⟨Z560,(R (R Z6598 u99 99) u128 128),Z560,Z560⟩,(R u27 Z1560 27),(R (R (R Z2909 u88 88) u104 104) u128 128),Z4288⟩,⟨⟨Z783,(R Z7149 u104 104),Z783,Z783⟩,(R u37 Z1962 37),(R (R Z3210 u110 110) u128 128),Z4504⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z7541 u104 104),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R (R u46 (R Z2351 u38 38) 46) u174 174),Z3722,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),(R Z6173 u80 80),(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,(R u21 Z1449 21),(R u101 Z2732 101),(R Z4132 u22 22)⟩,⟨⟨Z666,(R (R Z6755 u68 68) u99 99),Z666,Z666⟩,(R u24 Z1608 24),(R u57 Z2954 57),(R Z4342 u22 22)⟩,⟨⟨Z883,(R (R Z7256 u98 98) u128 128),Z883,Z883⟩,(R u57 Z2070 57),Z3270,Z4548⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R (R (R Z7733 u98 98) u99 99) u104 104),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152)⟩,Z2432,Z3833,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,(R (R Z6317 u80 80) u104 104),Z406,Z406⟩,Z1506,Z2802,Z4176⟩,⟨⟨(R u46 (R u6 Z686 6) 46),(R (R (R Z6848 u68 68) u99 99) u104 104),(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 (R u27 Z3014 27) 57),Z4380⟩,⟨⟨Z936,(R Z7375 u104 104),Z936,Z936⟩,(R u108 Z2203 108),Z3331,Z4658⟩,⟨⟨Z1329,(R (R Z7796 u99 99) u128 128),Z1329,Z1329⟩,Z2541,(R (R Z3980 u8 8) u72 72),(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5474 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1384 91),(R u116 Z2621 116),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z506,(R (R Z6537 u98 98) u104 104),Z506,Z506⟩,Z1540,Z2857,(R Z4254 u22 22)⟩,⟨⟨Z765,(R (R Z7081 u80 80) u128 128),Z765,Z765⟩,(R u101 Z1897 101),Z3155,Z4452⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R Z7467 u80 80) u104 104) u128 128),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,(R u37 Z2287 37),Z3572,Z4720⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6028 u68 68) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1403 27),(R u116 Z2691 116),Z4090⟩,⟨⟨Z576,(R Z6618 u104 104),Z576,Z576⟩,(R u27 Z1570 27),(R u57 Z2929 57),Z4300⟩,⟨⟨Z790,(R Z7173 u80 80),Z790,Z790⟩,(R u37 Z1972 37),Z3234,Z4518⟩,⟨⟨Z1193,Z7564,Z1193,Z1193⟩,Z2382,Z3776,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R Z6202 u104 104),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,(R u21 Z1461 21),Z2758,Z4142⟩,⟨⟨Z672,(R (R Z6771 u68 68) u104 104),Z672,Z672⟩,Z1622,(R u121 Z2974 121),(R Z4356 u22 22)⟩,⟨⟨(R (R Z906 u22 22) u146 146),(R Z7269 u104 104),(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,(R u46 Z2122 46),Z3274,Z4608⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7745 u98 98) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 Z2438 46),Z3840,(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z6329 u80 80),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1513,Z2806,Z4186⟩,⟨⟨Z703,(R (R Z6858 u68 68) u104 104),Z703,Z703⟩,(R (R Z1737 u38 38) u162 162),(R u121 (R u91 Z3040 91) 121),Z4396⟩,⟨⟨(R u91 Z967 91),(R (R Z7403 u80 80) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 (R u100 Z2254 100) 108),Z3341,Z4666⟩,⟨⟨Z1347,(R Z7815 u104 104),Z1347,Z1347⟩,Z2560,(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z4900 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15750 ok15750)
