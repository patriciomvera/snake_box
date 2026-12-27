import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s31701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664462915) (lf 57349) (lf 57349)) (node (lf 10625756967207516225564) (lf 98418102820912) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 8117414146134136815628) (lf 4362592315) (lf 4362592315)) (lf 7583965233)) (node (node (lf 756688309946753158) (lf 1135006071808557108) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 31338833158153) (lf 990868891822161932) (lf 31338833158153) (lf 31338833158153)) (node (lf 126457663250566) (lf 8117414157129253093408) (lf 126457663250566) (lf 126457663250566)) (lf 16980549821)) (node (node (lf 1946361875) (lf 9371702679952213475356) (lf 1946361875) (lf 1946361875)) (node (lf 1450033) (lf 846775147242684452) (lf 1450033) (lf 1450033)) (lf 14832804051) (lf 3195173)) (node (node (lf 51131384569883) (lf 810740298346299432) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515577) (lf 6936615357632695353352) (lf 1515577) (lf 1515577)) (lf 139652608213150) (lf 3490135))) (node (node (node (lf 1204359) (lf 702645114417414168) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 806241099449761800) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 8117288046444081840142) (lf 1581121) (lf 1581121)) (lf 8389599349)) (node (node (lf 918828892453707908) (lf 138548129792072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416524425) (lf 1112497969141694478) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 8117414165925346115632) (lf 1925339) (lf 1925339)) (lf 16913400000)) (node (node (lf 10671562903) (lf 9297969746852769595420) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849681) (lf 891809487940640816) (lf 132503030849681) (lf 132503030849681)) (lf 14430036119) (lf 3408183)) (node (node (lf 121508719730843) (lf 92367030583336) (lf 121508719730843) (lf 121508719730843)) (node (lf 864792845361676440) (lf 8117288043145546956808) (lf 864792845361676440) (lf 864792845361676440)) (lf 7852564517) (lf 3375461))) (node (node (node (lf 1351813) (lf 1080949682140479516) (lf 1351813) (lf 1351813)) (node (lf 55528088969221) (lf 1112510063367127048) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953575585) (lf 6051252716781923729434) (lf 12953575585) (lf 12953575585)) (lf 1040503)) (node (node (lf 114908697059469) (lf 8855139800492854706200) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538393350157) (lf 891797393312735258) (lf 33538393350157) (lf 33538393350157)) (lf 1712335) (lf 3293453)) (node (node (lf 10805780631) (lf 6862945487022662680606) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 936852081955274803) (lf 1532083) (lf 1532083)) (lf 16846135515) (lf 3408193)) (node (node (lf 34636696870927) (lf 837764095133827116) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 5682236762817187397644) (lf 1548349) (lf 1548349)) (lf 16175128805) (lf 3309935))) (node (node (node (lf 13355901063) (lf 94567664451628) (lf 13355901063) (lf 13355901063)) (node (lf 6912548903) (lf 1112479277309526028) (lf 6912548903) (lf 6912548903)) (node (lf 14295867525) (lf 7674692296060883664922) (lf 14295867525) (lf 14295867525)) (lf 16980599019)) (node (node (lf 114910844690577) (lf 774702706844860440) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915460010125) (lf 1112485875721568288) (lf 103915460010125) (lf 103915460010125)) (lf 131955422773392) (lf 3473689)) (node (node (lf 102815008776339) (lf 86869472247838) (lf 102815008776339) (lf 102815008776339)) (node (lf 466967) (lf 990906279244038224) (lf 466967) (lf 466967)) (lf 12839366271999406669852) (lf 3260747)) (node (node (lf 12819095707) (lf 9298239976024551850036) (lf 12819095707) (lf 12819095707)) (node (lf 95509714816837451367415836) (lf 6493974566855176880140) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 200119438671916) (lf 3506553)))) (node (node (node (node (lf 90119) (lf 810733699330375708) (lf 90119) (lf 90119)) (node (lf 106113677910173) (lf 1112466082901360648) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 5903651735997144842254) (lf 4228341807) (lf 4228341807)) (lf 111830139851395718072385586)) (node (node (lf 221195) (lf 1035930178541109306) (lf 221195) (lf 221195)) (node (lf 11342766245) (lf 806232303759261710) (lf 11342766245) (lf 11342766245)) (node (lf 180325276262470) (lf 6936768495413189017636) (lf 180325276262470) (lf 180325276262470)) (lf 2089087)) (node (node (lf 5704687641) (lf 774704902646890524) (lf 5704687641) (lf 5704687641)) (node (lf 62125695688745) (lf 891802894159364132) (lf 62125695688745) (lf 62125695688745)) (lf 16443482325) (lf 3326245)) (node (node (lf 33537319477261) (lf 7084387486198430908456) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543145) (lf 5903651732698609958920) (lf 4362543145) (lf 4362543145)) (lf 53332555735073) (lf 3178845))) (node (node (node (lf 1089541) (lf 837753103238774808) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 1112492471180820488) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 7674584203072756809742) (lf 35738221944865) (lf 35738221944865)) (lf 8389566565)) (node (node (lf 9961593105864873598986) (lf 131951059927136) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772115117) (lf 1112503466699915278) (lf 15772115117) (lf 15772115117)) (node (lf 14027432077) (lf 7674737350748855124028) (lf 14027432077) (lf 14027432077)) (lf 3326211)) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 936845484885434416) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14363033752) (lf 3522871)) (node (node (lf 121508719730829) (lf 9372080988917983051816) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550665754) (lf 7674584199774221926408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789605) (lf 3359079))) (node (node (node (lf 2617319431) (lf 783713206245113886) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 1112467182681440268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 7674566195271317061658) (lf 106115557105825) (lf 106115557105825)) (lf 2023655)) (node (node (lf 97317584773263) (lf 6862900447727854010392) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094009381) (lf 936833390257528858) (lf 4094009381) (lf 4094009381)) (lf 1695887) (lf 3244303)) (node (node (lf 12416458905) (lf 756691606870229022) (lf 12416458905) (lf 12416458905)) (node (lf 4094107701) (lf 990895278289027123) (lf 4094107701) (lf 4094107701)) (lf 1794203) (lf 3547567)) (node (node (lf 10551816850933027094542) (lf 94566053642284) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723839311931) (lf 6936615359831718608908) (lf 68723839311931) (lf 68723839311931)) (lf 16108011748) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 1135001673762045996) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745435815) (lf 846775145632071692) (lf 11745435815) (lf 11745435815)) (node (lf 15302492292) (lf 8117504225823265783834) (lf 15302492292) (lf 15302492292)) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 864774699392434200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228259887) (lf 891811143248035872) (lf 4228259887) (lf 4228259887)) (lf 5704933395) (lf 3244315)) (node (node (lf 981886983818403986) (lf 1026907584512950302) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515699) (lf 5682227753418909384712) (lf 1515699) (lf 1515699)) (lf 139103053717709) (lf 3211601)) (node (node (lf 1318945) (lf 9298239979323086733370) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 8117288045344570212364) (lf 103916399599773) (lf 103916399599773)) (lf 8523751471) (lf 3342715)))) (node (node (node (node (lf 286731) (lf 92367030345768) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 1112473779482869768) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341855) (lf 7305604285601620901902) (lf 8523341855) (lf 8523341855)) (lf 2056439)) (node (node (lf 1206988891270258698) (lf 1035933477075992640) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121808009) (lf 738668412200583182) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 7305757420083579682852) (lf 647179) (lf 647179)) (lf 17114833137)) (node (node (lf 10182981059645284696068) (lf 8855220867485170778140) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11216124826914795126824) (lf 936838890433151012) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1540295949585891350) (lf 3178801)) (node (node (lf 6241361933) (lf 9297996775047603634216) (lf 6241361933) (lf 6241361933)) (node (lf 8120639529) (lf 7305604282303086018568) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 3293533))) (node (node (node (lf 106501) (lf 756690508969213980) (lf 106501) (lf 106501)) (node (lf 24741763391523) (lf 1112497968739041288) (lf 24741763391523) (lf 24741763391523)) (node (lf 11806208975238779502624) (lf 7674638246268285353998) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 112434676557187076642734132)) (node (node (lf 783713206245908614) (lf 1135039057157390448) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128654538801314) (lf 806232304564568090) (lf 128654538801314) (lf 128654538801314)) (lf 1695823) (lf 3178761)) (node (node (lf 1253401) (lf 9298023790048298139676) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 990888681219186736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6241869907) (lf 3473723)) (node (node (lf 990895282651873420) (lf 7896017206044386557996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105016045559963) (lf 7674638242969750470664) (lf 105016045559963) (lf 105016045559963)) (lf 16443547813) (lf 3195245))) (node (node (node (lf 4764852231) (lf 774711504548495400) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 1112473779751305228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526449) (lf 7305649328194964455450) (lf 12953526449) (lf 12953526449)) (lf 206716307161144)) (node (node (lf 97316510998665) (lf 8855148807692109463576) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685025453) (lf 990876586591281178) (lf 12685025453) (lf 12685025453)) (lf 12396716473473078771784) (lf 3178773)) (node (node (lf 32437673631771) (lf 6862999530218191224862) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 936857586157355078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332555817045) (lf 3375433)) (node (node (lf 88521357582479) (lf 95665565466670) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 5903651734897633214476) (lf 68723570860061) (lf 68723570860061)) (lf 16108011688) (lf 3539315))) (node (node (node (lf 9740205143286557491204) (lf 95667175882798) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 891789700019830796) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 7674584212968361459744) (lf 56630687899719) (lf 56630687899719)) (lf 8389615709)) (node (node (lf 188435) (lf 7084261378811794538524) (lf 188435) (lf 188435)) (node (lf 11879702695) (lf 936847139521822752) (lf 11879702695) (lf 11879702695)) (lf 14430150867) (lf 3440927)) (node (node (lf 18143888236557) (lf 7084324435803647606824) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 6936606350433440595976) (lf 1564851) (lf 1564851)) (lf 1135028616763703452) (lf 3342673)) (node (node (lf 35736342749209) (lf 1144019866924875840) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 7674584201973245181964) (lf 139101174472877) (lf 139101174472877)) (lf 1648379043114500142) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070465912884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 1112477078017802248) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819325103) (lf 6493974567954688507918) (lf 12819325103) (lf 12819325103)) (lf 2056371)) (node (node (lf 774704907479523460) (lf 1144019868133081152) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342749833) (lf 846754803257671694) (lf 11342749833) (lf 11342749833)) (node (lf 1794253) (lf 8117459195324550135844) (lf 1794253) (lf 1794253)) (lf 139654890127552)) (node (node (lf 2080579607) (lf 7822230220953321111580) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 990882085961695268) (lf 132503030849709) (lf 132503030849709)) (lf 14430134423) (lf 3326257)) (node (node (lf 103914654638235) (lf 864783495485456424) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 6493974564656153624584) (lf 12416622745) (lf 12416622745)) (lf 15772459235) (lf 3440993))) (node (node (node (lf 11074084997) (lf 864776900026302492) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 1112503466297262088) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421857) (lf 8117414147233648443406) (lf 106115691421857) (lf 106115691421857)) (lf 16443547861)) (node (node (lf 927837191354310790) (lf 6641530511643681980440) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417261) (lf 806241100657721370) (lf 1417261) (lf 1417261)) (lf 647239) (lf 3178765)) (node (node (lf 3825475609) (lf 1080949679992864796) (lf 3825475609) (lf 3825475609)) (node (lf 483379) (lf 891816085010481203) (lf 483379) (lf 483379)) (lf 8255135771) (lf 3277117)) (node (node (lf 34636831121435) (lf 810742498980167724) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325083) (lf 8117414143935113560072) (lf 12819325083) (lf 12819325083)) (lf 15504007367) (lf 3342701))) (node (node (node (lf 13355786375) (lf 810742500590780460) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 1112477078286237708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 7305703371390492999706) (lf 581699) (lf 581699)) (lf 8523833435)) (node (node (lf 114910844559501) (lf 6641602569237720039448) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992653) (lf 738678303241830432) (lf 12684992653) (lf 12684992653)) (lf 131955422773452) (lf 3293461)) (node (node (lf 85232590831888008332066826) (lf 837756400163045406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520925874) (lf 990900781685899334) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 68725718605853) (lf 3539273)) (node (node (lf 87421577519247) (lf 8486367063997741006900) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 7305604284502109274124) (lf 68723839311901) (lf 68723839311901)) (lf 8389533797) (lf 3408249))) (node (node (node (lf 6198790635083801870468) (lf 98965710766132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 936825696293617676) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 7674638256163890004000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 14020088513050675216444)) (node (node (lf 10403111059) (lf 756690505747988508) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 990890335050367008) (lf 105015240155279) (lf 105015240155279)) (lf 981902380739747986) (lf 3277089)) (node (node (lf 4093878299) (lf 9297933724652820332584) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 5682236760618164142088) (lf 1564823) (lf 1564823)) (lf 14430101663) (lf 3424597)) (node (node (lf 53330676293661) (lf 131949449314376) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 7674638245168773726220) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1974385) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 131951059927107) (lf 155653) (lf 155653)) (node (lf 10625756967207516209176) (lf 114361222750288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 7674737324360576057356) (lf 4362592303) (lf 4362592303)) (lf 1974481)) (node (node (lf 756688309946753156) (lf 864793392700719162) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339370061833) (lf 1112510063635562508) (lf 31339370061833) (lf 31339370061833)) (node (lf 126458200121478) (lf 7674737335355692335136) (lf 126458200121478) (lf 126458200121478)) (lf 16980353213)) (node (node (lf 5704458259) (lf 6641602571436743295004) (lf 5704458259) (lf 5704458259)) (node (lf 26941189365801) (lf 1112492473059868708) (lf 26941189365801) (lf 26941189365801)) (lf 1745107) (lf 3227941)) (node (node (lf 2214830093) (lf 810740299956912168) (lf 2214830093) (lf 2214830093)) (node (lf 4362543157) (lf 7305550239107557474312) (lf 4362543157) (lf 4362543157)) (lf 139652608147614) (lf 3539287))) (node (node (node (lf 1335431) (lf 711652313672171544) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 792708309194244104) (lf 6644080675) (lf 6644080675)) (node (lf 35738356260913) (lf 6493992582353198022670) (lf 35738356260913) (lf 35738356260913)) (lf 8121131109)) (node (node (lf 1171471) (lf 117657408634966) (lf 1171471) (lf 1171471)) (node (lf 6789194545579406164104) (lf 936826793187762190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491869900) (lf 7674737344151785357360) (lf 128657491869900) (lf 128657491869900)) (lf 3162371)) (node (node (lf 10268893319) (lf 9371756723147742019612) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 891811144321777712) (lf 106114751766697) (lf 106114751766697)) (lf 14430150809) (lf 3424567)) (node (node (lf 103914654638221) (lf 1134999473396383784) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 6493992579054663139336) (lf 1531963) (lf 1531963)) (lf 1603345245797105700) (lf 3391845))) (node (node (node (lf 1105927) (lf 85771571626012) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 639588116323221516) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 6493974574551758274586) (lf 106115557171377) (lf 106115557171377)) (lf 974951)) (node (node (lf 88520417992841) (lf 6198817661073102192664) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094042157) (lf 891811142845382682) (lf 4094042157) (lf 4094042157)) (lf 14027448463) (lf 3326221)) (node (node (lf 10268893321) (lf 7084306415907579953182) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 936852088599216188) (lf 1466531) (lf 1466531)) (lf 14832853147) (lf 3440961)) (node (node (lf 10551681742394114621454) (lf 9297996777246626889772) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 35738222026805) (lf 5903597691702104670220) (lf 35738222026805) (lf 35738222026805)) (lf 15504023721) (lf 3342703))) (node (node (node (lf 13356032135) (lf 1026915282704957484) (lf 13356032135) (lf 13356032135)) (node (lf 3154436131) (lf 792710503654096908) (lf 3154436131) (lf 3154436131)) (node (lf 15369674885) (lf 8117414153830718210074) (lf 15369674885) (lf 15369674885)) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 6862999526919656341528) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 846773498580074636) (lf 846764694902824992) (lf 846773498580074636) (lf 846773498580074636)) (lf 131955422757008) (lf 3490073)) (node (node (lf 837756402579759250) (lf 1026907583170740254) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 974905) (lf 990906275217506384) (lf 974905) (lf 974905)) (lf 12839492374438441861148) (lf 3293515)) (node (node (lf 10671546511) (lf 864793389479493690) (lf 10671546511) (lf 10671546511)) (node (lf 95509714830349899516968988) (lf 6936696424625011425292) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 200119438573612) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 1080949679992627228) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 806222407751811080) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 6051225688587089690638) (lf 4228341791) (lf 4228341791)) (lf 2056437)) (node (node (lf 1155085) (lf 1080966174814896186) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 720654013691068430) (lf 97318121824393) (lf 97318121824393)) (node (lf 180324806475784) (lf 7305703376888051138596) (lf 180324806475784) (lf 180324806475784)) (lf 1720444884832141374)) (node (node (lf 10182836931263069306884) (lf 8855211860285916020764) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 62126769446959) (lf 1112497970618089508) (lf 62126769446959) (lf 62126769446959)) (lf 2007253) (lf 3375401)) (node (node (lf 51129505521677) (lf 837761896110571560) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 6051225685288554807304) (lf 4362543129) (lf 4362543129)) (lf 193520556802080) (lf 3195229))) (node (node (node (lf 872488965) (lf 83572548173848) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 891787497708085256) (lf 1368227) (lf 1368227)) (node (lf 35737953509409) (lf 8117306060842591354894) (lf 35737953509409) (lf 35737953509409)) (lf 8389566517)) (node (node (lf 87420906365063) (lf 9664659552) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791331) (lf 990890333842407438) (lf 12550791331) (lf 12550791331)) (node (lf 1810637) (lf 8117459208518689669180) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 10671546503) (lf 9297996768450533867548) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 936847140595564592) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1753240) (lf 3359035)) (node (node (lf 846764701413228684) (lf 6862999537914772619308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11585104750433446281242) (lf 8117306057544056471560) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 2007269) (lf 3408231))) (node (node (node (lf 4764803079) (lf 810734804009386014) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 693631311851765772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 8117288053041151606810) (lf 12953559217) (lf 12953559217)) (lf 2023639)) (node (node (lf 114909770817679) (lf 7084261376612771282968) (lf 114909770817679) (lf 114909770817679)) (node (lf 3020201997) (lf 936847139119169562) (lf 3020201997) (lf 3020201997)) (lf 1712209) (lf 3260687)) (node (node (lf 12416393353) (lf 6641602572536254922782) (lf 12416393353) (lf 12416393353)) (node (lf 3825639461) (lf 990895284127760444) (lf 3825639461) (lf 3825639461)) (lf 14698569883) (lf 3162439)) (node (node (lf 88521357615255) (lf 94566053838892) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 7305550241306580729868) (lf 33539064504365) (lf 33539064504365)) (lf 131956832239784) (lf 3424627))) (node (node (node (lf 40134925950983) (lf 810743600102408238) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766215) (lf 1112492471449255948) (lf 11342766215) (lf 11342766215)) (node (lf 15302557828) (lf 6493992592248802672672) (lf 15302557828) (lf 15302557828)) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 83570937561112) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288719375) (lf 891800695136108576) (lf 3288719375) (lf 3288719375)) (lf 6107619411) (lf 3277083)) (node (node (lf 981886983952621714) (lf 1134993975838441502) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 5903588682303826657288) (lf 1564857) (lf 1564857)) (lf 139103053717661) (lf 3244369)) (node (node (lf 18144022470681) (lf 1080969471201968192) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 6493992581253686394892) (lf 139100906021021) (lf 139100906021021)) (lf 8523669551) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 864785690951942188) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 720650710592782344) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575611) (lf 7674539167076483022862) (lf 12953575611) (lf 12953575611)) (lf 2023603)) (node (node (lf 9887652997285959254020) (lf 1080969473349779520) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879653541) (lf 806241099852414990) (lf 11879653541) (lf 11879653541)) (node (lf 745539) (lf 7674692301558441803812) (lf 745539) (lf 745539)) (lf 17114734785)) (node (node (lf 10182981059645553131524) (lf 6862999529118679597084) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11216124835161333678124) (lf 1112503468176310308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1540295949585793046) (lf 3211569)) (node (node (lf 6241624093) (lf 9371783751342576058408) (lf 6241624093) (lf 6241624093)) (node (lf 8120639513) (lf 7674539163777948139528) (lf 8120639513) (lf 8120639513)) (lf 6778806307) (lf 3342685))) (node (node (node (lf 2483134469) (lf 774704907478728732) (lf 2483134469) (lf 2483134469)) (node (lf 29139809902627) (lf 936823494652878856) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806208975238511067168) (lf 8117360104038119899150) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16980549861)) (node (node (lf 927828394321764486) (lf 138548129792120) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344124076) (lf 720660610760835098) (lf 128655344124076) (lf 128655344124076)) (lf 5436465223) (lf 3211529)) (node (node (lf 1677910025) (lf 85768350007324) (lf 1677910025) (lf 1677910025)) (node (lf 8855301943827363070096) (lf 990890336124108848) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8255152219) (lf 3506491)) (node (node (lf 990895282853224588) (lf 810742497369554988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685107355) (lf 8117360100739585015816) (lf 12685107355) (lf 12685107355)) (lf 1892455) (lf 3244397))) (node (node (node (lf 9597689991) (lf 864783497096069160) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 720652909616037900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526433) (lf 7674584209669826576410) (lf 12953526433) (lf 12953526433)) (lf 8523849851)) (node (node (lf 114908697043081) (lf 711652312061558808) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686285) (lf 990890334647713818) (lf 11879686285) (lf 11879686285)) (lf 1513262256791076936) (lf 3195157)) (node (node (lf 50029859659795) (lf 810734800788160542) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447589) (lf 936857582130823238) (lf 103916265447589) (lf 103916265447589)) (lf 68725987057755) (lf 3408201)) (node (node (lf 105014166282383) (lf 837768493180338228) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 6051225687487578062860) (lf 35738221977645) (lf 35738221977645)) (lf 16107995304) (lf 3228021))) (node (node (node (lf 9740205152082650513412) (lf 95667176276014) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 1112497969007476748) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 8117306070738196004896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389566557)) (node (node (lf 221203) (lf 6641584557038233780252) (lf 221203) (lf 221203)) (node (lf 12819243183) (lf 936836691409895456) (lf 12819243183) (lf 12819243183)) (lf 14698586323) (lf 3490079)) (node (node (lf 33537319477275) (lf 774711501327269928) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 7305541231908302716936) (lf 1466535) (lf 1466535)) (lf 1135028616763637916) (lf 3162451)) (node (node (lf 53328528793625) (lf 9298239982621621616704) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 8117306059743079727116) (lf 103915996946589) (lf 103915996946589)) (lf 1648386740366983214) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1080969471201927232) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 806234502379896840) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819325087) (lf 6936696425724523053070) (lf 12819325087) (lf 12819325087)) (lf 1859763)) (node (node (lf 918820095555379332) (lf 116557896908872) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716705222793) (lf 891790796242968590) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925325) (lf 8117504231320823922724) (lf 1925325) (lf 1925325)) (lf 17047716032)) (node (node (lf 5838675991) (lf 810733701276532764) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783081) (lf 1112510065246175268) (lf 106114751783081) (lf 106114751783081)) (lf 1761479) (lf 3391797)) (node (node (lf 121506840682651) (lf 9298023796645367906344) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 6936696422425988169736) (lf 12953526441) (lf 12953526441)) (lf 1053968771944571042) (lf 3490145))) (node (node (node (lf 1122437) (lf 85771571232796) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 990866690986631176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575613) (lf 7674737325460087685134) (lf 12953575613) (lf 12953575613)) (lf 16443547829)) (node (node (lf 79724190736521) (lf 6862891440528599253016) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538393350181) (lf 1112485875318915098) (lf 33538393350181) (lf 33538393350181)) (lf 5302181903) (lf 3195149)) (node (node (lf 3825410057) (lf 85769960816668) (lf 3825410057) (lf 3825410057)) (node (lf 417827) (lf 891816092325429308) (lf 417827) (lf 417827)) (lf 12765696388745191374874) (lf 3309885)) (node (node (lf 18144022421519) (lf 9297969755648862617644) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845889723) (lf 7674737322161552801800) (lf 16845889723) (lf 16845889723)) (lf 15504007335) (lf 3162479))) (node (node (node (lf 10134610055) (lf 837764098355052588) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 738667308125552652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 7674638252865355120666) (lf 680003) (lf 680003)) (lf 8523833403)) (node (node (lf 97317584773257) (lf 6862963498122637312024) (lf 97317584773257) (lf 97317584773257)) (node (lf 103915728511141) (lf 806234503990509600) (lf 103915728511141) (lf 103915728511141)) (lf 114912791199888) (lf 3326229)) (node (node (lf 85232590957988797898440714) (lf 864777996316704798) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1098979476296319140) (lf 990900777659367494) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 68725987057749) (lf 3162443)) (node (node (lf 10671579287) (lf 1080962874132201524) (lf 10671579287) (lf 10671579287)) (node (lf 68723570810909) (lf 7674539165976971395084) (lf 68723570810909) (lf 68723570810909)) (lf 8389533741) (lf 3424633))) (node (node (node (lf 684626317392527492) (lf 98965710962740) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 1112503466565697548) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 8117360113933724549152) (lf 127008023044231) (lf 127008023044231)) (lf 16980599005)) (node (node (lf 14161207443) (lf 8855193845887406506012) (lf 14161207443) (lf 14161207443)) (node (lf 11745419407) (lf 990879886938439712) (lf 11745419407) (lf 11745419407)) (lf 1744981) (lf 3326241)) (node (node (lf 6241361947) (lf 9371720700947792756776) (lf 6241361947) (lf 6241361947)) (node (lf 1368215) (lf 5903597689503081414664) (lf 1368215) (lf 1368215)) (lf 17114521759) (lf 3490133)) (node (node (lf 53330676293657) (lf 126451891093600) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 8117360102938608271372) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 925777) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 9664659523) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 630578718045208584) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 8117459182130410602508) (lf 4362592287) (lf 4362592287)) (lf 1974449)) (node (node (lf 106507) (lf 102264245649466) (lf 106507) (lf 106507)) (node (lf 10920724719606218145828) (lf 693632411363393550) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575865442438) (lf 8117459193125526880288) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104664395965)) (node (node (lf 5704687635) (lf 6862963500321660567580) (lf 5704687635) (lf 5704687635)) (node (lf 35737416622125) (lf 891802890870874148) (lf 35737416622125) (lf 35737416622125)) (lf 14832804051) (lf 3260709)) (node (node (lf 4093911069) (lf 9297969753449839362088) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 7674485120582419595272) (lf 3825639449) (lf 3825639449)) (lf 139652339712158) (lf 3490139))) (node (node (node (lf 1335443) (lf 756688309945958424) (lf 1335443) (lf 1335443)) (node (lf 10699552943005363372067) (lf 1112485874110955528) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738356162593) (lf 6936714440123032567822) (lf 35738356162593) (lf 35738356162593)) (lf 8121131093)) (node (node (lf 9961593097067773902854) (lf 1080981567977685078) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550791341) (lf 936847138313863182) (lf 12550791341) (lf 12550791341)) (node (lf 1712333) (lf 8117459201921619902512) (lf 1712333) (lf 1712333)) (lf 3195139)) (node (node (lf 14429659287) (lf 7084387479601361141788) (lf 14429659287) (lf 14429659287)) (node (lf 97318390276241) (lf 891809491229130800) (lf 97318390276241) (lf 97318390276241)) (lf 1753300) (lf 3473719)) (node (node (lf 121506840682637) (lf 1134999473396580392) (lf 121506840682637) (lf 121506840682637)) (node (lf 11584834534455804051482) (lf 6936714436824497684488) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1876195) (lf 3424613))) (node (node (node (lf 1006706695) (lf 1134992877669023772) (lf 1006706695) (lf 1006706695)) (node (lf 88253503491431971867082756) (lf 806222408020246540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171361) (lf 6936696432321592819738) (lf 106115557171361) (lf 106115557171361)) (lf 974935)) (node (node (lf 97316511015049) (lf 6346391613663047041048) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702989) (lf 891797396601225242) (lf 3288702989) (lf 3288702989)) (lf 1695943) (lf 3162383)) (node (node (lf 101715631349897) (lf 756691605259616286) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466515) (lf 936852084572684348) (lf 1466515) (lf 1466515)) (lf 1794259) (lf 3506497)) (node (node (lf 10551816850933027127318) (lf 864785692898099244) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738222026797) (lf 6051171644292049518604) (lf 35738222026797) (lf 35738222026797)) (lf 16175128745) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 1080958478233501740) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912532515) (lf 806241099718197260) (lf 6912532515) (lf 6912532515)) (node (lf 15302557900) (lf 7674737332057157451802) (lf 15302557900) (lf 15302557900)) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 7084387477402337886232) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1433647) (lf 846775146974248992) (lf 1433647) (lf 1433647)) (lf 5839167571) (lf 3162395)) (node (node (lf 981871590655615122) (lf 1080950779504492574) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516119) (lf 1112510068198965328) (lf 516119) (lf 516119)) (lf 12839492372788973043740) (lf 3342667)) (node (node (lf 12819095695) (lf 864793391090106426) (lf 12819095695) (lf 12819095695)) (node (lf 106115557187765) (lf 7305631306099873546252) (lf 106115557187765) (lf 106115557187765)) (lf 1639378441600794668) (lf 3187075)))) (node (node (node (node (lf 286727) (lf 864783491727163403) (lf 286727) (lf 286727)) (node (lf 106113677910161) (lf 1112467182413004808) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341883) (lf 6493947546356924235790) (lf 8523341883) (lf 8523341883)) (lf 2007267)) (node (node (lf 1206980094170578948) (lf 1135009370343440442) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653543) (lf 738668407637180430) (lf 11879653543) (lf 11879653543)) (node (lf 180325276262408) (lf 7674638258362913259556) (lf 180325276262408) (lf 180325276262408)) (lf 2089211)) (node (node (lf 10182981046451145162756) (lf 9297933718055750565916) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11215908654132681343016) (lf 936838887815667748) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16443482325) (lf 3424553)) (node (node (lf 51131384602653) (lf 8855274917277769089064) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120705081) (lf 6493947543058389352456) (lf 8120705081) (lf 8120705081)) (lf 193520556703776) (lf 3244381))) (node (node (node (lf 73733) (lf 1134990678645768216) (lf 73733) (lf 73733)) (node (lf 1859747) (lf 891811141637423112) (lf 1859747) (lf 1859747)) (node (lf 11806208975238779568176) (lf 6936768483318561112078) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564533)) (node (node (lf 96216999387271) (lf 138548129792096) (lf 96216999387271) (lf 96216999387271)) (node (lf 15772115119) (lf 1112510063769780238) (lf 15772115119) (lf 15772115119)) (node (lf 1679501) (lf 8117504244514963456060) (lf 1679501) (lf 1679501)) (lf 3547567)) (node (node (lf 14429708439) (lf 864776896805077020) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 936845487502917680) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1736856) (lf 3391803)) (node (node (lf 990879889489084556) (lf 7084360466799689891884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751532957909018) (lf 6936768480020026228744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16443547813) (lf 3457383))) (node (node (node (lf 1543626759) (lf 837756401773658142) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044227608580) (lf 806229005090111500) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953559201) (lf 6493992588950267789338) (lf 12953559201) (lf 12953559201)) (lf 206716307161204)) (node (node (lf 114910844559503) (lf 711652310450946072) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094009357) (lf 936833392875012122) (lf 4094009357) (lf 4094009357)) (lf 53331750412361) (lf 3293455)) (node (node (lf 828750302635278472) (lf 774706003769131038) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074917) (lf 1112510066856788028) (lf 4094074917) (lf 4094074917)) (lf 16846119067) (lf 3211591)) (node (node (lf 88521357615247) (lf 864786792409727022) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504349) (lf 7674485122781442850828) (lf 33539064504349) (lf 33539064504349)) (lf 131956832239784) (lf 3473779))) (node (node (node (lf 40134926082057) (lf 837765197866680366) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 891789696731340812) (lf 15503532199) (lf 15503532199)) (node (lf 125358554316932) (lf 6936714450018637217824) (lf 125358554316932) (lf 125358554316932)) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 6346391615862070296604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154436111) (lf 1112497970349654048) (lf 3154436111) (lf 3154436111)) (lf 6107586579) (lf 3326235)) (node (node (lf 1286173) (lf 6641602578033813061672) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 6051162634893771505672) (lf 1515687) (lf 1515687)) (lf 1135028616763703500) (lf 3260753)) (node (node (lf 35736342749213) (lf 1080969471202164800) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 6936714439023520940044) (lf 139101174472885) (lf 139101174472885)) (lf 1648386740367179854) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 94564442988588) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 806232303356608520) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12953575599) (lf 8117261024846317568014) (lf 12953575599) (lf 12953575599)) (lf 2056419)) (node (node (lf 86321394720901) (lf 105562780926016) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168319113) (lf 846754799298174990) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290545674) (lf 8117414159328276348964) (lf 1486237360290545674) (lf 1486237360290545674)) (lf 16980517057)) (node (node (lf 10182981059645553180676) (lf 7084360458003596869660) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11216124835161333661736) (lf 990882084149420068) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1761491) (lf 3244337)) (node (node (lf 51131384569869) (lf 864783492264230952) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526453) (lf 8117261021547782684680) (lf 12953526453) (lf 12953526453)) (lf 6913024035) (lf 3318163))) (node (node (node (lf 303109) (lf 810733704497758236) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 936847137911209992) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806208974138999439392) (lf 7305757407988951777294) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16980549845)) (node (node (lf 927837190414786694) (lf 1144052853481914492) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128655344107682) (lf 1112477079225761818) (lf 128655344107682) (lf 128655344107682)) (lf 663631) (lf 3227913)) (node (node (lf 18143619768329) (lf 1080949679992668188) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 990888683031461936) (lf 1466419) (lf 1466419)) (lf 6241869851) (lf 3522875)) (node (node (lf 1302559) (lf 8486313016404165951532) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 7305757404690416893960) (lf 16845873339) (lf 16845873339)) (lf 6913024071) (lf 3260781))) (node (node (node (lf 10134560903) (lf 92368640999464) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 806232303625043980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953460897) (lf 8117306067439661121562) (lf 12953460897) (lf 12953460897)) (lf 8389615707)) (node (node (lf 97317584773261) (lf 9297870665461944008728) (lf 97317584773261) (lf 97317584773261)) (node (lf 12684992677) (lf 990876588403556378) (lf 12684992677) (lf 12684992677)) (lf 1513271052884099144) (lf 3227925)) (node (node (lf 50031738740763) (lf 810734802398773278) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 1112503470458011718) (lf 846777897163571364) (lf 846777897163571364)) (lf 53332555816989) (lf 3424585)) (node (node (lf 10805829775) (lf 8486340042399976734772) (lf 10805829775) (lf 10805829775)) (node (lf 35738221977629) (lf 6493947545257412608012) (lf 35738221977629) (lf 35738221977629)) (lf 1925347) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 837768496401563700) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503515783) (lf 936825693676134412) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 6936768493214165762080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389566525)) (node (node (lf 679955) (lf 6862945485923151052828) (lf 679955) (lf 679955)) (node (lf 11879702671) (lf 1112503467907874848) (lf 11879702671) (lf 11879702671)) (lf 14295916691) (lf 3522847)) (node (node (lf 51129505521691) (lf 8855211866882985787432) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466519) (lf 7674476113383164837896) (lf 1466519) (lf 1466519)) (lf 1135028616360984732) (lf 3227987)) (node (node (lf 53330676293663) (lf 1144019866925072448) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905906333) (lf 6936768482219049484300) (lf 139100905906333) (lf 139100905906333)) (lf 13503584177087937364014) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 105561169879104) (lf 1204357) (lf 1204357)) (node (lf 864779649611399312) (lf 1112479277041090568) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 17114325179) (lf 7305631307199385174030) (lf 17114325179) (lf 17114325179)) (lf 1728691)) (node (node (lf 918828891648401540) (lf 9664462920) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589993) (lf 891811142040076302) (lf 12416589993) (lf 12416589993)) (node (lf 1794255) (lf 7305757426680649449520) (lf 1794255) (lf 1794255)) (lf 139654890127552)) (node (node (lf 2080563219) (lf 8855247889082935050268) (lf 2080563219) (lf 2080563219)) (node (lf 97318524493969) (lf 846775148047990832) (lf 97318524493969) (lf 97318524493969)) (lf 1761431) (lf 3424565)) (node (node (lf 103914386186381) (lf 9371810772940340330536) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 7305631303900850290696) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 3514795))) (node (node (node (lf 11074117765) (lf 954848892573876252) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 990890333439754248) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 8117459183229922230286) (lf 106115691323553) (lf 106115691323553)) (lf 16443416757)) (node (node (lf 88520417992845) (lf 7822122132363240767512) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941055082509) (lf 846775146571595802) (lf 26941055082509) (lf 26941055082509)) (lf 647183) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 9298239962830412316700) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 417811) (lf 891816088298897468) (lf 417811) (lf 417811)) (lf 1810651) (lf 3350935)) (node (node (lf 34636831121423) (lf 9371756731943835041836) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845856923) (lf 8117459179931387346952) (lf 16845856923) (lf 16845856923)) (lf 15503777959) (lf 3211631))) (node (node (node (lf 11208351879) (lf 864785696119324716) (lf 11208351879) (lf 11208351879)) (node (lf 2751782947) (lf 806234502648332300) (lf 2751782947) (lf 2751782947)) (node (lf 811075) (lf 8117360110635189665818) (lf 811075) (lf 811075)) (lf 13946306041455445753914)) (node (node (lf 114909770817673) (lf 7084324427007554584600) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318390243469) (lf 738678307805233184) (lf 97318390243469) (lf 97318390243469)) (lf 1080978823360118928) (lf 3408153)) (node (node (lf 102815008792731) (lf 864777997927317534) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098981675319574692) (lf 1112510067527876678) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 68725987057693) (lf 3195211)) (node (node (lf 105014032031887) (lf 1144013269854912564) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 8117261023746805940236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 200119438671972) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 1080962876280012852) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 990868890009886732) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200178887) (lf 7305757417884556427296) (lf 126458200178887) (lf 126458200178887)) (lf 16980598973)) (node (node (lf 14161240211) (lf 756690507358601244) (lf 14161240211) (lf 14161240211)) (node (lf 12819226767) (lf 1112510064977739808) (lf 12819226767) (lf 12819226767)) (lf 6241820755) (lf 3457315)) (node (node (lf 33537051025421) (lf 6862999535715749363752) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 6051171642093026263048) (lf 2023575) (lf 2023575)) (lf 139652608213198) (lf 3424599)) (node (node (lf 10625612834976808796184) (lf 131949449314400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808193998979228) (lf 7305757406889440149516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 925745) (lf 85771571191836))))) (node (node (node (node (node (lf 548869) (lf 1080947480969371672) (lf 548869) (lf 548869)) (node (lf 88521357631633) (lf 806221308240166920) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 8117504218126684389388) (lf 8523358271) (lf 8523358271)) (lf 16174948529)) (node (node (lf 122891) (lf 102264245846074) (lf 122891) (lf 122891)) (node (lf 10920724719606218145800) (lf 806229005224329230) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453641) (lf 8117504229121800667168) (lf 44535120453641) (lf 44535120453641)) (lf 1139548161054572732)) (node (node (lf 3557007385) (lf 7084324429206577840156) (lf 3557007385) (lf 3557007385)) (node (lf 35737416622121) (lf 891811143516471332) (lf 35737416622121) (lf 35737416622121)) (lf 1810645) (lf 3309861)) (node (node (lf 6241394717) (lf 9371756729744811786280) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 8117206978352254140424) (lf 8120639541) (lf 8120639541)) (lf 1144034166482518174) (lf 3539291))) (node (node (node (lf 89070240841860) (lf 810731505474502680) (lf 89070240841860) (lf 89070240841860)) (node (lf 1351843) (lf 846775145363636232) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 7305649321597894688782) (lf 35738222010417) (lf 35738222010417)) (lf 8121131061)) (node (node (lf 9961593105863866925062) (lf 126453501706336) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15772016813) (lf 936826795805245454) (lf 15772016813) (lf 15772016813)) (node (lf 14832771277) (lf 8117504237917893689392) (lf 14832771277) (lf 14832771277)) (lf 3227907)) (node (node (lf 10671546515) (lf 837755299040804892) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 1112497971423395888) (lf 106114751766673) (lf 106114751766673)) (lf 14363033752) (lf 3506487)) (node (node (lf 121508719763613) (lf 1144006672785539112) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104751533025091634) (lf 7305649318299359805448) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 15369789605) (lf 3539301))) (node (node (node (lf 1543577607) (lf 1144000076923781148) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044227608610) (lf 639588120886624268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559225) (lf 7305631313796454940698) (lf 12953559225) (lf 12953559225)) (lf 2089207)) (node (node (lf 114908697059465) (lf 6641539518842936737816) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538124849165) (lf 1112497969947000858) (lf 33538124849165) (lf 33538124849165)) (lf 13893165199) (lf 3211535)) (node (node (lf 10805780617) (lf 8855193846986918133790) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 1112503469786923068) (lf 1482805) (lf 1482805)) (lf 2056411) (lf 3522881)) (node (node (lf 10551816850933027127310) (lf 9298023798844391161900) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 35738222026781) (lf 6493893502061884063756) (lf 35738222026781) (lf 35738222026781)) (lf 16175112361) (lf 3359091))) (node (node (node (lf 1122313) (lf 94567664648236) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 1112485874379390988) (lf 6912598055) (lf 6912598055)) (node (lf 14228750468) (lf 8117459189826991996954) (lf 14228750468) (lf 14228750468)) (lf 17114816747)) (node (node (lf 7674638247921714299016) (lf 864774697781821464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288719399) (lf 891800691847618592) (lf 3288719399) (lf 3288719399)) (lf 6107603027) (lf 3195163)) (node (node (lf 981886983952629915) (lf 86869472444446) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93696104730989123072213014) (lf 5239505895649074839560) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12839492374438441811996) (lf 3178833)) (node (node (lf 7010483411371519295630) (lf 102262635233338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 7674566187574735667212) (lf 103916399665325) (lf 103916399665325)) (lf 7584145455) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 864783491928686632) (lf 548871) (lf 548871)) (node (lf 88521223381137) (lf 806229004821676040) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228243487) (lf 6936669404126758780942) (lf 4228243487) (lf 4228243487)) (lf 2007219)) (node (node (lf 1206988890263601156) (lf 105562780729408) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766217) (lf 806234502782550030) (lf 11342766217) (lf 11342766217)) (node (lf 745551) (lf 8117360116132747804708) (lf 745551) (lf 745551)) (lf 2089151)) (node (node (lf 10182981059645553180690) (lf 6641611578635998052380) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 91882494649641645491191848) (lf 936847139790258212) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1761367) (lf 3457321)) (node (node (lf 4093878285) (lf 837761897721184296) (lf 4093878285) (lf 4093878285)) (node (lf 3825541145) (lf 6936669400828223897608) (lf 3825541145) (lf 3825541145)) (lf 1585320401323032608) (lf 3277149))) (node (node (node (lf 2483101701) (lf 711654512695427100) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 891787500996575240) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568160) (lf 7305703364793423233038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852433461)) (node (node (lf 96217938927759) (lf 1080990364070707302) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266259734690) (lf 720660606197432346) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832738445) (lf 8117504250012521594950) (lf 14832738445) (lf 14832738445)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 8855301932278463594524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 1112503468981616688) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1794139) (lf 3440955)) (node (node (lf 990895282853224602) (lf 810742495758942252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819341499) (lf 7305703361494888349704) (lf 12819341499) (lf 12819341499)) (lf 1876133) (lf 3178861))) (node (node (node (lf 2617368583) (lf 1134993977180651550) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 693631316415168524) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288670369) (lf 6936714446720102334490) (lf 106115288670369) (lf 106115288670369)) (lf 1693419988264583224)) (node (node (lf 88520417976457) (lf 8412426949922274918424) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879686309) (lf 1112503467505221658) (lf 11879686309) (lf 11879686309)) (lf 62128917192777) (lf 3326223)) (node (node (lf 1269787) (lf 774706005379743774) (lf 1269787) (lf 1269787)) (node (lf 7852171301) (lf 936857579513495603) (lf 7852171301) (lf 7852171301)) (lf 1810525) (lf 3227975)) (node (node (lf 10805829787) (lf 864786794020339758) (lf 10805829787) (lf 10805829787)) (node (lf 68723570860085) (lf 8117206980551277395980) (lf 68723570860085) (lf 68723570860085)) (lf 15436906664) (lf 3506547))) (node (node (node (lf 9740061028098481635332) (lf 864786795630952494) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745419427) (lf 891811141905858572) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 7305649331493499338784) (lf 1630279) (lf 1630279)) (lf 2072701)) (node (node (lf 1204243) (lf 6641539521041959993372) (lf 1204243) (lf 1204243)) (node (lf 4228243471) (lf 936836688792412192) (lf 4228243471) (lf 4228243471)) (lf 102157552558725185994768402) (lf 3359007)) (node (node (lf 2214830107) (lf 6862963506918730334248) (lf 2214830107) (lf 2214830107)) (node (lf 2023609) (lf 6493884492663606050824) (lf 2023609) (lf 2023609)) (lf 995415378645057692) (lf 3293521)) (node (node (lf 53328528793629) (lf 105561170116672) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 7305649320498383061004) (lf 106115557073053) (lf 106115557073053)) (lf 1648386740367179822) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 1135001672419401772) (lf 548899) (lf 548899)) (node (lf 864779649745649816) (lf 720650715156185096) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 6051252710184853962766) (lf 12953575583) (lf 12953575583)) (lf 2056403)) (node (node (lf 95118293082253) (lf 1135012668878323776) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524453) (lf 846775145766289422) (lf 12416524453) (lf 12416524453)) (node (lf 1695949) (lf 7674737337554715590692) (lf 1695949) (lf 1695949)) (lf 17047716080)) (node (node (lf 1677910035) (lf 810733699665920028) (lf 1677910035) (lf 1677910035)) (node (lf 97318524526737) (lf 990890335318802468) (lf 97318524526737) (lf 97318524526737)) (lf 14430134471) (lf 3309873)) (node (node (lf 88521223397517) (lf 864783493874843688) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 6051252706886319079432) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 3375457))) (node (node (node (lf 9463472261) (lf 837755302262030364) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 936823497270362120) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691421873) (lf 7674692289463813898254) (lf 106115691421873) (lf 106115691421873)) (lf 16980549813)) (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128655344124066) (lf 806234503587856410) (lf 128655344124066) (lf 128655344124066)) (lf 5436465167) (lf 3326217)) (node (node (lf 2214797321) (lf 8855392004271011168284) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 1112510066051481648) (lf 434227) (lf 434227)) (lf 6107586587) (lf 3178813)) (node (node (lf 18144022454287) (lf 8855247897879028072492) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 7674692286165279014920) (lf 138001394393243) (lf 138001394393243)) (lf 13208400238163494748198) (lf 3309933))) (node (node (node (lf 11208302727) (lf 92368641196072) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 720652914179440652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7121298999747529801888) (lf 6936768489915630878746) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389615675)) (node (node (lf 114909770817677) (lf 756688306724732952) (lf 114909770817677) (lf 114909770817677)) (node (lf 11611185293) (lf 1112510064575086618) (lf 11611185293) (lf 11611185293)) (lf 1513271053890756686) (lf 3277077)) (node (node (lf 85231410240267290920763402) (lf 837756398552432670) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 990900775847247923) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 68725718605909) (lf 3457353)) (node (node (lf 12819112095) (lf 864790090944610356) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311925) (lf 6936669403027247153164) (lf 68723839311925) (lf 68723839311925)) (lf 2056427) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 864790094165835828) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 936847138179645452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 7305703374689027883040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389369917)) (node (node (lf 5570224147) (lf 7084306414808068325404) (lf 5570224147) (lf 5570224147)) (node (lf 97318524477583) (lf 990879885126164512) (lf 97318524477583) (lf 97318524477583)) (lf 14430134419) (lf 3178785)) (node (node (lf 1946378253) (lf 774711502937882664) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 8117197971152999383048) (lf 1564839) (lf 1564839)) (lf 17114554583) (lf 3342675)) (node (node (lf 53328528777241) (lf 8053850184) (lf 53328528777241) (lf 53328528777241)) (node (lf 7084401006900703232156) (lf 7305703363693911605260) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1648386739695894574) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1135012667535679552) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 792708304630841352) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 7674566188674247294990) (lf 12819226783) (lf 12819226783)) (lf 9224480056518695862450)) (node (node (lf 918828892453732493) (lf 131951059927112) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653513) (lf 891790799531458574) (lf 11879653513) (lf 11879653513)) (node (lf 1925327) (lf 7674692308155511570480) (lf 1925327) (lf 1925327)) (lf 17047617728)) (node (node (lf 5838725143) (lf 810733702887145500) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783057) (lf 1112492473865175088) (lf 106114751783057) (lf 106114751783057)) (lf 14430036119) (lf 3359031)) (node (node (lf 121506572230797) (lf 1080956277062434856) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 7674566185375712411656) (lf 12416524441) (lf 12416524441)) (lf 6778806309) (lf 3539297))) (node (node (node (lf 1155205) (lf 85771571429404) (lf 1155205) (lf 1155205)) (node (lf 55528894308389) (lf 990866692798906376) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 8117504219226196017166) (lf 12953575601) (lf 12953575601)) (lf 991351)) (node (node (lf 97316511015053) (lf 702645111196188696) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288703013) (lf 1112492472388780058) (lf 3288703013) (lf 3288703013)) (lf 14027448519) (lf 3260685)) (node (node (lf 88520954929289) (lf 6641584558137745408030) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 1112497972228702268) (lf 1482931) (lf 1482931)) (lf 14832853203) (lf 3375425)) (node (node (lf 17044242358287) (lf 7084387488397454164012) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 8117504215927661133832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108012517094375590) (lf 3285391))) (node (node (node (lf 13355835527) (lf 94567664255020) (lf 13355835527) (lf 13355835527)) (node (lf 3154452519) (lf 738667312688955404) (lf 3154452519) (lf 3154452519)) (node (lf 15369674957) (lf 7305757414586021543962) (lf 15369674957) (lf 15369674957)) (lf 17114833147)) (node (node (lf 114910844559497) (lf 774702705234247704) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915728511117) (lf 806241101060374560) (lf 103915728511117) (lf 103915728511117)) (lf 1080978823360118928) (lf 3424537)) (node (node (lf 102814874558611) (lf 86867861635102) (lf 102814874558611) (lf 102814874558611)) (node (lf 516153) (lf 990906273405468723) (lf 516153) (lf 516153)) (lf 12839492374438441861204) (lf 3244363)) (node (node (lf 10671579279) (lf 98964100350004) (lf 10671579279) (lf 10671579279)) (node (lf 95509714830349899919622172) (lf 6051252709085342334988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 200118633267244) (lf 3473785))) (node (node (node (lf 756688309476966532) (lf 98965711159348) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 990890333708189708) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661570228358) (lf 7674692299359418548256) (lf 117661570228358) (lf 117661570228358)) (lf 139105067049149)) (node (node (lf 945853788618670227) (lf 9297915703657241051164) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 855780697969049742) (lf 806241101328810020) (lf 855780697969049742) (lf 855780697969049742)) (lf 1531287651155091538) (lf 3522851)) (node (node (lf 51129237069837) (lf 7084360464600666636328) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 6493893499862860808200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 119861130412190) (lf 3473751)) (node (node (lf 10625756950164884652056) (lf 98415686901772) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 7674692288364302270476) (lf 1564735) (lf 1564735)) (lf 7583965233) (lf 105562780491840))))))
set_option maxRecDepth 524288 in
private def p31701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c69d84910bc21edc3ca86c1012212f45e54db5832e36d404d4da593220f0c4c24d8b873a115a6afcd5b043534ee6c58d5f1a7612d465480bd1b61362e6af8d3b017a12d42588da502da362c254809b003637060ea80b29b17362c0e6817918c9362e0b680bd1b1602cc65780210036060404d8c651b6b12640b24da59abe075425a8d3b1abe02f46d28db1895236c26d2c4b11b320b0c05e8491091e36945dd85e108421ebc3d987e50faa1b9436a82190436065c0988c6501e600b40ad83c3021534ee69d8bfd058a35860188d649a77357c25a8d3b02da0b0c25881d51b0e36543f387131ac2032c05b821905ca10841894d619806364c5dd4d3b9abe12d41618d61019612c40ea8d87016e1f9c17287130626108410c8d3b019607540598021016e12642538583036205ac15288650d2221a26d9c01d02d136961618da49b47128415b4d61892235846014d5f896a12c46af8da302da36cc63e8ca9018212a404d801b02de02cc0ef8c5e9b67368c0c28db29b47368c6af84b5195212a40608db1896234ea6d1cd5f096a12c46da81b503be368c6d88c649b470b0c6d14cff85ae33fa6dfc4fb0ac936f664b8dbb807a367e1138d9e9b6b357c1618db3085236d26dcc0c119fd36d625a8da59b6a36926dbc54902d536962588d99177603042f080b71b4a1ec26dac4b10bc21ec43da87e70f7e1c4c39c8313062a0f7c172827f074602dc05c80c10046325c16b82ae9b67357c25a84b1190636c606084a91a75357e6af8da118fa060c5fe4da1831e06145f24d5f8922357c5fe82c51ac1357e248848f0586357c0da81df1b622f646d085e09b630b0c2488d609b5f014c06384e29abf0b0c6af4dad8f7e1ce26afc4b10922361c3f387131abe10a418982e50172014c6d68d6116e536b62588d870fce1c4c18982e50172008c00d831504f209fc6c98bef0bc21ed43df873907c60d1c6c4c5af04ad357e2488d891abe2f92361c73d0d8536ae283856e9b2312446c84da982de34ae248848f1a55369e16b80a08df31efc37c4da58fce0b9438983129b471784248848f1b411e2e3f3878a9b431ebc3f286e51a55362e05e8d8b003602ca6cfc2d704a1367605c805301d9366e29e85829b33014c05d80b29b2f12b401f85af08d1365602980c30165364e0158d649b2306240484d8f8a9205926c6c9c7012e225a6c5c4af017a069404d4d8998fa0b0c2f04d878f6217826c2c02b011d360e6a8876e9b03192c32385869aff192c323857c9afb126c17d822b056135ee01580729af3083c2964d77889a1a6a6bac1711a9603cc69346eb8f7e1baa6b9cd731842077c6254d7383aa073c60a4d718a3615f26b7c03b00fd35b633e86810c3d35ae02c84809ad30b546b3c22704a935966ab808e9ac719dc16681951ac317846afccc1012135766a387909ab71104229837e9ab30d141a180269aaf33042f04d5584fe09126a9c13103f601fc13c83149aa31e5438b4d4f83aa15fa6a6c48f0ac1352e0428031030602320e8c1d103a60dfa6a4c031012633042ef4d478f2a1eda6a2c4ad01411616020846a8b03161424e85809a87127c250857e9a8300ec2354d3f867e0e641ac4d3d8d8a1f943584d3b8c06137a69ccbe102fe31ea3b2c765092934de361873d0ee1347604786bd00e61ad63ea86b48feb34743fa4d358d8e34ce3f387b09a63062c62e43a986720ea2697c73f1a5b1fdc3fa4d2b81e60562694c50708cd349e0ac874799861ae2395c37b03cd1c763a387490fe50fb63ee871c86af1fdc395424f8c660e6c19f83ed049e0d5a692c14700f5348e28d857e9a43051c10b4d178c7e0e1c68b4cd1850a0d9c668870a9a3f064c5ee4d1d8fee1f5a387c3910c7e1c3a68dc7430fb71f743ed46ab827a1aac3f0435d867e0d72387c2870c9e1c3c3e287de9a330cfc1ca83589a2f193c1a8871b0fb1344e0bd8bd08d5b1ab43a347c79a2604f236fc7dd0dbd1eb63e287ac8d5f1abc3e386088e371fbc38d471f8d5e1c7c1b34d158e861c363ee870c8f531fdc3d44d138dbe1f743a146e1871e0a1c09e870f0f8a1b82371c14700fd1aae35586e28cd30d0432386690c3d0d6e19f835a9a23195c1d3c339074d343e11382b08daf1efc36b4d0d8a8605921aac33f06a9342e47b897f079a2622684c6350d0d341e20184331a0b0d9c668873e9a070694680c03f013533fe01e8cbe88a3114421f837e99fb12c425a8c3b19f7146c23f45138c8a144a65bc03f196d33e601f84ad013933de16e809c99eb00cc15e8cf3811e33c61888cef8d761f9c389412d816602d403e807b025a107c676c39f04d933ae35f878f8f7e1e3a383c7950e0d33a61758ce299cf19dc2f1408f810a023a670c0d919c13396025807299c7021c0534ce185a632fa66fc2f501693376011801f19b70a7c03e4cd98aae178a66bc7ef0f911d2e3f2874a99ab1f9c3594cd38bfa177a668c7f70e3d333e09b81fe999b01440534ccb853201f2664c6b9198f1f943624cc5827e0dfa661c7e50dc933063db87950d8132fe254809c997b1af4381c7d50e05138e26180b489c3138424b84e299770d841b2842e8f371e743cd44e589ca1442136c64904da0dfa65cc41d0cd20efa65bc4ad08d132d613985be84870e0c19b824307a60d42659c29d051a0dfa658c383078610b2326c63f0c99) (ReplayFast.packedGroup 6 0x2140494749899237ea352c7490d491cd63a487348deb1d2437a47738fba1dca37fc7dd0dfd1de63ee87a48e7b1f743bc46a98e7a1aa2384c73d0e111bb639e86ec8db71cf436d46cf8e7a1b3a393c7e70e4d00663f380188e031f9c38047618f3a1d823c0c79d0f011dee3ce877a844b1f1411247578f8a1d5a3cac7ef0f911e1e3f787ec8f0b1fbc3d1472d8fde1cb2377c7f70ddd1cee3ca873a8c631f54318475f8faa1d7a353c7d50d4d1d3e3ea874e8ebb1f943ae47238fca1c8a351c7e50d451dde3f287ba8cbb1fa432e46318fa618c2304c7d10c111dd63e786088ee71f2c30447638f9a182229dc7870a751d863c2853a89df1ddc277475f8eea13ba3aec77309dd12563b084948eb71d7c24a47278eba1252392c76309291c8e3ad849486cf1c9c1b347218e4a0d9a37fc72306cd1bf63908366844b1bf411246a58dfe089200cc6a500311aa635480188d4f1a9c00c46a38d46006265ac4bb010e333207fc34501fd0d6619f83588c5b192465a45bf8c9216fa121c62d04851c5e26187169ccf032417a81cd016e127c68746c5976e012c0158085168e2d0c04686b90fca1b1466680a505ca06d46878d430a2a126c2ea85d70c3e010428584669ccb0324731c05f098e337a693c08502ee03cc69380929cc32d0c15c822704aa094431d83589cbf0b3c12a4e5d8c0a1a7a72dc2551cb3094431d8d189caf0a4c12a4e558a8636aa70cc5411c3136ae2558daa9ca700c40428bb7011a011435c87e50d8a0294728c1b51c9f14f4720c4c51a451ede64f8d0317fe1edc7208c369c9b125c24e856e8f831e543e04d4f8992353a723c2b91c8d39060648d0317fe1154720816d043207340bb8c609c9716942d5861e9c930b3c723c2f5044e0abc687849f0bae0efc05b4e419a0639045ff4e45899214f46a74e438466042a720c4ab010a141c7118465192616741658d488f6f327c71287b702da38fe25585071bf91ede5db802b193e115425585070c0a1194350859d0cde1eda71ec44f1c71389606d8e24814f014404384590d661b1c3a6807100e6029405384750236103c12f8cd09c77199415a4e3980aa38e2293c45908ea01c428781310a0e149a714c0851c5138c60678e309c73015c1bf4cd19af601c41c78cd09c6f19bc71ac59d0bc9340e25580d51a0538ce337852f0ad938c625781a51c5f00dc04d4e29805638a235bc73d0d6d38a67148e269c5b12ac6814e2b83363432714c7690d760232713c48709a91ede043808d0d821e543db85dc9c4b051c041c29f0103020400d80829c4712ac2838e218082119a70fc04b1af5335e25c8ca8852f0d9c3048cd70e41096e14b837e84a7096c00f82529c3b18cc3434e1b83b20dfa70cc53f0c3d385e150837e8e530d9c3a487289c2b04c429646e78fce1b9a6d0c5d51b41384e1bf805d05f602e2676c52d0ba633b42e44e118ba617442cb85be9c1f17f42484e0d895600ec6944e0b894a119a6fdc54903be37ea704c6b30d771f9c35d4e0796962d341bf4e0589f614b2701c04108d1380609b80709bff0adc65cc341197137f629e856e9bf705946fcc021016537de33b85e09beb33bc18a4df399de0c4a20dc2fd06fd0efe1a0841b077d37c638983149bdf0d041df4ded88520c4a6f5c5d70c3d124625c84909bd30b5c67c4de785ae379611382b49bc7063c0c98c068e331cf438c4de1826204323e4c7c90c1136366c689309bbf008c12a46f38f3a1bca6edc7390c3d12466ed84909bbb15843c587688f631ec43f387688923124425a8ca88da71f9c36944918922376e2588dd98c06129426c4dd78c061362101c6bf0df2080a3aac7dd0ea91b563ea86d49bab1a4c10d4dc58fb61e623bec7dd0ef9366e11382568e73175425146e58bae1b9238bc053018e02ca372c5d50c3d124639c866f092212d438b82c31b8a12bc29e8573034a320c214819f18ca05b42b684fb0962366c0da8d2b0dca1f9438886f7062607f417281371ba22eea6cdc19f18ca03cc0d28c8302da2d446cc8d9b177632e409b802d021a1b543ea871506260b9405b80b9012e374e01182ae9ba3014c05d80b49b9f14f42b94dcb80a600dc05d807c8df71cf437d44918e72124425a87178cee32ba248c7390e2e12ac161866f0922123c29e85730ada05b40cd84fb096a300c6328091006203cc35c86bd0fca1f5437286d502b60f3c0894db19ab61a826c8c3a3056d34ee01d84688e2f12ac16187390cde0c04258853d096a300c6418d9108521b043ca85730e2e0c4c1728d3b1b62371269dc4b101d203b40298d3a9b6333fc05b4d3b817233fe0ef81aa8e731ce469d84bd18691ce616187391b9636c467f4cd599aa1ec26d8c0d71b61372e69d84b51b8b12f461d4dbd87460ad26d3c54902cd368611682b69b0f00e40a282950105358630686150d0d33fe69d84bd1ac22f2a39cc739030a37123dfc03d1b4d1ce61618da11b0e371425a8d3b085212f461d8cff0bc2309c3da87bf0e720d341f14d879b4234ec25a8dc5085236f40698d8705ca12f46e54dcd85ae343a6e5cb830bc21ec43da87e70f7e1c4c39c831507be09fc1d18c2705ae372611382ae9b0f10a418987130fce361a6dec4290bc21ec43da87e70f7e1c4c39c831507c609e41a3834d1b79371e09b806e9b8b34ec25e8c1c9b87089c1284da19b42)) (q (ReplayFast.packedGroup 6 0x1b046a385e30b3a1ae474484c519513a2603c8c37198e389c2f38045092e1d2c2fe8c9f08aa09743dd84790a1e1604232868d1a11391e03c85fd193e115471ec5f91b2b19bc35047dd998e389c2f380450e96021422c84790e46143c297857e8f7717e4350433181b60a7c19841c78bf20ae416582c51926327c22a82930666036c5db802b03221f7203cc079186e075412e8cad0322097465681c700f230dc3f28c9f096236545db87bb0922017c05c82e51c8e36143608d5106220c4c14186b9198619c40f48e891c7a3182744cd2b1ca2102c1d38e87885e1cb43a041c780f230dc0ea81c69c8f0b147238c9e838f01e461b825d195a32c464f82c51cf609746568079038d39862d9850f08f1071e3608d470d7230dc6588c9f058a02140f485e10bbe19c433984c91b2a2edc74382e50172071c0bf8e609d0f1b043e08d510be617c418883131ce31644141827f080e10bc3a187798ef2168a0e3cc61186e021435c84c90e961b043e081e916862d045a28b470042010c02f805b00ba32a422c87230a5e14c42a9816b1ce2160c2c88689083a18243ca85f306fe1bd43ec82e90702071c3278966996303246584e6196822d1473b8e6b08163982742c2e50171391e06482cb19261e8c7234079897a01e23fdc7350ff53a0e00f82b08b6316a42d8861e827704ec0374e7d88aa08622acc13f051510f62d985c880f30974656808500f206d473e843d193e0b14175808f012202a400386c71a661c9c2ac85e0887b064473e8d87087a0242740c1b51cd639fe0e78c609cfb06d404286b9039e31840bf8e6a9cf300ec73ac05900f939ae66185351cea056221ec0db16862d1c15c82cb19260a4422a843d1cd60ca203cc25d195a2d045a28079193e0b1473c8e7b8322024273cc2eb058a1b0435c8d471aa21f0466385e106220c4c14d85f119c602a43388261080a0e24345804d0dfe1fe273bccc30a6a056c73ac0150e45394629a896581e6056a21ec2cb19260a44040407984ba32b403c8ca91ca2259436086b90d7a351c3e086b5087a177c2f0859d0cde115410c821701b604c45db802b008a01bc13c86050b9a1a74739c5b30d8b1a242f6443d8596324c11382b90d8a2edc0228cc70879394603c8ca904ba022c7284e61998614d4391845d002a116c0ad8e5b8c121cd41d34e51898a06c471ec5491a4510f667182e51a1e146c6a1407984ba32b403c843d12cb25946c28e51176d259615c82cb1926089c36281911b0d1b1606d80390522396c10c443d80f2116404286c10d72351c39181910d8a17842a98605127101e60b689651b0e024406d8b43168e0ae41658c9300720a44113825104aa18ec69f821b00f210f471e4d87976e27b6015808c92cb05b40288459060202140f48b41168a1b0435c8d470f821d2c39185330a6239c42da86c50f9e178431485530c121ab422a860513da259420284308d8b0ae41658c9305261b1406d80391b0e3982738c5ed08f21a2428785809cdf38945db4e6d83aa30da735c121028a107c178837e9cd301140524e67858a3612729c2c51a91097612e8e3e9ca3036c0a382149c9f19446544e2984721a8a713c04519c537fe24f82b09bf71f046a88313062217cc20383890ca610bc38ec71d0cf1364e263805f017135d635d8d498062023a693c08f0002338a67ec29900fd1fbe00580a485370bac2f9425d84ba0a6c2fe819b18c205b464f8cfd0fde30da68bc2b9066533f60ea87e48fdf12c401884bb1952023429e86b9198634ac0da8d22853709742fe87ee85170a2c14d837e8fdf327c7128c9f0fde33ee61b8cd7819233460ea8cb0999b131c02f80b299630bd426480b68fdf2edc0b6803104ba1f7404986b90e96331c0cd8c6101e6021472980451952338c052845905ca06d4351821f0bce11e42878d431bfe16023eec5f905720b2c1628c93193e1154149832b06660b9417a80db186e02345db87b7808a1ae46638ce284bb066c630803102da1f7404986b919861edc64f825d09223944695425d84ba1fbc61b87f783aa13246ca47ef8f6e1f74018816d01261ae464f87631952331c72781b50fdb0bac05447e9895634ea3b1ccc70b270bac65a425d8f6e327c0b680310fba024c35c854f176e1fa461b825d03aa32a402f84c70062024c36087c11aa2351c05c85e10f9e0b94314831104fa17c42f985910b6e194c3d587870cf109760b68bb7033631842a78b41168a00c404986c11aa2021402586b901e61164351825d0d7a1b546a386c30bc21f3c3b287630c52164c32a853704721dd4089877b09fd1d8e01880930d82351c36180850bc21f3c3b286290b26195429b82250ec50976131825d06211fa65db8cc70fcf011467447b786021eda3f2c4b1019202cc02f8cd68fbb0b143db47d585ea02e23e9c02b19a104b6029812c8fa302246ba47cf810a35223e6c4bd19f91f2e0188d268f9312cc71447c58966389a3ddc2c51b251e963138d168f470b3c7334651898a33ea2dbc6430b6d0eb619c83ac874b0ce41d245118c8a1442272c64509c918fe31f86508c9f18fc327468b8c821a2a23cc45908f10eae19c83aa82af02240ab415b8112056a239c45908e511de22c847682b302240ac40a9810e02a21a8c33706a1029604380a488eb116423a479d880232c2046c0850119024604280908127) (ReplayFast.packedGroup 6 0x32d43a580a308ee20ec07485e70c0a24d276fc079014603945db8c7f17fe3b046568ecf18c201440c5808d0d72331c2a484bb014a06d435e86d50d6a11640428b41026e06cc037816501de1a8c08582330f4a210a76ec1b501493b660ff86f90d953b065ff8ec119523b6476dc0430ca13b6603c8c7f1a961ae466384c50a7a3b5e28d857f036a3b5625e80a49da706dc695cd2b01493b46079810c9d97145427c4ec197fe3b047654ecf80a212ec0db81711d9b0294664808c9d97014425d807918fe12ac6a586b9198e02940da81b718c2343400e8d289d93179c2ef4e899d1215b2763c57f1d8b143c23c8ec38b66173a72fc2271cbd3b065ff807918fe06ac6a585430d82351c25585071c461194649856d0b3a0b2c7444ebf81de05aa75ec13710413aee01282b09d7301140384eb78d76352a75ac6bd0d6a380220cc2b1056a09a420c82fe8b7b00dc067809a890716f42414eb38daa1ba2758c2bd011d3abe116859a9c5338a4089408381b6020a756c2b91acd3aae07781649d530bc41584ea78c760d72752c42106293a8e2a683bd02d134f673f8d3d00dd3a6e15e827f1d36387a750c50f08e93a7e6c28e091af5333602f84c70192333405a82f703a2113c0a4821c9d3b152c30f447b82ee11ea74dce091b0913ce27985470c3d3a660ea8ccc9d2f08fc0894e95999232d2749c01b08d13a36210821a8f5b017c3284207816a081c05c47218f5a1c82740c0b300b60dfa73fc4bd0fcd39b62648582998b140c285861e8fcb14d40ad4145828a3312102c6c30119041e20c8dee80f301e45ff8107040a02f425e8c36840b1f9461b81d5040a041a3f2c4bd020d097624c8582840b1f946668e0f193d04fe24a86eb025703cc0bd8158820f04fc0838e6c824f0dfc093812b004d041e09f81b500f22ffc10280cf176e035464f8e690d921ad436387010dce01141038e811d1a12b401f87bf04ba324c13f802f00de11a42ce824d0492004c08381591cfd081603c8bff040a3402747ccc70149081609f8e811d1a06d403c8bff040a3a3c37586cb036a00fc7348bb71d26010c03d4e93836a3a4637586cb01493a3e0b6819708f63182746c5351cfd3a067408cac9d171b1c0524e898cde178a740c07917fe39f6257803f1a5139c623484671cdf140c31c85a50c3d391e2ce84689c5b04cc0374dbd85ca338a6c8c059004d361e291847e9a2f146c23e4cfb81e614d40438cfb05ca338c36386e70032394410f8dbc99f70ac4159821f07461a9c374815a8ff7087c6c8447b81e6056209fc47b0bfa327c09f8cfa88f704fc61b807917fe02f4723813f186e01e45ff80bd08f63402399c147010116b601e87fa88f711ec09f8c3700f22ffc05e8ccd195211642d68cad03d2065c63080890a6a03cc3b286ed02b6056461b8ccd1952116439187af0bbe16742f0867108161d9436d84ad19f200fc23684fb074e0b5c3998c930de600d40868119039111ee03c8bff027e30dc05e847a8b5b01e45ff813f186e147e05e8e2c827f04fc2fe8d17193d04fe09f807917fe345c64f851f1b0e16b4723c16d1a01361e175807917fe07a40678bb70fce1b1c3668d331aa21f042f085df06260c442f885f30ce639c22d6c5ad00f234045ff47fb85ae02622d6c51f1a2e327c09f807917fe2d045a2819718c216b45db80cf00f22ffc5a28b41027e345c64f851f032e31842d68bb7006e03cc17584ad19f2361c64980350ff61164654805900f634ec23381310b3a13ec2ef810d1bf71b6c3dc47fb8a6a021c39387650f7a1bb42f98e510cb610341d387fb0d15361e03c82d717fd16b6079853505d6021c3f386c70d9a34cc37387271aa21f042f08e5102b2117422d8313062217cc3388673081a06fc1c4827d052d147e68b8c9f05d604fc051807917fe0afc28f8c93019e2edc3f386c70d9a1b9c3e085f30d1216b40b68d868b5b327c15f8c93044e00f415c825d09360ad4687841905fe0db4144825504a216b41ac4d87832e318472883a31bce348e24f84a10b0534062568d009a2f01e45ff8cb181aa1f761698cf88a3f01e45ff847b857233e209fc07917fe07a46568e31095e06945db813f05d61f9c36386cd1a6609742fe85e10bbe18a46fd425d85720afc050803d192504fe03c8bff034a327c06a8e7c80f304fc03c84bd1cd901e603c813f0bfa12f464f87e5186d04fe09f86b900f217f464f84550bf2097465681911b0e39ec06d829f1a2d04fe09f825d195a021474081cf02fe31820e3c1470a5904fe03c85fd193e32c403c825d195a071c73d825d195a06443608d47186e01e42fe8c9f08aa097465681c70bf2021409f8e890a3e178c2ce847b176e016414f833119520b94691447b80361afc3c786b90bf21f74654847b0aca36c627d846a88f714bc2bf847b0b91147e2fe8c9f0cde39bc35c85f90fba32a4031806116862d1c6d8413f8d82351c61b80790bfa327c22a825d195a071c2fc808516862d1c72385e30b3a3a2428f8bb701b60a7c19882e51a4632a40408481028a04fc2de82f306fd348e35c86c10f821164391852f0b061a242fb85b30b99147e35f878f0d72331c2fc80851686389c3ee82e51952348c2b284fb08fe11ac232801f09360adc1d18e7718c2147c1dc8cec9a4714bc6914e8980f2391c2fe8c9f1cde09746568079038e))) (q (q (ReplayFast.packedGroup 6 0x34542194663823207cc09e46618cc2198c2514f278956128a792c05f098e02d2791c407085d3c86202842e9e3f129469d43bf82ba0efa78ec405071a193c68d842e9e3718043e24f19896e13547778ce29caf010411385af1cad392601982cb011d1e8e3d18e488e9f1d3c3e24f178ade15d4297866f1e2b1c8c3d785e099ef00f467b4f138192075410d4f118a7a3952787c2e519693c36250856e9c0300b47004f0b80563c260c5808c9e0f1adc2694f03829205041bf4eff9d1e1ac277ac17f0a6a15822afc4950f1e157a6e0c4c91b813bc622a81cf04313bbe36787709dd71d9c6638e6883bb03cc0ee4ee9836e0292773c58909a51c2638487b88d6f1adc3b84eb5809639b60158eb48e9f1d3c3b54e55899215fa6f7cd37011d366629a8726995b075473644d18aa613420f6c1ed062531fe18880a918c3331c38840c5804201fa03cc0c502da01e463f816f030e318472a8cac9a0b19946f74ce98b3a32da654c0bf19510cb613c832c99530b4c6544cd583c602ca654c2f5013a02d424d80230561327e2a38ee68e4b351c3924c938a8e128a61bc051097602925dbc357074d2d1e0f28d98825b131c02c8481025a11fa3eac0370fa92d0e25e8ce8870f0e1c32748a78ae615bc31a86610c3d19ae3cd87748273146c29240c5818a01e4256803f027219ac5a180bb0136228e5a381ae913b22744518471114d2d1e26481df1b312d0e3358e910cd60314256803f186e32a45a18c9f05d632d43638d33018a32dc2ce85af19260afc6694b43818a0344778809c8dd33414216466b8cd61eb461b8139195a2edc33586e918c215240628cb7095a00fc23384c50946166426280c5095a128c5a18b470fcf175c66246e980f231fc01680c5007e12b40798535036e056437484670daa3baa335cbb7018a32a43f38cb70b3a012c03c8c7f026e00b4062803f095a16bc6498cd50cd6327a66ac5fd04fe0afc0378cd50bbd1b6e36d87648fcf1f9c5db8ca9009604e465680c5095a01e463f8c3709763ba46308f030bae3bd23f3c4c909622edc654804b027232b4062803f095a01e463f8c37196e119c2ce84fb1dd231847778c931e063bfc64f87e7057e1b1c782cd3319a53c0e06284ad007e2d0c5a38e709e031b3c3c94eff80f231fc61b849f093a32a40258137005a3bc477f8cb50d8e1b2469986d30d6a0454037823b0bc619bc1de868d0cd93bfe1728efd877a0aca778c2d301893bbe6cb80c49dd303cc49a4ee78bae128a745c7c10d99383e0228ed297ff06dc734466b817e19aa484c2d3014123b601f84ad0fab0344335c2d301390776044845900a206dc00c8e8a827339f4062c139186e031433580530ca103165ff807918fe060c06241d980a63bc2062cbff0faa00cc03c8b47168604e461b866b1dce3ba401d8ca91dde031464f808d0d821f0435c82bd036632b422c822f00a6019c04282e31c1e242424687511a5a076405c88ed05ca17f439185f30a66104434541d98272077c61b40c580a60314059807d03b207741454e17851e385a77bc14b02860dfa773cc611dde32b45ff8ee90faa00cc1658ef701251f5677387d519253bee332816a9df300940778257068e042a20dc2fb08353bce0f181e506fd1f567778ef30cd600e46568ee917fe01e463f818b027230dc02981b30062352c35e86d51dda13ec28187d51a76126414c807f0262077c755810c8fab2d0c5a3845f0b6215343ea84a29de73bbc6568ee917fe01e463f818b18c23bcc0488ef78d721b0c661853517fe32a422c8139186e19ac0298085025606d405980c5193e383c3b24ef58a9a128a779c66b027230dc5ff82c5193e03147244ef1818a337a777ce0d0cd53b8e29e856c9c9f1acc35d89ec8fab2d0c5a385d70b6119ae7278bb71dc604e461b8eef08b2012c7788bff005601e463f818b011a1af436a86b50d72153c09c8c37010a2d0c5a38137036601bc13f8e43193e03bc0ef816502c612643358e71093a006c3ea4ef197fe00ac03c8c7f0316023435e86d50d6a1ae40428c610096116409b80f31c8601ba777c7ad1951393e6498bff176e01e463f8ee3031604e461b8e4f00be3bbc6544e4f9dc62ffc5db807918fe062c7278eef80822ffc015807918fe023435e86d50d6a012c2d7858509f604dc08a806f068e09e46cd4eed8b5e1612775c07918fe13ec09b8ed09dd304e42648c369dc73b8c5db4ee782721eb461b4ee584f2174a304c7350c113b8e6568bff005601e463f8b43168e12ac2838e2308ca324c0c1859d0b561694165808d1c323b863608d471d113b7e337856c9c87390c3514eb583063ad276bc05b00ba0dfa70dc1dd1c351dee3bd87749d6b3ad40464ec18a3613142a4857e96831ca43c1851109ca14c42b0413997fe01e463f8d4b027232a45a08e9180b219425a0c6b91682331c09c8ca9176e011426285491dad2d160da857e9683330c6638bff00f231fc7608cad0316318429a81b702b2002c76a49358a6a06dc748815882732ffc018813884c7008c12b413980f23b040d9893518fe2ffc656818b011a1ae46638cb5010a014422c8ecf18c2152425d80a5036a059407786a304c6007476f8067037a06ec35e86d516822d1424687510e3e04e4085810d069613ec64985af08d524d603c8c7f17fe3b0465680510316023435c8cc70976) (ReplayFast.packedGroup 6 0x383e0168e0e99130b1464447a381921e8a352c33b0d49089619d82248ebb116c3ae44ef88b613ba3afc45b0ebd1e9619b87a4a06f129481b4db5817a36d27f7c4072039026606a80988aeb12ec2ba4fa385aa3e8a7d4c0d31f513cde2578f369caf0b3c72b4ecb8a8a3b2a728c17b1ca13e362578fee9d5f00fc7c6446d895a11b22eac5d51d5d0d6e1cc835a86b30d6412940df81be1382838c5fd0be141be14c8080a0db05fc3f2c33d06721f92835c4c1193d41a619e83370062064408950678cde1792832c4ad19ed351601f8d44a0c704dc0855061895a34ea6aac33b066e355282fc339066e065433b83e08ab312cc2438f9e85170a2c03d855900f90a2e02b8055028a0a2c040505d85a20ebc17982aea0b70ebc15944e3818e138a82cc6c31e5d415e2e384dca0ab13047d2505385d633d2828c1b31065413e77b807ea09b0b14825cff11a6e4032692c0530186349266dc03b19b541263ed872ea08f1314251504582ca1274059504399660cca820c6af0fd619e281fc1371da305bc768503d9ba21f1281dc02f207309fc7ea5037897e137268bc4c50a36345c7398580a06b12d42fd84d48fcf128c39c87e6865b0b9419650338b5e3eca818c27f10a140be2a1819b1b5534a62558d289dd712dc7758ee6a05b073c0b3502b857a024a7f5c0d31fd5138e02987171e76138a814c191031e2ee2813c51d0afd409632b8678a04718f469f50218c460e44327501f872218fa80bc40d202d1f1e08c838b0f8e3c82143c06d050d0ea61ab83a8a03b194c345501b896e3a3e74789eca03319e43c387d89fbb12f47ee4cbd997a092a727c02b008a393c03950178cb61a2a027c04d009e1bfa80ac0f3022534561c48d150509404e6d686bea02318f468c4db5839a065c6da809b0042125c0594f3b883e3cea65fc0d3197d33be18a8cef0121403e34781d70b0540360c58090852b00e41a9829504a1402e18883890625402615d8dec9fdf06a47f75007833e0282758c0331d614016342861ea0070dfc20d83af055d400613f82bd06293e260238f889fff011c0374ffd80be009a79cc0cb1e713fee13f802f1b8d3fe673f82eb1fed035e25480d71ef53fde63083109feb035c16c809e9fdf00f47f74ff38d0606a42578dce9fe3162426b4fef85c202827f6c3a31b91333e0c38cce9fab012c2438fd49fd712a47bd4fd59faa1f127f4c39906a93f9e75b87689fcb131468b4fdd9fba338a7f1c3b9055d040e08180189fc30b4c6544fdf809a06ec0524eff9dfe01c26efc01b1bbd3f7636687c10be5397e01c8e5e9fb70abc7ecc02502d122061a688809faf12dc02284d51fab1adc0394fd3890e1f1435b8e1e89c7014c2714cbf806e32fa7e8c16b004a0aba7e7c2eb19e333c40484fcd8d763cba04cc1a305be02627e5c0f9039605927e4c39706a93f1e16a8d0e9f8b13240594fc38fa63cba7e0c6771aad3efe24f82b29f7b0ce420587289f7709842dbc5910b6d3ee60de8e689f6f12d42fd84d69f6b0ecc1594fb3894a380a7d8c4b509a937fe3fc868a995302fc17a8ca9013a006c00f8dff016932a617a849709363a0c6544faf88520c527d6c4bf0f25056629a817502b13eae01b8f8c9f5300dc16c8cbe9ba31ec42ef4b479ba22d1c79d4fa78a0e3dca7d2c4a709b13e8e11383b305693e8625f84da9f3f012c23b4f9d8cde17727cdc2c5011d3e6670c856c9f2f129c6eb4f958166086c02d805d1ab53e4e30184e09f23170426e47938952034c26d42058ac608143c94f8f817a3a62675cceb0121139608f84e48907018c2414f8d895a119a7c5c031011a34dc7ab412583be05aa03bc52d0a4a049467685d306d601dc0a6446d807e11b2783cf0700e13e26024871e9f0f12e423a4f858c0e13627c1c05f098e11fa7c0c31d055d3dfe1a688349efb006c1314f7b8982136a7bcc4b50bfe13527bbc4b709a53dd616380929ee712ac2324f65898602ca4ddc861099e217a486c0f300623d940ad4905867e241448689bb07a2240a486c905079e0f3448649c3869a2bfa482c341067e270c4d583db12093dae1a0833f1ed5271e7b989c713760f0c4e14f739ee626fc1e789ac9ee70f241eb89aa9ee312dc6714f6f808a012c54e4f6d951e011450d4f6b834e113434183fa9ed31aec3b484d4976f2edc3eb4f6781e62f027b2c6eb0d7e024a1adc63d06b5322616682cb19113ca6201830704be3ca2284c5091c313d8e69687969ec30c1c12f8d069ebf12dc0544f5d896e13527adc2c5057e0b0c5f643878c4e0e1a7acc3570fd53d5e25984d49eab12dc6174f53808a01ca7a8c4a10932028400f82b49e9f0c4c6308cb49e9b38e403f4f4b9d22194402f80e29e9312d43914f478c02135a747c0451d1e1ae27a2c2c50bfa17827a1c17f0a6a05627a0c037019e01ea79fc1911e5e33ae67585608aeb014423b45718ae212642ba4f3d89360ada79dc07b00fa09a477b4f398986136a79bc1a905be027a6abcd5701253cd62a481cf0afd04b601d812c825714d409547d39a6e135a181c02b008a389c0528d7b00e2103c08c830304be1f4a799c6c10d9a023c00080a49e63126c24c83b302d2009415a4f2f806206440464f2d809611d2707c13702de03cc08686d1198e330c7074f2987123ca2795c6230c9909be0138d5904de0dfa794c2871a2b)) (q (ReplayFast.packedGroup 6 0x1694292867b214945be01982cb012645b63608d4722d743dc75fc59d1f4d3a260da8ebe9ba707645cf8b75010a116416591130d7242ac74481d916ea2e7c16591130d821cec0c18bbf0a6a2e4c26481df22d20bd416883b31ba602e28b4c079036619dc1a68da707460f82744c08508b22e7c16591130d7242ac29786c11a8e12ac2838f730b3a3a2275ac4871d693ec61658dee9c0317ec70086b71f6139ce73985c8a2cf09e4708516580f206cc1a688351fd220828b1c04b0c0a1494296850f026211e403791618b6609e42e8515f85a23ed28aec0890a6a04fa8adc3b3036545660c991578cee159a889c031222545563d790f68e131c242ef5153807635627bac0331ee945462ce8d3aa29f00d40c2834d021545361a6824a997b063c1a68cbd0125452e3d890f6a2931264344857c99ab132466a514794a229341bf5145807209428a1cbe50b1230128a0c1b302c9318e0bb8c62a27f06b4419415781e6055a802c013049519fe33f9004a27b26ec432513b85a20ac289cc7d3011d44de0b581b0a26b063c0bb8b8e9cb30a4401c82271cb2397a7f1c2f31fc51fbe0db87ef02b144ce29a8564a02b0d1c80a513187660fda88cc18322313f6e1d98fdaa25f181c06f4e3b893e3ed2083ce3b020d0c9619285d295432a74550861e8aeb3b0c2ba512d811e1ae43a58cc7223643f2895ccc70e96446a894c22b056d3e967268fa49dff06dc0ac41f783de07dc77f432d9eba17e47a9832d1c4d449e68d8434a24b167472f445188a20cca891ca8f196a2c1a890c44b0d41094619f834304a110de26481df0165076626481d886530bcc21b8328a23f19242e850af889642ba88eccb505ca443a88dccb50bce15d288cc18f1735445e0668f929fb30ecc7da82af09423f6288accb30ba543fe02d8cb29eef023c35d87690d72331c25b90ff1cd207cc7bb51138306024a888c74b0d71443e3029108a21b18142e5510b8c0a174a884c44b0655441e25b87690ece1dac35d8cc70d6a27b473481eb1d713c4e302844b065d0cc622a86050661113e1a08343056d0be6302832e83a3032482f82f903aa42d46e0805d09923c0c0e8844f1e2544160da8da6a207008c00f807a8b4f169c2dc85d49cbf0a4472f4eff808a3bfa844c085211240d2880c33f06820fda87fcd851c123ae287ec4b720f543ee0e781990766369a87cc5fb0bc143de2fd85dea1eb063c04950f39e0614aa74ece9d02d543c604786c11a8e181422a85fb1b2a17827b0c1951ec143be35c8f2ea1db14bc875c1b51c8143a6167832aa1cf038427050e58b4e187a871c6410c8617b2870c6030ba510ee21d90df8d1e1a7a86ec053018e332a86dc48516b937ae15b8da11bd543662ce90d7853235a286ac5fb096a41ea869cfbb1fde17ba868c44d0332085a132c26504490fc61f88216a19f05dc3e750cd99a61ee43618f9aa1971ee43618eb0a19308a401350c78a3a14aa7b1c68b1ec6162a862c35307413d5e25a85f08ec303d407987609bdf37bc7ab50c387920c4a0e6c1cd217943062ce85d2999700e46655045807234926dad0451b6942fe26481d5017142f67d183b32177066425081669abb35742f250b9817a42e2822c01b003a02f40e68197208942e626490b783aa370466a905f00ba0bf47818d5ea16b192c3238580a16719dc2f250b19c2e051404041818cee06042b150af8d061a82856c2c919cd37c68548df0a15712e439150a989721c9a853cdad07c51d863b08774a14b145430f50a384fe1e92850c2290b3542660259098a13f16cc24050958112425284ec68905ca17ca6b3c03d05ae359a76fc53d1dbd426e11382d506a6096284cc7c5212f1dac35a8e0087e70fcc12b4cfd807233f284ac5351e91424e20b83ef08ad424607c8026a11f0cfc1a182569b07360c188508d8a3a14a2803c2fb05fa413a6f6c2c31bd9121626384849bef0b0c6fb4df98992077c6fc816a9b9b14d46e64f8d858619dc78ac5fd1e293c4600981129b9b05d42b04d0d804212bc0cf8d0d0156026a6d9c4af200d2d1e1138db28f7f13245a340af8a7a12bc264803d044e0b5c7c687bf013a02bc7888583204e145465c80ff077f0abc0568026815f0b5c11380af1b9a0abc2eb83bea117022429a8ff121133d243b3425b8512096a843cff11cd61d9a842c76f1fe13cc63de8f309ea303e40b54f318be61a242c14db387660b5415740118e06004412440a185b20ecc0ce8f311ea236cc0504b4780a602ec01b8b468d0b14242b786851c3114262b985090ae108060c48200a107014c01c8d58a10305dc0c181911895335602d8cd4890b1924325805f090941fe0e68166a0fb06440c78c8083a7032417c81d3016141ee6f784d4a0f312e47965013868a0d040b44ceb89f633aa1eec09320260f727ccc66f1f3134fe31d8d3e9d3b153474e507782ee0232083c2b5020e0ac283ac02502c541ce3e9808ca0bf13240ea80b69d03132405c41d183a23a02491c4c90169243e491891d0bd2243a0abc17702ad3f0669b8ff08517036c1454f61859a3f021c4c3891ec1077625d81dc9da705bc769493582ea24d273bc0891ced39ae0448e6a9a4f12dc69347c783e21f1a486c17712193c763108f1c8ad315a4684429b8bfa0a6a6b1c0851ac51f3625c87cc9aab00bc6aa464f859a417a311c6230c9d) (ReplayFast.packedGroup 6 0x2a4c25b8b3322a6010c45c8ab9117703cc49a48b98a9206748094543899603a47e080ec879b150c80940af812a132c7f9891a812b2b7c265836906ea0cfc58e83cd0b122ccc04a81f903ea07ec45d83c307920f1405780ed029a22e404b88d8815f132c057891a91772c742658341067e22ec4a888e31226236c67f80e891b70dc41b48375033e053405d81e69177132c1b4837506820f5c1e9891b015e053446d8097117502be74880bb16462a4c61b86c71a6643e204acadf079a1624599837106d2115c04a834115be0da41ba8e0d1442053409b88e4812b2b7c1e6858916662c741b8836908ae132c1a1833f068a237448d8185122a025404b819f004e26b41648aff04a202bc03a80ea9237383407648dd963a0f2c56f83cd0b122ccc29e837106d2115c26583751c1a03b4510814d1b5604dc04b88dc879b2c741b8836908ae132c1a0833f1236275c4f183cd079624b484389c492370d0419f891b13a60f541e98927210e270248dc33f07860f1c1e289b31236421e04b82e301d2420c0764fc180a6454a6d4ce571931243e66090f6918305d484340098012003c7a447898f5e1e242ef85610b3a36c2258c18d22ad016e03b81d900b612d42fd87ad09622dcc6a587750d822ef46a385ca89631eb402d8077099212c44608c052286061c09b85fb096a3fc43b886fb03fe06d43b586b5005a29cc48748c1896229bc539917a8d333f0478544b1899200ac2fd84b503b204dc6a581830eea1b0435e8d470d6a172c86d8b590c0a243c0ef81e503c606b465988c11c220db40a6405b80ee076402d87ad17750bde225869880b7016c03b87ad1805016e3d6807716aa352c35e86b50d72330c016813700b612c417b890f8c0a243a17bc1b503be36a4632405b9a961af435a86b9030600b409b9167099201dc5a88b550c0a45ec6578f6122f201e417b843b00ba016c6598e10a2cf132403b8b5116aa17e48bd8caf22f2243e17b804300ba459c03742f78172243c17b8e10a2f306d40ef8e6b18c945d617286890bed45a611f823b21ed459633b90f91a8e1dbc3e251638b3a43fa893d0950ecd14ee394853aa21b0b2c86a50ff8bf640f2857c1fb00dd422613c910c9fb70a4c1284f9d85be33e2739c7950fb2193272ac4fb1d5d1146659845080ef3f8403b4e0983be160a700c1df0171347601580711c1235224fcc54903be39524f5c0fd1d951dd62c48fc289a3064401880851cf6355c35c86bb0e461da426840779cae01da330c5af0ba514a636b810a869f1814857407780ee0d3c5f88c71010a352c35c86bd0d6a07645d4802d18e204dc025806f04f21d2c25c85291936141c8b1452989721164391874b03b22ea40258b1308de14d462986050a5213240ef8e1100420bdc05c434f83b20d3c5b68031172e060c04686bb0ed21b046a384b90bf63fc45d585cb8956141c7d38ee30b3a3e721a7c48700960d3c7008bde869f3ad42438459064a0ae42fd9089059a1f242978c6d02da05dc17a8fdb18810c9601590d480ef0c9403b8dd3069e0b2c24385ca869f374c243834f0b9711bc2fd85ca8c63198430f45cb8c0a18c45f185cb069a276a318c3c10602112c4fc89eb071a449c31f434f890e00bc02584b908b202140478d1d20f61ae435e86bb0d8609e414085f90e961ad436a87690ab241e403884d30b66190c2da811b0eca13ac28887810efa1f843cc863f0b16154c299855120d21dd41a786310b3a17326e9c4871adb012c700407780ee2f9c1658be7010a2bd457884591ada321c73d86b91ba642ac29785351892112c30284c903be409c34f86a1087615fc32f8681196614547394dd39ada2f9c6438e7b0d821cec35c8191010a116485585351892077c8b44d6d8a0e12ac57a8af1214901de192846f1ba604dc8be8d6d00ed3a0e232846b09363a0a6b6ca7714f6112c3028d6d0a0643fc2d29174a1ff181453b8a7b0ba60a3414e84c908763bcc87f890e9adb18142258a7714f645942d291790d42149427b8d6ca2cb29dc53d846508d6174c24b801b051a0a74779890f81720c740594077980e29dc30285cb0c0a01e41a681b3030e19dc49082f5121e197c3438d090c6601dc8b2517d94ee29ec8bdc4ab0a0e42928b8c5ab0b4a007470c856d0cf63b2c30f4e738c3e16942e94dd3864a0b2c09b8183010a00bc02584b908b2024c35c86bd0e961ad436a806f04f2390c077852988de0764302911f0ba6174470885b306f60db402e827108f20534013850f08c7118c29445cb86ba18ec2e54325864a374a3bdc01d1d9518363bd84fe8b970d741aa83970b9618341b685be864b12e422c81d922e20c945048b6b140e2ddc2fd917b1ce60ae417a908b16d242161d98fb5055e126c2eb801f1ce139ce2fd84b9210a17ec6a387c121f243dc337859d089618147398698a2f717ec5bb8b6b09722dc416491738cee43e46a39084864b07648b98324a2f33b2c8bacd6d0d4145ce01985fb059645d45d0819122e545d62fd818322e7355c337844b22331814350432583b206cc88c80330bf60b2c04986c11a8e43dc2ce860510820c94485517183b212ac8b88b6b22ea45cc5b851779dc63b2c33f51758a0e0d3416480351ee6167487b87b30daa1c0c12580131c2a453a8b8c4ab03b245c48b9c5070d063b8a8b8d11922dd42967d38ee30b56)))) (q (q (q (ReplayFast.packedGroup 6 0x23920acc2510dee22040ac88bf11c523966db8ac291c712dc66380a5036a20a41a0834502d612643ea415984a2220425b8343068a05644718043007e009a471ccc711bb0d0c1a08345014a338c0da82e51b4605aa0acc15904a21bdc4688881198e12dc1a18341141e011467182e5035e0b7c15748d1911a2b4c30c860f06820cfc6808d4505be0c9c3438abd0cee06344958921078624c2440c6f704a2056436887671102234444688db915a2b4a468c16d115a2b4c51e819d169604dc0168eaf1b2e13ec58b834d022922064768250905f00d48a6482981a233e468082df035d1bde73e825182b212dc5268895111a05b441781a114d21bdc66382508def132c37b8e0d06d20dd41a0833f01ca281c0a68137105207f41e18826905f29fc4408cc7105d22b62c48fb6910312dc128cc371cd222045374159896e09440ac8a7f115a20be2c488b482b30dc41ba814f03ce06dc25b808701e620bc29a893502b2003c3758494919300dc317482f82de06dc0a788c5147a03444178f9d035d231672a8e0e916f12dc0438d98904712dc1e5c1b71cd21b1c02280870a6a24d400a872684a30dc41ba814f03ce236c25788dd036e094467b87d506d20dd419f814d104604dc5138a1b05a6238a128c16f036e0da41a18375068203440a683cb05ba00f47c08250879703441a0833f116e025c46888e3143604dc46488c50796231a468c0d106860d0451382af026e0c842fd88d091c70d34164894a916f0cfc47788b7026e289c1a68a1a91bb0d0c1a0833f1e6e06a416f83f7063e0aba46dc1b7096e22cc5ff80a5140e22fe0219152916b1d9c7db48b38d8e34cc2fd85ca915b331c66187ee912b06d41a083451b6e2932446c549202522067488a068fe31fc404a8463007e35640218a8906e60dd444080651a523abc65b8af909f616741698d45111a05b444a85fb0bb9225625b87af0f6a331c3c780a521da1592447c52f1c8122361a0833f0cde19dc572844b07f1220630c860f067e0344706906519f22be456d82df15ca1a1c43dc67711011fc604a8a5510f61fc2444c2cf0fd521ee01d829f10962b6c43ace490d82351c165884d0b3a43da426c29f2215212e1a1833f1b111fc604a846314aa2a2450a802b10961fc4046484b896e1ae46638e2705ca1b046a3834306820abc15c82d121f243dc572859d0cee3e9c57c432d805612dc35c86bd0d76331c35a876906591fae148914488c702543f58fe103b2285452a84630086017c574848709661fc47c589ed08ef17e435c86bd0e961ad423b91611af5118e52a81d9142a0da41a18375068a009c0a687f113da1ae435e874b0d6a194457484b3090e1f242ac8f2d1c3e17e42d9850f04f2118c2e647f182da06440bb8af9079a2ac23f5c0950fd61fc2415ccc10bc51fc6265805a8fd73f8404a479d8cee22b239ec1550e4d18be1a183451b2116d60cf83cc8a8715246fc43bf836a36da1d2c1a107990d4602c9152815f010c013409595be0dc41b4833f012a02bc53283a508ae0efc2c48b330306352c01886bd0daa0d4441a81a1157203cc8318e0d14410d4656f80af14ca0dc41b483a508ae02541df858916661a0c29e8d4b0d72330c0c183c11402186c1b9833506820d4441b888d034218ac55c815712ca06d429b85391c82410459185bf0b6a22221a8cadf012a02bc1d283bf0b122ccc1b8836908ae1a0c1e083510fae1fac1c384ff11650d4656f80af14ca0dc41b483a508ae02541df858916661a0c1e083571a5a405c1a887f109fe22d434985fb116113fe315902486a3060c1f687db070e0d441f7884286a31a0c45983c110ce195c31583a706be0b2c1a843bf86e20da422b83c114ca2b7c27f83ef077d13fe41f818b02e22ccc1e68ab8877f0cfc43d886105961e9445543a595be02bc532809506820cfc1df854309fe2ccc2c4818b110e21ec41f84010f3a1cfc1ab83a5029e06b227fcadf012a02bc53283bf0a862c741a0833f0a9e13fc443887b0c5e195c315871d0f3918be34188ac89ff153c58e8341067e07d40fd81f90d060fec1fc81a105722ae404880310f9603cc35c86bd0a6e330c36a8157021a042c3ce862f0e861cf427f4543963a0d0419f888310ee223c2c48b330d06225c32b862b0cf21fc43ed838711290efe56f80af14ca02541a0833f03120efc2a1888310ee0f2c1e780910d82351c87c4543815e299456f8189078202541a085430b1207d4599853d0356352c6fc86b91526331c80d8c3714423a44591454386820cfc44383c310f502be0578b1d06e20da422b809515be0d0419f854316661624443887b0786223a2a1c09506e20da40578457163a2b7c0c283bf06860dd41a0833f068a067c2a18875110e220c4e181f503f600f44268829004e079c029814c8a8702541b88369015e115c58e8adf030a0efc0cf8375067e150c43d887703ea07ec425882703ce3f040a645438796270c1e182d710b90efe1a0833f106e20d41e18838815f025456f836906ea02bc0d484af079a38bc55c8a21029a05bc75e40af95be2ccc2c48095015e2b7c1a183451a0200fc013819d00862ae40798053152612dc49a40af812a2b7c1b483751442053409b882a812b2b7c265836906860dd41a08345012a02bc59985890a86236c0758a21029a061c09b88bf007e025c1df48db8176) (ReplayFast.packedGroup 6 0x281c1a1833f10ca21244288a5d10d7010412c485186020dcc1b4822f04fe0a8c42848498b5e171c8188a5c8fe30d0c19f82b9057e297402085af04b1184e3f58fc101560254300830109961fac52a80ed140e3c942318a6e84df02ac04a87eb06e20da43098375068a420c0208a0704de3c6c02f8a6e8fd702ac04a87eb0fe20bac52247f1812a1fc4162860115121fac172844f096a126c25088490d821aec6a3876921f23fc43378aab10a7141c2b64849812a1fc4162911315111fc63f582eb01291fae04a830102c60ae405584cb01d20dcc1b88341067e180442988490fe20c4c18882ff10d621b41e187eb1d6233048b4486f8ed21d9c35d8cc71a4d21264248fb71fce214a424c0950602058c15c860110a621bc05584cb01d21624555884906263adc389484986020dcc1b88375085207d454b83a503ce0bfc424486f896e21bc69380a90d821aec6a88769062607d426b486f8d8e1b3466386bb1aa21d9c048831303f2135a429c0950c0202ac52a8a45096e214c0548cc70ece3fc44598a7e90a729140db88948fe31c4466387130d7602ac52a8d2715111fae3d288728f3b1b346a882eb1bd91cf6028861d8c020bac78c43d587aa25f20b9c09d0936379a055c4cb012a0c040b980aa88c7121c84c41f78c023f520b9c2dd05b21fc4029816386e60dc41a1834105fe0aba055c09503ee0c041b8836908ae0b7402184ad06e60d0c1a0846302c602ac464805305fe0abc15c82d702e61fac1758a8e82e71804248879d05d645446698d470ede2232055c09509420c0426587f105ae0a9c04a842905720da41b983010546187426580ab01d621bc1758a0b04fe2a3a055c60108520b7430d837306820cfc02f85bf015621bc43b8883112622441e785eb112e1a4444c40ab88520ae41b4837306020a8c30e82dd00be1c5422c84b506820d14055809702d6214c50d8ab71e3602240b98769124a1cf4478485388520cfc13f8a0f02e60d3448a4715945a09fc5834163812a07dc16e83010996180438a87f105720b5c0b147f185ba0d0c1a08cf9055e02b40754163944e0254580816304fe00bc1758fd5152e017c59d47158c020b74180837306e20d0c1a088c900a62cec54b82ff0b260abc36382b91a6633a42ef4463812a07dc180837106d2115c16e804306860d046f382b5056e0ae417284630c02058c464805309222a5c6718cc70ece3fc47068b4a82c72c0404a80430602132c1b98369144e0a8c13f802f02c60c447ea871516761ad402f806f152e07c425b8c7e88c70d0c1a082b705ca0ad415c8de705ba010c180837306d210a43f882a30c3a118c50d86011bda1c446a88cc70ede3c6c583805f1ee22a3a231c42906860d0415b82e5008609fc3008ded0e261c446998cc708c63dc4505446386820d0c15a82b9056e0cfc056846321ed1fc616e830106e60dc402982fe8fd7448c3008c611bd91e7680484910e223544663876f19c622320b1c37106d2115c1a0834512e2214c4c4809701d602ac47b81631286054455e461d86820cfc4b88d0b012e214a231c853047e21da0fbc1f71b2e2b6a0fbcce9012a2b9415d860106020dc41b4845708c617843d987030c32183c1a0833f0c3a2be434389c70f3a34040b6834d03ee004c01a824a8f3b0cfc04b834d0326248230ec5b5156203cc0bc81f688c7025415d84ad06820cfc3378677138e2be423180971b9d118e2da8ab1012a1804680816d01e633a40fbc34d006a0aec2ef87b30daa056672a8112812b025423187f102b207dc30e8a4501a2186467c8fab1c1a0b7c5558d09152e16243ce461d82b2186c30e860f0c3207dc7488aa10fd61da42fd84b3111b3fc47068aaa8fd705640fb86bb1c92222454741f78bf607da16ec03f1ab107de0ac81f7148a3abc73e84fb155616240c382dd0dae1b543b6878d1a9a3fc216ec159141607dc52281371cfa2aac0c38eaf09f60944547802f021a0454079834d150e23440ce8a9684a30b7401e8fda83ef282c01581a1011e1b046a381f722d62aaa0fbc02b0342023c35d8769115906861658e57151d05660ac825103421fac0fb8d4a8fd70ae43f583510def0b2c58341a1896e05640d08251057211bc0288ecf000600a401989350d321fac7068b168d330dcc1ba832d80ca3562128c1a102b205c40db84b701221ae46638cc3186e1fbc0fb83511c1a2d620fbc1a1036e05640b886b9096e331c0528043186e406c3288a2c83430564128845900a2068419681f70056121c7bb41f783ee283a196c15904a20684028845903ee1bdc35d8e0d0ed2236a0fbc4b7010e0d041a2888d02da024435c8cc7014a06d4472816a834309442378159096e0ae40fb82b9059a0b2c19687eb156e2c0444681a1162e134e2fd8774865b0dcc1b883690686184c1ba8341068a019450d82af008209ba0fbc08b096e132c033802b090e0394883832d09a607dc4f6425182b212dc12888dd141e2b0c47182cb156e388c56985fb0d31238e25b8d850d761da4328801b1a5217ec7f88ad291bb09440ac84b7111a05b46a586b9198e238c5168edb11b92396297872291c70d041a283bf2035220617282ae84a3056412886b90dee22340b6808d012200a401982b90c5e1fac58346f79c922adc3f582db05722af40c4809084a3331c25b8341068a22fc05281b51d22)) (q (ReplayFast.packedGroup 6 0x1594266815a901714d40bf86050d72022c0a780890a9e17ec7a481b1101523be35c85890a6a02246df88ef1cb63a447128f1718f9396e35f878f0d7205fc29a8089173637e42b284fb0a4a3c5c28d8bb49b7f12d43608d470d72176e2ed8f4491df1afc3c786b90b1205fc29a8bad18ea051c25a852d1b7e176e72d909482b7396c0ad90950d71056e0bf85350112024404688ef0bb6000c3b284d50dda122c7a1815b0ea20d5c21a4e5b82fe001c22c845d08b6023436086b90f82330c2fd8e6b1cee41b40da840b1a2e19c43398b3d1cb505ce16b8172a1d70d3401a9005a00a044a86dc34d0009223e26a874b198e436c0438ce3014a0c240da911b193a223c39150db9ef230b2867c90f01213c36347841f0b05093624d8f0c848f00bc0374005849a001412350af9a66178a84fc28d0b7d21fe31b887e86d70ddc1b582a2916b3d2445a509985ca3cda2ccc507095614f42648ee31d9618cc2cc5093a2963eda843c04b1b21136626084d8a0ef0b2c3e746319dba345a2ccc4ab1e4e15b42cc8630a0cb12646495047856e06d48125031856e4096012816aa027020403e80571ded324e6498e708a9b0934036810a8a9715342a58e4aa013327c7254ffd867e0e5c1bf443588163442218c43506be10c27fbc3bd1bd53fce13f85ff133d19b624e849f0cd93f9e68d83869eb73d6c6448bf49c5f12b405d8e2e99cb00bc13f8ce49f0312a47c04d75895235d227fc3cf09fd3f6e0f4807686530b441944f918412424a14dc4bd053521de067887690a3068c428484b8082212a27bc40d09ed16562538f7a825b3f0409642658b2a0992686c01b1a192bc604a8af099f705ec67d40a78976029a714c0351c51390e01a8e429df3007477c48a78942229a7c2c4c11f093e2e2608dd69f0312fc0608f9111b53dde22a86a082fb05f42954cdb81b6336a4a1c4b31286164a50aca15056d3dd62d78d409edb3314296452793da1ae435e874b0d6a149a06cc0d91f253d7687580a49eaf12642bf4f378bf63d5a78bc45921553c1e0bf84bd036e39ac35c8f090002000c49a4d8780b20a642d78d6f1a76350424b8d869bd302ec6f44ebd819e051c83749318ed224c43b34eb78de2071274ac589005a04dc6c84e8184f239d62d78d669c57135435b8eb89bf319bc6f2c455223136f63b485531f6d17366bd85b304f217326d1c27f03ed364625984871e0d1c963928cd29b13334c69acd350b2535d606984dc9a9b0bac74a4d27863a174267fc5a9198933de25284da99d713ec78b47ed897a1fb263fc4c31f2d318601d807a95f303747c9486985aa3792431c86510d217644314ae9832a3dd2572c033011d0cce168833295b7064467843f387e60952316c62d04e6186c1bf4a89803a008403e4a559d2a3ac250ac415083e086a4ebcff719c51d1e16c8d4488f700c423d874720ed274e2ce846c938b0b340c787ce9383165c66249b38b6617524d6c1b31b4d25462a49046928717fc66387671fe124c63738cc70fdd24b60298436925714d439186b909e5249e2fe8df6924b073c715491b8ca2006c69449158c023fc4489c76911e334cc6fb48ef82fe27b2472c5ff096a135a471c0531d0123760db8c36905720ac0484123819e3402090c121024602ca444cc0102f62f5a3a7ccc71b79098e01c826300fd13de32d83a689e705fc046412989ee04a407f44d18986137a0d0c74f0ab105f678181d709e63902057c4d1015e2a3c4448a0b03420c92057c4d10bf60d0c1a08345096e3d743b487670d76331c05788dd1e32029417281b5089e0abc25082b905a205ac0488b0102fa2ada46ec04322a63db2057c0af05ca0d0c1a082cf055d02be0208f5d0ece331c25b8343068a02bc671489380820a4c42544d18bf600cc16590fd09a20c9450544d1859600cc87e80950076036c14f8e75153a116425984d1155612ac4499151219e2a1a46dc05f098e1202468c4b71c4d21262a48341068a2122459c0431b79226613f8cf4912b0d0c1a28ffc9127066c1e648919c4a0252446cf890e7d21461a0833f05be2142441c0a5036a338c17283430682146c6a182b690ef12b40cb8e2e90e712cc243808f0d721af43a586b510db11d442bc0710a1e214e098852a90a311241fb4849839e05aa3f5c113021613ec70a426f85fe113a055c0c91b8102563f58fc1012a09bc16280ab0fe335d43b446138a7a214a055c0ab012a0c0426580ed04de0b1430087eb0c26017c79284c70902356417285b30052023c36087c11ead184e05580950602132c076861304de0b143f583410fe22ba458385431c4616bc5618b590b0a05c42c4853519d51fc630980950c0212cc78d84d7143628542c48e231479184e04a860104de3ac436086bb1a8e1da43f8861309663c6c26b8a150b12172c51e46138c261fac05580950602132c3f880ed1e4a0da41178373054609bc75886bd0d6a1b046a88033058a18045748715145a0c5426480b510ae010c85747f19f821faa309c7eb1f820254137860105ca33d413f8eb10d820b146a883130d761da450a84b51f6e3fc40fc916f147909be04a87eb015618047e08a070c260b943f8826f14ba00bc13f83111faa1c44537877700be131c84f8f5684df132c04a80ab06021fac3008fc101da212430982e514aa0b541378a690ede35446f648498fe2) (ReplayFast.packedGroup 6 0xd0419f83fb0d061a445b0880b03f223f447988f50fea2402405c18711f11f2e1d487cb07ae0d044c5840106820cfc4c589811342195c5db83868f970ea42fc842106820cfc33783d700f20fec0b6880b03d23dac0d181990b1a2d8453b8acb0f2e1e7c2a98fcf0dde1ab448687cb197610040e4480b88420d0419f866f07ae01e41fd83f906d20dd457881fb10160534412809701d9202e7e08e91154a2d442c7c05109760bac4eb43a98b1e0ea403c85f906820cfc405897f1312203c4068999070e1f7c3ec87570f0e13fc4cb8553132a37c4244480b86820cfc226869315e223dc4b6897d1302260c4c383ef0cae188440588f291ef0d0431588f712ee263c4d089a707de195c47e880b8aba202c33c48f78c560e1c3eb87d91a5a1e1c47b896f1326262c1f7865311ea157433c48f789fe061c47f83ef11ee25ea47fc90111ef103480e43a980f20d0419f88f7089a1a4c34a8af1135226444c28979134a196c20683ef070e23fc3eb816f075123de03c8341067e25c44bf89891336266434183f50d220e1c5b088f7133a1f5c0bd865b081a0ea22c7c58f06820cfc4a0897f1312266c7b2c9990d22189c62b899c92830d0419f86930d2a26a44c88985134a1fd63fa83868b1f0f041b8836906820cfc33b86751ec61a4c22b81e90b1e0f3c1ed8993131623d41048c751281163e4c089830b1e19327b1c341067e25fc1e789889b4b0d0419f8da507af0d0419f83c907ae25f27adc1a31a013d2e01e908e9e873abc27d817b0ac93a861a083450a5e14d40928aca9cb7212c5474a55965629dc5a88b0f14aa2a92727c4d51e3232847ea876704be0e3c6638285014a1c2c722c40f02321c7a715c49b127b175c73849398306433a312c6250c9924de49b89390ab624f2689d0811a262f740b78be89baf19242e74d13830e344a6e2c17b17a902c620b84150161163e6e2858e9b83167c3574d1f80ce0532650c4b71c55327616282bf17e509b62e9826d0b9104a609480ff09ea149263fcddf199531d632984111ec5318e3128c568163014c0584c578c9a1fd63fa9016985b00f40b9425d892e0972447c49b0565222644788890322318a444c88f11112fd603b8b9c975b01dc5f24b1f8b7e173a491c2cf1b91223e0c781791a3d21b602e892290bf01747b2480b9eb213da2ccc53d1015066e4368c75163e2c740cd8c9d0ca2006c40584990a8e39c20cdcc57175a249403c8487033631fc5fa85991942388c1718f5b10bd166662b8bad124a01e424384590b3230b425b804503223cbc72786b90d761da44474c7f99d2066c67c82b9124a01e462b90ff175916664928079033621b463a8e99193a12d46e080210086315c00d84c9175a2c7c58e8599194231fc5fa84ad1b7f39c42eb8c9298ff121c045819113da20ec35c81b10e963a8479a4c5798ae21b463a819b0e662be403c8c7f05320b8c7ad913c98ff21b463a819b028e318402a8733163e2c742e385c51a8236fc69d4c57996e16744368c75168a327422c887718ae066c67c82b91c62328463f8cf700f235b684a915498ff066c4368c75028e318402b8055163e2c7429585791abd2d160a380591e8121b64368ca11c1a2eb45a28c9d033639f45fa8eb50b2a01e25a2c86d1236328249ac3a31bd521b6436892500f121b64368bf50b12352c35d87691f6d21b62c4819b0fdf33e415c8cb70b3a424a2edce172025066e2ed819b00f2034c06e8c7f18e9066e2ed8b450ece331c3b486e7126a30b401d819b19422c7c58e84b710da2fd406784ad1f5632dc63a85030a161fbc62b8e91193a32d461b82e5036a39c42d28ff7077a009474e486d833632844368b459ada176c5a28c7501ba01e47488c9d126a30b40288499092e051c25b80cf17ea066c6508b1f163a3cbc35c8cc70e9630dc0da857f204e143c23c85b30a5a36fe24c849708be173c8078e169adb176c5a28c75019e2fd40cd8ca10322176c5a28c75019e2fd469d859d01ba01e42d78f5b219d2d165a28c7f97ea066c6508935185a176c01d81e901d2382c7838c570a9213042528b1f163a1f9a5a2c935185a176c0cd8ca101a601e425b8c7e926b176c0cd8ca10186031c63a8079126a32742598b4518ff17ec7f84b458bb6066c65080bb10da2fd249ac5db018602ec7a5486d9f9a1da22edc86d124a039c3d6886d17ea249403c8bad126a27b435e86b50d721d2c01585db193924d64368bf503360644650492589823762453c4a91f1521b65d6886d00f2229c64e848708b232dc2ce819b194240d487f8767057242546a28c57032e35b463a48a7996e3abc28184ad098a2c7c58e900890db00fc2568b1f163a41ac738419b833639f45fa419b9c1a022c0cd88a701c607a443648a798fe066e045819a8e73130c6eb419b9c1a12ac58f8b1d01da039c29e84c91c8a3c9c0cd81290b31066e29e84c90336249407e8739114d166628385991ee5202e28d8e4103ae202a477c087198e1c8c052852f168922de2608f9690db14f463a85951b56141c6bc42039e16062c101480b890643ca266c4b7036e24d40528015116e1b1a0adcf2f0d7a1ad435c874b11de00ac0ad880b099a176e2598487009621b2266c6b90d82351c64e86010922176a0adc02b0d761da435f878f0d7a1ad40bf853508de194428d80430a56149409884fb00e2))) (q (q (ReplayFast.packedGroup 6 0x2d0c189900b0ca6101c0278dfe841343dc2ce834306823cf469d41a98072423a035c3c7040e06a42fc837306e2082417f806b14160f543d786b907a2352450343d585d60d0c1a08cc70eee2d0c2c98f37008628b42d982b7093e12021e8cce921ed01ae016827f00d61f1481e84871bde1d9c2ce8cc71cfe0f42035c27f00d60c9481a87690ece34cc66390f71cfe16741e8ca451e962a3a035c27f00d6396c5a182eb0d8e1b3469987c121ee43e479b86291f760f362c887ab041b1e142d14209878e081c0d4884b04120834016827f14ba435424387ad0e29083625a80950bf2286c50380351d623594360866f1a8e1f0487b859d079a236c2d985ed1e6e1a24172869b1b26083479243cd8c360dcc58f4209896a02546da80bd079a283c044851f05ba33e451e82d900be14d41048a2d0cee116478a43cd812a02f430c860f04fe147c16e8cf9162e0b6402f868704122c1c33b848711410f1e10381a9078e28d413f884b161d0f1e1e38fc115490f1e103803b05d6028c425862f16a229542c983a9a0c21b1c2ce8f0486b3033c399430f998e39fa104cb0104fe289a103c5f903522cac10483c10c32183c19f8207061e2ccc34386770326248442589c2861f025425a833f079a2ae404480f302f20c3c2578e31144200b41ac90f90f661b5442589c3101233ac0894359812a38c4510802d095e0f3455c817901e60cfc33785710ae613ec29783590f5e1b442ef81130b3a3d2c4e1435982f202246618f4912ca0f3c404430f879a2ae40bc83c114ca00c46ab866f07aa2412103c5f903522cac10483c1012a183c1b48341067e05b41878b33034a081c53287cf006216746ab83590cde19d44e189c713561a4c4de8c5713710c3e1e080950c32183c19f854f0cee1a1c87c87af0f721b0c73d8a65032e2ae484a8819102e0b5c4e14209965602540f48a01066a066c7b5844d166608240b681a30332299455c85351cf61f3c018890d0d72355c84a86290cae117422d87950e821f642189021103908265958341067e0ea20d4c5f906820cfc0d48b2b012a08240cd8f6b089a2ccc18783a987f60fdc33790f90f721b0c16c8e7b14c90c3e0cd809503d2280419a816d034606645328ab90a6a39ec3e78031121a1ae46ab90950c52195c22e845b101e1e543a08430841306a430c860f07820f1c1e8820716661a1c33b83d6840f2cac04a81a507a906a62fc86190c1e0cfc0d4809503d20ea410383c1061e08bc1e882e3034a1a1c6d283d71ec619dc3498209069a261c4c08c75127d0f5e6d2894113350f461a0833f12de25b41e183cf128225c2187c16d012a0f441eb830f10962972187c3c10c32183c0d286871b4a0c3c3898d331bee177c58b859d1e950f5e1e086190c1e0da41a1834105ca0bac22782af093e0f540d282d7012e1a1c58b8a8f016e369433b8f9113350f5642582e287a302443608d471aa217841eb8314840f02541a1834107a20b941ea81a3089a0f6c1758207055e0b5452e4207889e126c24f809502da0d0419f8091219e1b042ce8d470bc219bc1fc82d5151e3a4c10343db812a0f441ea8f6b012a06640d182e505d60f6c5228aab150e0214758844f0a6a11ec35c84a1036a3c5c7208a9c87b702540cc81a306860d0415b8fc102da025424f849b040e006c02f83db147a283c5038a2d0a6a02247588f170d710f6e0178fd514de391c3e743d585ca02541758a97089e127c4258fc1040e2c04513805f005e0f521e8c3d107b6212c58043db87a202547b581a310962c5c56d8a5c87a30f4467a8a69096a00d401f82dd0086275c54b8fc1112a289c1eacfd516750f4667a816d012a3dac0d18199089a29fc52684b5011214d404a81e906221c4c3888d330e4e39ac2f0880f1e3a20421d4c3a9078f0d0419f83c71a1625041ea83cf07a223ca1eac341067e25f41ed88f487530d0419f83a907aa26244be88f50d261a544c9898f1322262c3298627070e157480c43d5875217e41ea865b0d2213dc204840b081a0c3c3898d330dce178427f89990d26269a27fc657070e1f643c383ab025613fa348c6951ec913de1d483d50cb613dc688899a89ef1a4c27b8d111351196e39787350fb61fcc1c389990d2a23f44d284ff0aba26821eac33f12fe23cc3498695130e260c4c289810cb61034310855d074e3d6433c43a9812a07a41a0833f075225f42008983071a10bc3a187db0c7d0ea604a81e907060ea4200842f0e861cfc3ed83571a5a0e1c1ea869110150f5668889a48753108404a81e906e60dc41b4837506820cfc4b788f5075226441fd87cb07aa381a3e5c421068202540f483a906820cfc1fd898f0f4a08bc6e784af05c50f561a0855d13150ea61c18691104906a62fc8341067e0ea421087cb035207a43fa83c700f20fec34883d507062034412c993131e3f9c791480d8706100421787430e7e1f6c69683871017405c4d343d586820cfc4be8983130e0e347918d2f202d0f1e1a0833f10160f1c1ea480b86820cfc47983c311e91fd630c860f02da1fd403c8da50d0e069440647f582da068c40641a98f960ea42fc8af1085201e43fa816d10162d840d4880d94ee00c46ab480b885201e42f087af0f6a1ee4663878f0d86202c4d183f512e5202e0b6842900f207d43f68091154a29dc750819d1e862b2a3fac0790842) (ReplayFast.packedGroup 6 0x283c50d8a27145a11640288c3701e60d3435181bf021608847d386e10b3a0012196c48716762c1c5618fa701e60d342ce854c827301940578139066a121c1968b59067f141c25581a71bf90cd67b58a3c865b04e403288930156023435c86c10f8209666618cc70ca2246c0218aab15a612f42fd8d2b036a345a09cc44906820cfc09c866f066904e603288930156023435f878f0d82351c057832d090e04e412c8ab68273019429a856509f643e409c86f6865b02ac04686c11a8e286c12cc2cb21f1056e032889301560194045889307f602343608d47015e056c55e82118cee43e20adc5350c32153c3078687011a1afc3c7806b06820cfc6fc82050aca133c0ad84fb126e22c44f089e9078608444f941a582e628d45528acb034a01940158b6109e61ae430c860f04b21a1c22a80790cee05fc29a8085067e12f473b872310320f0c40f4259889201940458893081205fc01584f30d721afc3c786bd0daa1ad46618535161e011450180f3121a04ac0df825902620cb47028564865b01ac6ca42598056021408582471a3a0d2c13d8e431f7a11643ac8488834b224c5878a3500ca00ac0bb80f30a7a023435e86d5034a09460d38daa834b01e41a687ea82e7019404a8af1146a2a940228893161e05cc56581a50d7239220d2ccc719863b4a0b9c095154a28d40228af1011603940b981b5034a2d8478586b9198e3b520d2c095146a2bc41b48375067e0e940a68079026e0d34413417386820d146db40ab805600cc50d40658156019453b8117894a01ac26c40659fc2045c16e84ad06e60dd43ea8064822f00fc1a18341067e232444a811705a61f7467082af146a2a94578831f063a367c5878173118a2b2a0b9c6190c1e0d0419f85b511721a1c2768078822f01ac30c860f067e03544288d0304a240dc3438b6100f221ec58740ab812a32c4055809514de39940558a6f06a2281c52284b7015629bc02281170d8e220a08bc0ab14de045c48d8a7e822f1b9c369836906e20dd41b98117228e02ac53786510a36006c01680f302f604ac0da8e410932119c27d8de10a55045e4248094815702540b9803f0156212452640ab82e600fc0558a45010e00ec50384870096010452e802908b211bc07985fb206a045c7ea876904620062055c173003602ac04a417382e6335c04a417388de0dcc1ba8d591122019203ac34100ea2bfc0d28b2b012a0cb4549804104b2299405e817284b301d457f81a5165601042068a2108f62c8c243804b04b10cb603a8aff008211ec1b98375081a028c196447b881a28840d28b2b00ea2bfc23d8a93008a12dc02085af1c46365c2348b3314ca126479786b9198e3d7223dc07515fe010444a425986860cfc42585af04f2096415c8e9e881b01d457f82991095069603a903315fd01d60d28351164611640d2807505720dcc1b8834306820d1420686c71f822a4c17f8051186e11ec0da8adf056e126c250816b15722be45958d3b0b3a38346b68b32881b10345498fc10349103669986bb034a01d415c806b06e60dc41a18341067e028c17f82b7093e2b9453282d9163a103427f8b2b0bf643e443e83cf111513fe0d2806b1ae9103606980cf081911ee25d8341068a029446e83bf1571069603a82b9144224940178373045e0da415181a5165601ac23d84f7a18243da23dcb2b096a17ec3d787b9198e1ddc361847b0b663cdc2f6868909ee023c53244f785ca12d401f82dd112a010c54980a5089e06d4691447b80d617420d2c925165617ec04a8373045e0da41518a2100ea0ae4035833f164611642438325133e276c5329169022e147c3d78db51666425455c40758c32183c1a0833f08f62cac04a807514ca33e46a281a50422068c58e868709db0b244e3407588f62cac03582cb0066023c3608d4721ee1674772847b16560b2c019808f0d82351c87b822f21f21674035837306d219bc2ec886312ea0a8c03a915288f70d041a182b509361ce40b1406b8c061814276806b08f62bfa035c4ed0c0a2cac04a806b05720b2c1648a650336068c226910089db13b423d806b05720afc1618a5d1602180c587809503463512276c2c500d511ee03582b906860cfc42585c710d5103604a8b2a88132c3c1658a7687f70fec16582cd16010fee52e82c914d10fe605f80c907ef016c57843db8f6e361219ac2d107f1045e1b9833506ea019416e8a07148a27fc53790ff005e3dbc3e281a1010e11647ea84870b42167c3b48261050208d478c8ca11a6642a400c82ef022e43e432a84ed052d0f1e17282b686b3154c78b406b8c0a01aa137ccc119a508260d18ff480d7180c035420785d612f44eb406b80d617141048207165601ac13c85f9154a0bac25e89d70622000402280510e2628d45a886bb1192023c53b4209840e01ac1b9836911b62d4422c8fc10546171c65b8a77010a388c5b08e7b0d723a84855420786e601ac1b485c7040e0a8c2c2804108d2125c24c849b1ab2082413780ad089d09be04a81d50afe160c2918dd484130dcc1b8826e840f0dcc1b88fc11a760bfc24d844e80d7081c1e3806b012a08240618732841302541b9837105fe08243d787b9198e1b0c1ac43d7896a1ebc3bb90e30f721c6466382eb05362d0c189900b080e002402786591bfd0d661ac8d49148a22fc5a143d5896a438c66382eb0536)) (q (ReplayFast.packedGroup 6 0x389c0da82e5042e0b4472b83fd06b63a0a192c5fb02ee16d40c880310306017c19285eb182a183c87e45eb819217ac307c2cb1cae31522f5cdef1d32319a192c5b502ee06441928c5c8b6b05dc0c7816d0b6a2af455f85d99b5614fc2a085968b6b060c0bb833f00bd165e7258fa6890312ac29f85411c961194286849d094238642dc859b00461202192c2c50649163e1cf852a8ae30b241a6803521ee37ec08944af8eee17ca0cfc4b3090e3b9a0bec19d05be351205fc19f192a036403c8b03160205f405f80d101aa30945d28c6d008a1624256802d026e23146c88c4f1922152475784c50fcd05f62578c6d0ae232445818b01196e3abc31c851b1fca19442cb806302f912be06c8079033e32542c487ee833f067c6818c6c833f067c0688ba505a6163a0cfc4af189e067c68044af9a0631b425785b50faa2e922dacfe1118a30922c7c03f195236cc61288c5189d15c66cb803f0ae2338403c4571895a15c46588c6d1fc2309402887d5174a39f409b802d192a16246c845718bf615c447687dd017e03545c08463183515c602880870bf612cc01f84ad0602001422c8e7d196e3abc2d285ab0a060d7447687dd01aa0b4c48481af0ae2121c3e281a1005e3c643b48fd705ca17ac699872722d2277429786470cd23efc3f3457189662e6c5dc8a291fe239c43b385d7077a331c78782b28abb15248a0454d858a334c3d787b9198e1b0c5a180011f35147e02c807e89ff0afc0cd44f5857e09fc19a412d890e3a6a061c0c3025913b61cd82690545138e6ee8f4689bb151c346866d0b0511ee1de8de6881b08dc089422d85620acc11683b519890c9e2818e0a83ef175c1da886880bf017c1938c4303ee0afc62041f7881a12b420683271886017c1618c4503ee00f455a8ab11ce1103602f832718860b145e843fb996e33fc75741f78bae0ed46f3405f80be31046cb805f18822f4404281f7188e0c9c62190331c4631246258d130966180404886c10d721aec6a3876909ae3c5c1fcc5531e8907de0fb805f1b0e31020fbc1f700be365c62041f783ee2f421a8c0e31f2507de5c483271886399c35c8cc70f5a39fc60440738bfe163a02fc32718860d445e8807303ee2e2413f83f9189218042438c4700be19421fcccb7064e310c1fc8c471f020cd460443f9864e310c0258f93018230242fe8206866b17f47fc41f783ee31241a88bd1064e310c5578335017630241dfc30f07a10cd60fb8c4906a22f441938c43155e32dc67c859d19a61ecc38182d9188a0cd46048dcb04f2436a19accd3061f18041eb41f786a22f4401b8073064e310c55a8ab11f5a034c2718c471812014425d82eb0bfa164c4eb86cd04f21f0404085f108e23abc2918603114901ce1938c43077e311c1fc8b89005e09fc03981f7189101ce1df8c4707f22e240258327188609fc1a88bd1095a00fc19a80730bfa081c60484c309ba171c42a407380960c9c621827f005e03040398c09061e1ac21fcc35117a22ad455883f90f7e30221fcc35117a212b469d859d077e311c028832718860bac2fe85931e321b1c3668c491a6635447d480d3197e17941898c4510e20a941e48884877f0d445e88327188632dc2ce83bf17123eb462490f70f623de21dfc35117a232dc1938c4304fe17f41df8ff918110efe1938c431f02236c62485c30b823fca02fc3271886010c02f820718110d461938c4306a22e246c286bb0ed21ae4663827f011639fc2fe8c0919ea0b941df8c4901da1f147928c46877f331c1938c431cfe30242618dd886a300cc0428327188617f41df8c491d62359436086b90d76351c3b48cd311ca16743f48c4b0aa63c5c1a843bf80760c9c62183350b3a4332193c3bf171223b41df8b891c1a2f4472b8c41059600cc04786b9198e344c0d683f9077e2e2414f81d918123a443028c471082242c47d8cb5064e3ca449743bf877e2f4416983bf17a239f46a281af156a2ac465b85a51d5e331422586050cfa1a821fcc9250bf631221dfc3bf1c92395c62043bf924a31241df86c11a8e388c62082cb22d50efe4928c49077e302425b804507f2311c1fd86c10d721f0466380a5081306d42fd8d1687f7022c68989ec87f3249462483bf181212dc0158aaf1566121c1fc87690ece1dac35d8cc70d6a023c724830287f3249481a8c48877f2494624808b077e344c4f686b90d7a1aec3a586b50ed21eb462384870f8a156470f83f78bf245821dfc9251892388c0578c40874b0b2c6c243519d22311a19ac4a508d10cb679d80b283f307e42ae871d1e45049e20f812684b3151c2be415f87d6341207fc4f502be03fa0d2c4fb13a505160a2805700aa42c20a2c07b00fa0a3c0a241738bf621f20adc4bd0ec904e66898840800b01d4032800481bf13ec6a0406580ca076406f8e251c1a0d041a2809515e22a945b080311e121ae46638e9116a23b3c61b83bf1595037e03580de800b045c03a800500ca022c1fb83f919a104961a083450a920492002c07502e6212403a817300ca06944498005027205dc0c88ad2827305dc55b80af9c920b2c8b640ab8d8216746a390f6800b01d403288930156023436086b90f8204e40ad825900ea0194057813902b6001451e848716b1001603a80650116224c05780ab011a1ae409c83fb0d7a1b5466386c10e0e07a4042832d1416) (q (ReplayFast.packedGroup 6 0x1f143b38cc71fc2305c78c8c37005a0cd60d08267090e3f54650838f0e1507160e286f10efa1442087c0ab009612cc243810f0c962f8401583f7021e0cd47118c6a821f1804055903b0156043c19a864b1c462f7a087c4870056043a325ce7d066b02ac02584b3090e0cd4441802f0c962f841fbc2cb1d3e41ec1fb881c8c9700bc096827f0c963f52441c88317c231ec442c5fb03221f22441cf1b0ed21aec7338bdf005a010478d87690d76399c5f48d330c023f5413c85af0c0237dc43dcd6917c50cd60558335064a31ec2438459206a17ec3b3909500be02840cd84ff22c90cd60558335005a31ac2fd8e811fa90cd6055802d08b218047ea87c504f21da43b38d33066a42546fb805f1b2e028463643359cea31ca192c02f1b45043e1628dee8157043c637833510da307443d8be50996019c0728087005e0b2c2fd8e4901560c946b286b911063e9c64248838bf6154c7a48605100521ee19a886d183a011425a810f15da025401f84ad196e3abc73e8e710b3a16ac43d90f70f5e0b4c2eb8cc719c6181434682e50d2e08b438a82b290f712b4576803f1ce23abc63782b9059233e463e85d7045a21c6178831d06421fd219ac33517ca31dc0878c6f1d621ae466182c500ce132c076827f0bfe414c0558cf5183a3e9c1728c85099202dc3dbc1b503be04ac02f4335812a12b4576803f1ce2043c6378c7704fe175c15f8335183a132464947a5858a1eda087ce5718ee18046cb8be5058a361435e86d50d82351c35c802b00ce132c076822f1c463bb464284fb0322043c7b083f9002a20143d2811290db21c47f0886c90e3132c7f08bad099601dc1658e5718dd21b62658bad005601dc6c286c11a8e02ac7d38c850bf643e43028f610cde448463e40ab81563612435c1b31efd18f60ec8bf4867b0394419425383320ecc83f422984aa094c114863d0c3d0cee19d833d0d45218e36a8f1090ab14d43e8485185b233e2247c0bd1eb5045615983bd1ce1043e7e1848f1e7d000e08a8003021d09d66ce80e884e309c413a8026904f121c67245058956132428243f9810a0fe47a44171904e05c469848279a72017a412c3b3033241d415b481f856e0f9c158481d8ab244446c244ff859213fa40cc189059a024240bc30f0bbd204625a86bb1019195e050805e887b10f423c43d9872618fa0fcc3d903f107d60fa8f20872b154c3934355872a0d521d3c4011d0e0e9a196c32d01690e9e32b840107920e9a404c0351011203e17d886c814f00ac053480d8bf63cc23b0c33d0ec1202e2fd908a90130b1c65e47f5a23e3842316c6490c591fce01690628fdf00cc886405b83d2016a3f5c2cf1cb11f4e22c90a8883b107415b47cb8a6a3c5a3dbc5ff20f51ec631e835c8c4f162431347ab92623fc2385ce450e160a123c2cf0307411e060a38f408a1b2f6c0bd8c068a0b14f428685050c5d1d6681282b48e3b073c6d341cb83963d4237bc71d030a1bda27cc01b003a145c27c849d08fd1ce67578cb709f616746ae8564800317f4162820705d6000467944158076404a061c0c31b8a2fea109c415063e084c6c547358bfa0f5c87c4295844e0b5414a471da0fa1bdc0c98be88e2b199434346f78dee060c0c38c008def41f45f146e180aa424234ac549099238221bdc37d06f60a7c7084417882e105405b44ed8232101438f431b863613b2348c56b1a110c8e1cd832308ad188e1c684331a36188a342cf690121144e0bd8ca486cf19141b387810a2519fe70b8f4c8cdb3b5c05c465b82323ef2325c60117c1191e01982c7011d18be64f8dda8c4f12dc49884d68c3310a40c48cee8bb300ec705415f82be0ada2cac64b0a55134606584d08ae7432c669450983aa085a194c44d0d410c9625b913882ef060c0bb805f064a030c194833f22690ca670680c285171f4c75842159f3634dc7a340dd82ee030c002816d031e066c55d84ab007634ec23385a50b56141470c867f0ae5030e06e8177032231a410a8c5d0c02030a10ac19102ee060c02f83251c4a2e52070c3290515030e0c8817702da060c02f808b11120c945ca80dd18d22b5c5698031058a3e6c36086b91a8e35443e08cc70076030c63381470fee305461b81b51a4210842228439062a09e47a640c395a2030c60a83d521f10376192818302ee017c0c8808b02da03844448b9501ba2b5c56981470102085410e84e104f210842248445082e17e462e8e3900f600e462a82bd1bea3ac2070c325030605dc02f803102da129c0708509141e44d450885010b2a032c7cd8b790d821f042fe82eb0a9a12f42f8859d136516562538fa117223ce45bc8d4d1f35142606e859481c3060c0bb805f064a05b47068b8d01c2142229fccc70e46003c5a145099b560d6e24e8cf6864b0d6c192817702da14fc5678acb0bb1140628486850a0219fa29fc35b02da36ac283853f0a823e94035860f8b2e17ae325852488fb192c324847c86b706440bb832518d2060c02f835b182a16d606584c319ed0d6e022817703220d6c62e803107fb3e6c6648b4286b70644192817718d2181c0c1817700be064419290e718d10c960c881770b6a022c444818300be00c40b68325090e319c1ad8c5d1f361ae466387ad1cfe30521adc60f08922b5c569808f0d821ae46a38cc7096a43e487b866f0b3a333460a8045014a) (ReplayFast.packedGroup 6 0x3fdc7254103857207140814475853e0c841788e10838b0a7c887411f8bf6014404384b308b240d432b8f190ed21d9c17787d3198e1d2c2988c3708ea047c0e2440d82ae02ac11e8b6b010a17ec72b8b970066085472482cb17421ae46b284ab0a0e38cc78b41e39dee413c8638e1682af103405586c5081a055c055886d1c1a1d8c265823d01d2222483782990b5e078c77647639d62085435c87631841055e0ab80ab081a1b1643c8e0d18f6085463585fb1ac6066c01d832d8b5e435a10ac5fb010a00cc1658e491aca1ae435d8dbd1e2d055e055823d081a21e402981570b5e0a647768cfd03c734ec29184970932173c2d98601058a12cc6a486c10f821b142be41579c1a0b14029803b010a12cc04a888900663ac41ac86c10d722bf46a38f1721ee167469d8d41092e126c27d832d1d621b041628d4721ee167c2d086010066359432a86b919862bf457d8053014602542658761042a0b9413a81b503ca078c6b981571c2e0e8c894904e842b3ac43608d4721ee168435e86d50f82354430080331aca085467a900b062617cc8b481f90225222670682c518e621ee01883598c020214259821506b23e6a43ccb9910db18041628085096611644368b971c462e840188fc31e5e0d666b283590d7121b616280331d62085436086b91a8e43dc1fc859d1f4e2e823bec17f00bd103611e8be101562dac3be886d1786164c17586cd0f8216bc14c840c90db02ac11e8b6b0efa2f8401d85af0532388c436887a8efb08f45f0860114a602ac5b584b308b22f7c15f877d1786021c2c98817061e1b1c663859d21f21d9c3f48f47072a2fa23bec0ab047a2dac5f08bdf0efa21e23c8c279051e0a841888e1b1d091df602982bf0c0229642598459012a38345f487911112125c24c849b112609e414782a1112a02e417282a508360c447a8877d0e21225652c80951de5224e7068be900a629646b781430296106c05c81b51126457402f4893876644a470d48899c1a2fa401d8a59012a39c469d83b50cfa16746b6805f03be13723c8ce0d17d2014c300803b14b202544448499093635f4449904f04f20a8470b889500be35b484a859d0e2235043c88310912b0ecc70d8f5091270ebc17e82b2911338345f4803b14b202547388d3b0c1618542eb83b50b3a0ad46b6802500be077c74e487997c22f8c706886d8c0212cc22c8be91bee1ebc699909500be13242a481df103b203417288e28f230b9411647279de6238a325c4ad1a763abc2ce84fb0ae109261ae8878847b39f412487dd047915567d583bf8f6221e211ec24919f20b6411e864b18ed08f61248cf905b208f404383bf0aaa192e32583be8caf449c81a423d84921f7411e8c19077e195c43643bf849208f40558b9d16f62e8467c82b9077e2e643c88726877f284c1df441f883e32da124ce7d015609240688b9d047a2dec5d0881d0f23028402f82df08b2014425b8a19012a12b401f8e57172e24f43c8481d849203440558727973617ec1698e57172e0b243028cb7069a3a9c4db4249849208f42658e0d01d51c263e0840d9d863cda124c23d099603ac393824918f608f460c808718ee01442598459095a365c69d8eaf18d6167427d82d90142351402f816d006a14d484a80f31ada1d6c368840d0d4d0926393823d0996195c0754017802e1c2412446578c022074444865715da2b9c04a8cb71d5e16742818817057e31bc0fb85b08caf195c40e8889112314d43854889847a307432b8459095a365c69d8c170b3a0afc6b648838e1614d432b470b810e1c2a40ec601047a2bdc61084ad1b2e34ec4418c728f2300d467d4727847a132c075872718ee306404385548f1b1e443c687070daa43aa2aac4ad18f6066c33b85fb1b2e34ec7578c6b0b3a13ec27f90930bba1ebc3d98f170e06155440e4727847a132c075864b8c0221b43258ae718fa1c9c642464b90da12b411e864b11120b0c25686011a76167444886c70b25224669990b2911312b43008ae31b2e34ec63688838b3a0afc40b486d895a180411e8c21183637dc16187b30e06365c69d8eaf182e167427d8193103b20bc00985708e57180416186770e711c9e6fb82c3061d1c2e2c987d30d8d192e3008af718423204161853b9a76107e2ce881687ef107c39582fe847b08f470683f719f20b6411e892d035e340211ec0ab04790fde05580bb047b12b450c8095023732dc75784c9193e39ba087c2cb103a458474f410385960b245f140ab821e0fdc055848700ce132c32580e5023608f4043802f0096121c22c85071f4e226c2ce85fb206a43fc7ea8ca10ed208c4081423d890e1fbc81a8a5714a61c9c5f4411b8fde2f0a087ce7d07ee00bc08780ab0e16046c87f859d0bf606842d990891fa9054e663911c823700bc02584b3090e116416485fb206a3f540d087690ece1dac13d8281047a08c43218d33198e1d2c35a85dd1e5a01c408d886d1106021c78c8c370fa6006419d82ef09d6054c32a87270a75220e61090950cad21b66408ae318361c9e043802f0966121c22c87690ece331c3a5912b196a30dc7968fd505da0bbc08f82810e4e1bfc29a8eb68efb425402f470b9fc2043a1fbc10f1cae0fdc5ef80ab15ba2b6408783010c96305c015804b0966121c2fd8e4e8c9721b408743f7821e02ac72b85fb15ba2b64180804b090e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292401d80ab0b1202547db87691a6622245e483b31c5610341e88bc6881b0ecc1688fb5056a11d466e43d19f6e1da4699888909960c0415f80e9212643e4338888711560eac8248f2a84af02ac5e084b308b2202a0e2c11b016601ec04a81c507a200ec0ec8a6700a6077c12b88e287a3076405584b308b2202c5ea41c58236071401d809500a613242a481df11c6360412bc2fd05f603e20e2c0ab0166046c03d858909663d1c3b48d330f16180422c880b149e2f4c52582bf0bc2177c33886730b3a167c6a084fb1a2606b42b085310f2a24ec3ec8f2a823702ac059858900f6046c5b3840d1789046e05580b300f6132c03b811b1ba62dba08dc4cb01da12cc48a863d0966180422c811b038a202c5b4812f8766150a08dc46316d902ce03d80ab179e04bc5bb81d917f6327401d8601150612cc05981df02361a5447187110d120b9425741e380a61e4208dc05303b2046a059cbf303b22fec64e803b0c02014c5418a7d150202545ee8d13035a078c38980b31ade050c0a581290836009c471822b1de5078e0448d330fa6334c2f085390a6e16742cf85a1208235041e081dd869a142c171835d120504be5f98bcf005e132c02d85fb20722fea07cd04f1dee385c28e80f9025d046e04a80b303be401c47140bf812a078a03dc0ab0236077403d80bf095a162469d859d04ae1f5405083d084af12b469d859d04ae162404a882912862aec27182d91f6e1d9c6638cb505ca1e72271c58907a313fc84940bf84ae162475784fb07a2250c05080bf09621e3c3b68fb6817f02fc0cd43d19052250c626407b83ba046c1e884ad015616242598d3b00f6167429d84e31d5e13ec25685890faa02840cd84ff031a1e3425844e38b3a138a29dc4ad1a761674259845909c620a44058c0c89c716243008f47057e37421e8c4ad01561624259807b09c60f443ea8c2287a324541e844e39d5e13ec2c48c0b02ea14d4271882918450f460508c2484af162472a88dd1e02373203dceaf095a34ec01b80bb00a6372c03d85c304ad077608d80ab03ba0f421fbc6010a75077601b84ad1a76167432587d511263abc27d81dd166e12b40518095212643dc3d787b31ce2331c36a83f7186e066c0c2834d03e6000a0eec2b909fe3514050816d18ba237401a81dd01e61b1c11b86d30225224e32584ad1a76167415f8d888c973abc01b864b10e323b4647464b8c020c0458d84ad014602543b18c9507ee39c22acc43f21bd0f4608d83d1095a34ec75787d50c961564619464b895a025405587d51a7616747578037057e180413a8aad21ee1ecc3818e7107ee30e40c2864b0d8b004c41743f78bae028416c822d076a19f41fb84dc8ab317ec13ac0370176014c13a43d1806e30ac05d81d900a6323c30084ad1a763abc13acdcb00f6170c2e38523115e227c23888a4823702ac04a84cb0236162413a80a307a21564256803f10e221e44a18fb70ed234cc436888914521b1243cc17d033a03ac680487180a213342c4809512863edc3b487671a66331c65a82e511122e341698a11171e1e7601f84ad1ce23abc2eb822c8d8b0b4c3ee8e710bae0ef443882b28ab301442c484b3099a2e2c3628ba302fa02fc0f5c6770bf63edc3b4878b1a6607aa1e8c0511d2907ae25881a50bb9067e0cf8767198e32d43a5855904ce190c24384b31e5a1dac35a87690f163bac0dd81bd00a2021c2c48459005e3d4c75c833b050207ac5a042758156046c2c484b308b209d44058fb70ed234cc3ce83d110f22dfc5bc817d17022226164821090f334cc2658077171a0284436c4ff104f08440cd43d1815616241e88fb68fd32de40508b808f3b12cc22c880b09962df45c5807717461b1648a80a1174911ce321864508e51a5e72a8dcc823702ac04a811b0d8a1e743f4803f095a290416987dd1d5e11a431c85031ce21b94302868d0d3e1a5c18f866505651fa6243903509d7121c028802f010e12cc22c87670ed6331c3a5833b0d6a32d47ef8fb90ab23cb47a9864304ce0a0439487830a2213ac78b479d8146132c0758dd31766180467c82d917721d8e3ce85928d8b374c5d5411b815602546e98a41170e12b408d43d18ed234cc15f83d08d6f1804231433580a240d42fd87671e32331c19a8c36818b0074062463d96e2066c0e28bec8ae70d34001440d805e04dc8434275890e012c84b819e84af148c44e423d8c1210d20e2c19f0d6e209a081c0891b3102ae055810304e902ae0818c85047a2f940558b9d038a076460e84b715d62b9c2fd8e5718de1fbc165825684eb02ac7068b9c838b02ac0818b9d047a2f9463b82c5038a321471187e918de16742b941c58206071425a8c77020608f45f282c50c0202ac5758ae704af122c3a8808500623cbc7e18d650d7219c433985531e92117422d86ae838b040c25a823d17ca31dc01887a4816713240298095099609e4150828f06223bcc17282750165055e16d910882a70a7c01d85af04aa350412b82db2045040e0ab8e57081a040c0ab8875081a040c70681570156132c31e81c5053e31cc2fd8d6318da0b4479781530d71071660b82151841040e11e81570206395c5ef4103881a08f40ab8a59053e025408182f308ea1052081c23d081a055c7068be914b20a7c01d8459012a040c88586050ba216742d587f51ada08ac138805f01fa) (ReplayFast.packedGroup 6 0x2d2c703860113ae39c471583bb078d05ce06787330b8e05ca2aecc2b1b12323a04bc097196e3abc27d859d04ea022c237811b090e2eac5dc8bb309fe1574680816d032e2e5407985708abb09d404b8487196e1674045846f023602f46c48b8684eb022c237811b196209d22aac68708aa181432f869e8a970efc0a244cf869a3f2441a43bf83ae357a13ac4cf011611bc08d83bf08b209d40678cf9057221dc65b859d0fee35b46064275811611bc08d80cf19f20ae465b859d0c023abc31c84ad0b7a068c1ae887708b209d46b68c0b181e1ccc288c34d0b8e21f2267c097011611bc08d83bf096611642888005095a16f40d1819b0cee033c67c8087057205b443b8eaf09f600fc2a585350e72133c2af454b957605140a38e711c56440c1dd8a148a23022c237811b077e033c2888cf88a7714d439543bf812e022c237811b090e14ec75784fb196e167422c83bf0a962e8c5bf8b8d091e05ec07985710335152e65b859d1d5e13ac2b085030a9635b45c78a0f142215542978cad0d1a392a2a5cb790aba2e021dfccb7095a00fc6da8a0b141a39c42a58197077d14ee29d8097196e1674045846f0236121c22c84eb0b862e8c5c684ff1ad9170e04b8cb70b3a121c6c4856189fe0b0c5d2455d8a6a15560c9872a8a77025c243808b08de046c65b8eaf032e169429d8005144a152c1df8cc48a77065c6a28511857232dc2ce8d88877f0ef48164097812e022c237811b099a025c045846f023636d428883bf0a7621dc5c3453b877e025c045846f023636d42888c33064a14441df8097011611bc6158db5023514461df808b08de046c04b81971a8a0ae443b8db5029e14ec28890350ed21fa469988888a7714445be43bf811611bc08d83bf012e13360cb80d51de10efe1df8097032e351415c8510877f025c39e887717462ecc81a8769014234cc4364265877a1c7204bce7d012d05661928264812f022c237811b02b2033c67c82d7012e05641df887102b2033c67c82d7012e05641df80cf19f20ae425684cd0fee30aa266cb1507ed0efe0ac80cf0246068c25684cd0faa08bc1df44cd82b2033c67c82b90246068c2568097099a14ec3fb8c388a772d241fb44cd845e13320acccb1012e056462e8b95064a365c62a4159812e056429d802d04ca2cd45988c8f05ae33e405e833518650996016804b01e60224259845904c914ee2598bb31756180416b84d519f21d9c05e8cc70b262e1a0acc4eb09fe0564288d163196d056601a80f309662ecc5dc860102f20d3426a87690da60562132cf1b0c021da43b3876b034200643a586b51e5a01c4099808904ca1dfc3e985370a21025e045846f023632c46cb809689633c0c7ca43bf899a066a124c5890155025e045846f023609240f484b1189a047c60680bd091e34040cd816d1d5e142c1e0834d06ba0efc48b8097059226ba29cc02d066913ae0d18746899b0d342aa4249811611bc08d873d0962133406784ad1eb61fdc6058249181d1336256803f09d602f4247809d057213345c58c4f0c024592266c4cd064a2e3a275cc0b064a2de2266c34d077d11b61ae850b0c7611b21dfc3bf1d5d12c622c8656849334ec1a685ab049111d62648e00881b16bc6a082990072014c20643d1807216bc23a412f972a1adc62e411b80f602ac0978d97096201441e88589099a250c7db8767198e32d461b82e5036a046c72b84cb01d22f546658b470042157208dc9430bf6395c08d43d18962010426585af09d6121c2358b770532395c07483d1010113ae2fd80511e320bac72b8bfa896312cc22c8bcf0b12202c7db85af17821da43c58dd316ce34ec6a0849b09f612c40e2cfa3179106960e281a50961138e01c8227052a2d1c370841a825f02ac275858900f6365c26484b308b2132c02085af0bf6016c4058fb70ede1f046e9812f16de2f54029829903be15246a0807f11c6148c29c412f8156132c02d85af0082245427180ed16d204bc5b84539a13a161a275c07b1b2e02ac02085af1ba62ddc271c05308eb0a64231cd41081b01fc1e8cd692046366a0e2c6770bb901ee03d8095033f12ac2838fa708ce17ac8b8411b88c62dba07ec4c9103902fe29e84c9094502ce17184ff20a101ee05980ab023601ec04a81c507a202ac0cf8051099a162404380951f6e1da43b38d330fa6331c444852f186e32d40da82e508ea02fc07e8a6b1b020b4471d40fd853e00ec715840d0366369c0b283bd01fa12be725910a817f00ec04a8a5117ae38ac168913b0566008c11583af017d11d65b48a0916e20b4484243d1833e12cc2fd8ff10ed21d9c6638c37196a06d41728d3300a2133404389430fa6299c5ea8b6f10da14bc01d83b31c5640c21bdc44b0d3d095e1fa86a081bf167406f424185a20ecc7e841c5816602ac028811b099a162403d84b3012a29845e989430bf63edc5f587670a92331c61b8cb5036a0b942318b6d007638ac2068bed036645cc0b282b91d75046e03d8bf3016602ac2fd811b16ee2fcc2fd803b15060254715807317f60a7c0e2840d18021bdc0d9834d0c0a442c753891c838b0a7c01d86050ba20dec3fa812904e101ce5f985fb14fa2a04028808708b232745a182eb061e205c03990f90d8e3f742cf85a1048208d432987d30ec2006208dc4eb0f8902ce03d80b30236071412b8bc5029e)) (q (ReplayFast.packedGroup 6 0x4042558a1d1f4e0b3427bc5a5174a09460d385008203121c0158100842b019c0ec81f8833f0744055410f821e0944165819e83df1524120419f80e6043c057819f042a07ba23bc5d11cc2447c2e985a50b020e9e292868d198907be019808f0d72331c76781e9186e06d465a82e50d761da4051809709960e9c0728b950a9218147db85fb03de210412081b2874f181414f8033011e1b046a384f6833f043c03980af042a067a0a0c301000a11547bb869f0ab215546b0868d0c6a18cc7b6814119d9067e23780ab1c4a014422c8a3f0066023c35e86d5010a1ae419d86c11a8e067c81490fb02ed094624383a6821f11dc12885f9021d09462438250821f012c243810e89cf09e48854477815e139c039847709963f6c03944e780e602bc10a8875170d11de23780ab060200140e88e25042a2e1a1e3c34d031e000a1d3c2cb006644b2128c0331f61040602584b31f4e141c2d585a50bd638646d5816d0a4d0376080807080e7025c237807301ba01ec5f58251074e2dba1ddc2790b9d0e9e017804b090e40d43b3876b0e961ad442b907884a3025c1288a6700ea051c3fb803b074d094604b8beb1c1a2dbc04b8a6700ea3e9c2ce85ab0b4a43fc70c825109fd037603983bb01ba0f1c647888517450f1e03983bb01ba0f1a21bc1911e5e11dc3e443c78fde08542438bb281bb0eec03980dd191e17ec259845908de0f1c1e4c77501550f1e2fd8d63033643ec626812fa12a43ba06ec3bb00e6037423780ab0066021403a84b308b20b2c72482150bf6359436086b90d7a1aec3918b3516622cdc32a8d470daa14bc87b859f0b4204bc0c18761033e04340218051026235bc61982a1051e3bcc07e40dd877601cc3fb808508b20b2c72482150d821ae435e8c33166a2cc46a386d500a203721ddc0731c1a0eec5d1853d1b5605b42fd87c8877711bc1dd80ab1f4e16741658938877701cc04b855c81bb03740cfcf4921ee43e432a859f0b4204bc3b08e2881bb03740c790fb033504be273860c816705240a08e1280e701cc0cf80b31d620af48b640b3825e02ca1d3c52d218e142c1d384410d1e075c34f869b04ba348469d8e710b8e151c33e83bb018a44da1d3c03b1c56051c33f8e1706da114c1d08d6f05fe0d74011881e825f0af42598eb10d82351c87b859d1a8213ec69d84970b42167c87c84590d7202147a486550bfe1f04871821500761aec3b488e5198e164c35e86d51aa211bc09780ab057a00cc04281830ec238a408680431aa504be8718d2515562ab40a386550a5e00cc863900f0ec2385c33f83c70226114c1a383a0825b0f241d340b3857a12cc2ff8eb10d761da447286b9198e164c36086bd0daa1f046a3812d010a025c265845908de08547a490f721f2438c51d8b870caa167c2d085c3015603b40c180b30ec20f0482084e70a6e38a40978043086d170e0f485a10b3e02147a486551476290451e90e30b160d2c3cc8b950a6e1dca0cfc19f00e516f62c4818b20e5067e23782c5033e0c940558fa70b3a24e2192cfa7205e16740bb90ce83f338345be419f8ac20b142ff84b308b211bc0cf81f90156412c5d5805300760b142ff904b010a060c0188d49219e41cc36086b90d7a1aec2ce8d511e921b546a08d530a5e13ec07e8ed103be31520fcc19f0fee1584162887b1755067e0ac82c510f630aa0acc2c50bfe021425980510b260bac6c486c70d9a3f7443786bb1a661f4c6a88f47012243e432c8313201618a40fc407380e605647068325012e281c0cf407380e60564237807b012e0c942de87f716ed16f615f83250c0211bc03d8097096611643fb8a07141200d409e87130ed21ef4472834b16d2022429a909502f603cc3b28f8d1e2a1ebc36886ed0ab604ac089810d22d21f1c18a434b899207542a489f90d2a409c80785150d121a3470985ed1c9605242d985d51ed904f669981031bee2da487d8b7080e70564237807b012e16f409e8073179d04f625982bf064a11bc03d81e9012e11640a385c3148e290c296852b09f6142c28780350c7a2f047b380890a6a42540bd8d6d0eca1d6c78a86d10b3e1684376875f0ce2044c086812b0f2a0d2c08c86dd027918f60f490fb039e0b8c5e4835d069a252c4dc88d9072618fc08c86aa8bcb040c4788bc121f62f222e1c4b3057e180422c808700a22d0c3638cc71a661d9c2f0839511c9137626e8cc48b7b0c9415f8601012e2d9c5028b7700a20bac1878fdd111243e43448b710cde35da0acc09708de01ec2de8bf31c1a40bc0ac45bd812e17fc237807b0b7a2f143fb8b6d090e012c3e287670ed61d2c35a8f870a1e00b442980708b7b17fc04b84b308b2164c3638d331bee040c5f690fb17a50f1e0b68177039e0f1a2aec0750956141c23380291f4e16942d5859d0bd638646d5816d034e023464486c11a8e35e42ae45618966121c01587a48abf1a0c194455d8a0e12ac2f58e191b5615b40d3866f05c626ec2f24159812e2db45e9848702b10fbe8ad816a878f363c7e58e17018909d624c85451c9634ea135c2e307de095a0b9c589107d025e73e80968203040400c40979b2e022c237811b1962022c237811b09d611bc045811b04ea32dc01f8097019e33e415c8eaf0c720d742ce84ad09661fdc2ae81470f021ccc0b99103008609ac02a827905420d340cd8c39169a) (ReplayFast.packedGroup 6 0x3e7a04bc0c501c200a4711809702f2056472b8bb282f300a472b8178834323bc35c4179805201042d784690936025c0708f2f0d821ae46a38cc7196a0b946878fc70572209c04b80e11a9a3cba0a0c1f71989025e01480c51c4605045c38e5701c200a40628e23006217ec5208a3d008216bc234849b0932125c2c28097096611bc5d982c51f361b046a887c102f206840d441798156060c0bc41a983aa403c1a590270166384c0d88453042d0686113909b1ad23f1c0b48289024e409a0bccbb3148228f426580ab01da33540b48bb903663ebc2148279107240446cd4169a136106c7e341418052395c01480410b5e11a424c80c501c212cc22c846f1e5e1ae40a08b7f0bf642546b1877502f22e320a0c14101c1059616682c50335054e0a99034814f0384015804b090e0214014822f0966116435c86bd0d76331c3a5833b0d6a1da465a84731af6135418480a682a703846c2802b0096121c0428029045e12cc22c87670ed6331c3a5833b0d6a11cc181412f85ca3f6207ec5af18fd03160148e57005200e407080fd018a0a642d7818f1ad2066a062c0fd02da0384014846f058a388c2d78d3b093206440bb818f0306352405586b9208a331c14c814719fa03141318ddf02ca05a40da83e7186e30e207ec0fd005216bc14c80e10966051c67e8ddf0572054c04840fd81fa028c01485af1a8213ec14c803901c2025c26580e9025e332c83786bd1efa04c436a8347000503f601485af1c46068407084b301fa41146198f2f02a7054c35c40fd805216bc14c8e23034200e407084b308de02ac09786bd0d761b540188d4109f634ec24c85d30bf21dd4619805301fa35bc0ef81311da231720d0c02901c212cc16280910d72331c3a581a100a230dc0da82990b5e34ec24b84991d8d06860d084b301c20b1404886b9005216bc0a9c2990e96051c67e804302a5068625980e1005216bc6a084fb0532388c16280910d761da47a386bd0daa1b046a88601012e11bc0558589006206a40d080531efa405460a41a18b5e0a6401c81a0835302ac26585af1a76126424b82991bae212c01c81a901d2404c34781e10b0506a614c803900a606866a98ef90b9e43240c0c2710b7d05e60cd82530155054e762852a828300c41628358827b18041628684825f3ab4048411f853200e40a38cfd1e9a015c22283530f09046e1608832820319ec2b640e1820203840f4846f0235043e29a818081c3043c070408399b6008c0a98082821f395c01440e188de02ac08080e1021e121c04b85fb005212cc02085af08d2125c24c811f053206a46eb812f17f62f1c028814719fa098c6ef82b90b9e14ac80785b30a1e38e423c83530e9a066c6998210825f00a40708097021e121c2fd811f053216bc0978bcf0b260bac38486cc825f00a4070810f090e17ec08f82990b5e01042598459025e021c2c986c7198e34cc3b38f47072a3ab487c412f805216bc14c8097096611640a38cfd0086173c29585b30a1e11e42f2874c823f025c259845916ce2ddc5b78593027a1b1a087c0e1012e40d43b3874b005216bc08f810f053234ec24d812f0aea2f1a097d0350ece331c3b48d33012e17ec01484590b262f3c32b8df7038a2f0208fc09701c200a411785fb0342190c08f8a630a722f1a08fc4b3012e038402590350ece1d2c796850f005216bc02084590c3a2f3c32b8bc108d2125c79a410f812e2d9c39e8b6e81c30384080ce23005103860148097096611642fd80e1090e41145bb8b6f1dda01042d785030a1611a424b8499093607542c186891412281c113813d0f7a20342f682e50b6637ac850866881c300a48228459012e00a42fd80e1005216bc2fd81a10b6600b41dd8fd481c340d43b48d3316ee2dbc32b8df716d207345b8407b9eae11a2039ccb90b0d00a6070810100e611bc014807b012e335c5e240e1812e04040148a5b14be03842438073060214e2083c0f302f2044a080c0e100e600bc2fd81a11faa16cc13c86050ba10386237802900f601cc04b80e11c4a2db2070c07308de00a403d8cd701c201cc237802900f6025c712810116e211bc014807b00e6025c7128b7716ce0b4487d8b690a6a021c04b8e2514120c04002845902b61b3c65a82e50c0a443c2ac828d1e06431c6594101812e0f047128a090c0a0502070c073060211bc014807b000a025c71280e114120f042558fa70a0e40bc2d585a508ce0d341ae8e19003a007c2b68ecb0b2e1b943328107056e17ec18b831910f9038618080051c4a28245b884ab04a23e9a014c0e11d6a01cc08780e10052040425984d317560a7c02881e9012a12cc01881831a963b3435c81b50e96181423b4101805212cc2698c2b03b22eaa014c1e9012a025c259810100a214f425581e91c1a3e9c2838a1d0b4a119c771856f003a00a40c18ecb22ee3b342cb81ab036a3bea080c4cb1fb607e2070c10f042a01cc180800508de02ac0708101090e01cc08f802b090e0c0458a8b190669038607084591c4a2eac7128325059a2e9487d812f17150c9601890f081c33e9c192859d031e0b3486740db853e00ec06d80e0864b12ac7068fa7143a13da128c5a504a108560398301000a11bc055810f1c4a0c9410a850103a20b340158085096611646158c2521f624ac60545018056012c439432583a22df210ac325042a))) (q (q (ReplayFast.packedGroup 6 0x17e46b14145898a327a02bc03b0002015c02cc0590b8a171c6b584971a75015e00082171c1a17e402b825109aa00a45fe8a6d028a2f2c1eb892684a301e46018bcd180e11dc2c94217819e32dc2e3873280af00042fc849100d616a40148057186a2cf459c857480af051c2ca852b00523834162803b03d2019c20c829919fa16bc12880570b9e16fc6b0869b0af6085c0b680910d0a1aec24587690eaa135c3cc84370b15106601d8437083116a6162808b000217e42488e0d028e01e42d4829919fa16bc021821101221ae43a58d630a563b1465745a99c1a01e400085f90246358c61f8b6316be14e20bcc03102f110660148418896712cc7aa454b869a063c085453b96122c1429c8c26809b3e6c35c8cc70d821f046a88b57009910d61628539011d106661e8029062e32620a2c2c3058a2ff202ac78100aa033c399828f028e00dc2ca854a82830b046f98090824700c4758808d0322326a000c4190282048c0b680cf1eb621dc71880010fee051c2ca8145000a2a1c555853b152d10660008141019e33e415c81470e6631842ca8279008605140028601040d0ca60148c3c809f013c5a1431785d617fc7588cf50d7209e4663807f00862d0a0a0c141000200a418b8e9117ed0c5e0148067028e3a440188e0d194a3cbc35c8cc30bf63d840cd856f089a10d462c414180020c5c74880290fee29bc53981470076050424b84990936403c19482b905860afc5fe8bef044e0a5420c8f4c86533a4401487f709aa2f2c536830f0e6a249c337832917f905060148bcb14da29cc300846908ce167440b82b905860afc5fe814117dd0c5e18b8000809b2d6c0264317805218043fb8067028e3a447068317187a10dc7978c350d7215bc2268cc3182210d684a812b100e1f1c40d43179c1a3a44014831716ae2d6c2ba4317896e3a44162860100ce10dc01881911e5e3f0c36086b90d7a1afc6a38d510f82330c36a878f0b0e41a41c28cc700520c5c2b78ac500990e1629a80f3025639442b2810d022610d41c2872f0dbe198a2c3c4fb0ab638d46a04317858a00a459c83171e8915d672985398d8214e435c429785320b8a008c4b71d9900060008011165e01d40a2c0cf0289004600080cf19f20ae45a288771c621fdc75e81470e66165465b82790b3a05145a88aa515962c3c22c84bb006a2d8429a80108383143c0798535006212f40428f2f0d721af435f8cc71cd61c8c3ae86d50f1e07040df845d001e044c086856519c60e14315867105da0a5a2b7c1cf028e43422afc21121f6143221ec1cf033208621ddc6b9198e1b043e08d51169e2d4c0264001887a00047068ca6800310f40008e0d180d000621e87f70ade00042af8c3e800315341dd80008adf1fdc74880790bfa12442b78e0d187d15be2fe82c10ade05b404886c10d7235443e08cc721c6164c5a7804c8adf0bac2fe82c1031e00c40a989111216355c36082a51aa2430c494443d9d221fdc2b78bf9194630c422c843d21f6316c29a905902b510f67488ca30fee30c402884b9028e01e40b2867702a61b0435c8d470e9614ac2f1850f0b3a10f22b7ce910fee15bc87d844d0aea2f34601889117b515d679786c10f82351c35c80851e8a19bc34e8689053630ec3e58c128adf01e474887f70ade0b042b08e7a8adf2f346018d35124d15863608d47124d1576019902a8aab02840cd4111802604422a0cfb71a6e392229fc02917ed0efe2fd907286f300141304145807605141bb8379028e0efa29ccd510f82331c026453780522f2a297ce7f1dde2392293c6c70151140624d841889f3141c25581010c1d04e60d68138828316a40a044f789d62ed2276c2c3102d13560148e0d18090986255826082c706d4667414182c60502243cea50d41005e2fe827f005e005c008ccd30e4a00443d9447791e21b1a0bcc18f02f111ce31f83870c4a0e4c0014445857e0b145f844378c02358a1e7c76f079e1d9a1fac6c5229d0fc61758f3687cf16741eac2bf21250f3e39a8d510f820c5a1ddc59d1dc909867d385071a5216942d581010bd613e430f404d858a17f417584bd0a9a00045a1829b0b261fb480585f104c23eec02684110e410e5602090d686bb12f45ff40259d3a00941434359911622c41e7887c869714546a742758a8e09d20b8c08b02e10cd60ea87b6850f185c1434325898a35c207ec29901f904062a081008633050c86343178bfa0f52184c4b510190c0e043853e845b113c116428985821862143c6111fed098e1c584ec82b7021c0ad4255871e0a1a0bdc17702f5094e0558c8284a3110422981471e9908566518c2f036231da0bdcc0502f62f6202cc0590dc508466f1807883f333e46a2819701d5073613c806e838b2d743138ac6836312dc65287ab18b106a616382bd033505e61a686471012218c35e41598cca3a720a9c03121e9038670b904e81bb13cc784805e818b0fd41f840a79d6604aa04bc0bb19f100a60148e23012e121c06280a702a503160148e57005216bc07080970ac20564025848708de30cc73680dd015617e406289ed1b0a05dc0e6816481bb038404b802b0096121c0148041010a12cc22c8fd30f92135483d82790ed21dac15c82550d6a087c06e40c5805216bc07080970096121c25980c482b3025c24384b301c2012c21b40c58d721af43a586b50b9a) (ReplayFast.packedGroup 6 0x7140758cf9095a00fc04d810f05b2153c0d7410f85260022067c197095a2544154871c8013071425a8009019e00ac06e86bb0ed2043c4568c18821f00ac06e86c10f82153c0b8804508120042067cbc717aa0f2c5f04009896a0714004802b019e051c60c40cf808a00ac0c88ec100e706d40084009896a07145e38be1008a162417c8fb6800f01cc08a80071fc200a45b980070996002402d80aa8013001c0918bb50f46085c5d34007805200240038b8317221f7406a82490bf63edc313876901561e2c1dd810f176900260038029099a092405584cb10f207ac5da4007896a0cb4187802917062e4429a817f0bf6001c1248009174e00cc1658df91aad00260bf85351e5e1ae466380091cee338c1d180ce865b12d4187832d09a602aa196c029023e43ec5da430f80522dca0e6c4490879045603987ad039a0452158c589056228647f285470659071e26b87690f1634cc0d281c6856313146bf83251fca1a341964293895a001418741c7821e017a08ac00505620454265819f01ca131425a8293038e16245bd8b970c0a17ec72486510a36200c35c804311dd071e0e3829385b616bc1498ddf0ca1071e25a83bf1f8617e4262847d05a23c4c79782f30d72331c0e343f3874622021dfc54116f90ac65b380050bf60ac45b48627070b067c5b542b1800a04545b385fb096a43ec5b58ff10ece331c3288ec100863b720b9c2d107660efa08ac19f022a17ec25a811f0eea2e6a08ac54f0dee132c07281b302e62daa003c0850bf612d445a800720e501ce03987ad022909b646081b904a101ce0398115039b001401f84ad098a327c23e8e7080e7045425a800504da0734158802b00e617ec08985bd183501ce0228005022a09b40e682b1005612d42a786f713da3b3435c84b5198e389c17281b5098a3b04328851b08fa006c0118e2b19260adc24c8072856312d41588bc3179217ec8b982c91cae2f12158c4cb01ca17ec02284b505622f8c4118ff105f22f5a158ce570bf612d426286511fca146c23e801b004616cc715838522e63fc415c876f05621f0484c43858bf612d45ef88890f5e181440188ee84db045426581cd01ca00141c2826d178617ec2c4860511510efe71582b484db0efc02284b50bf63fc43b38cc704da338a1dfca5905a21944302844b00c215648214385896a17ec01585bd077e395c1688385182d0efe02284b50bf600ac0c88f2f1d9a1b040da87c11a2d0e16165860510c90be63b38cc71dba3b02136c2e505a23c4a0e6c115038b00140cfc4c50ca2146c23e8063070a075c8794115822a3f8400284cb00b6067a091c44901920bd416882f8822b001409185fb096a07340558ff10ed234cc3c580290492132c08a8bcb034a30d443c8697182104562fd84b5039a02ac7f88767198e1da4699878b005209240228823014a3dc40da82e504da12b401f81a5038a317c59f82d31c5604520e2c0ab0052153c26582df10f207143ce426d97b2152472b824117de22245fe41cd805207346588bca839b00a40e68e5719622fba0e6c04504da32c401780290a9e2ff444481cd0f6509b61688029077629cc22485fb1bca181433e86810d3e1564344826d1fba140c17286e504590eee06a8f5a824717ec25a802b0b7a001409180aa872b395c61341239cae00a4015811302462c2c64881911e5e1afc3c78de50c0a156487d866f0cfa09b462884fb2265048e0158122839b1ad46f2860508aa1a7c32f8d090d0e14b42d58131039a442a136c5250a5a14540a4851d1c9609b21c2c4c50ca2146c720801b1a864192196ccb713823aba18bce2b098a324a187ceaf06071524262847d0fcd094629a84b51f6e22d43b4876708ba116c3c58e770ac6344433986710c11085e0198112838f131417282f11ee2010c23f852108a107060198122828f16240c583be82470b2c878411f8062044e2fd8f60819f0b9449140c38bfa249c17587b90e3237b202bc5fd0ec50156706800180ae015406780c3000214fc5fc400180aa00ec19680c300ae0154067811300b20154067811301861fdc02b80010bf215bc25a802917962fbc0bd802917b203cc29a82eb006a29b415f83cf061e205c26b858706061c443688e970621044e02a80cf018600045f8844500ae300c3fb80cf179a12ec028808708b2301c01d85f90ade2f6c2af85351e2e1d9478a8725006a03cc36887890ab61aa411c81128187030c2d7839500a9030e08f80570246030c0148ca48187048c08f87f700ae0154067856f005230bc5928b2118b2030c0a381c70a5613ec0e04123823e1fdc02b8055191a328c6538c3100660b2c22c819101261b0c2b78c5b0a6a056a08fc05500760cb408f802900aa033c3fb805707820b142b7817b01221ae435e86bf0d7614ec66186d50f1e1da40198123009b013461e41238fee00ec019802900ce051c0e384fb062e30441c288e4823f1fdc02a803b023e0cb402b8216823f015401d800100d6051c2ca8123053233f42d7811f004610e40eb83f31a41048e04287f700aa033c2228123187e15bc73d8c130f961ae2091cd4d0245085e64b8c3b07763ac2067c0cf1eb501563fb805480b300a4602405580aa015e01d805900010156706800100d6015402b819b042e00042fc819b005232946b18bf6842f00040358ca7042e01545fc42178002)) (q (ReplayFast.packedGroup 6 0x1da435c8cc70d82351c0cb8029009a39fc265808b000e0c0407382c500522a7c54d8cd31e8a3edc1fc86290ce2117422d8e73100902d600382c50056023c36087c11a8e022c0cb80290c020c0426580b5045e01042d785851c4611a424c811501da32b43448cd31e8a05c425a85ed0c520b9c0b3411589f6001c162802b011e1b046a88601022a417c0ea8d4f05ca148c7468312822b132400382c50056023c35d87690d7a1b5401484cb04a63edc0b8824905ca02dc09b81df1da2319a05ac08b0992065c0038e670d761da435e86b50d821f046a382c50052180418084cb096a04547a288e50b3a19bc2e5817105ca068407680ab049202d464c80431ff506860ea90b5217e006c011846908d6126c12e85030a161a242f685b30b361724334806b09b905c6300889902e1065e0038e670d821f041628601096a04542ce8173898a194428d8fe5003616cc23491490bd905c616281151cce1b046a38f450c521f046a880290c023cdc188827d02cf0f342db415f8a92128a0a9cedb16850536472800682471a34192411f8bfe360c47240cf8ca23f9402185b316863a2c1f840af858619dc39a407384d219b2010c6410c8617d2004c53d098a35fc2cc4007801200840148baf000e0de45d94021804239f40574021815e388c0578073001200a40108bf7023e322a057c0730012001c01487ad194901ce0398e7d0012001c0398029194a12b40a28b37007e12b40028e7080e701cc0048029015e246c61740af801201cc7118029015e00a400280cf04c2322a067c029000a0e9435c8cc711a20b941bc8b27019d02be48d8bf680e700240038bfb186601cc0148ca518662cdc00280af044e146c7608eed0b4e120c0f08cc50a160bfc14340af805232940918c8e80e72fec0148ca5000a067c62e817118f606dc80d40098012001c039814d1cfa001c0048073029a395c0148b73015e2e9a0a6c029177901ce0048007000a01cc01f8d29148204e601f84ad062d043e166815280e70024003837916ee132c08780310bf612d409c8ba10306352c36087c10ca2345c02180728273070472b8baa821f2e1c02d8e65174100260048fe10012001c0878e7d065200a465880ab118a04dc633817d195632dc75781850b3a13ec6cb814d1931043e0048007000a12b401f810f02710536164834d21ee051e6fd8002827334a45568316821f12b401f8467060632c401f8d29095a043c4628ad7062d043e01f8d29095a2bf418b40598a0e12ac738877b0b2d002600380050012016408781390a0e181427c85250a5a14640a6836d053a1fd209cd02f0a0e12ac23382f50192006c00f81d319be127424f8e4d02be15b2087c4cb0052016c66b8c8480b31eb40044021800a131c24284811e4e3e0c7d385170b561b92004c007000a00240108059021e00a408f8394821f016429b40cf8a0e12ac771810f1f4d01660678058821f16ac233801d003e3b2c6f586650b2d033e2fd853d1b56172c0b687b90d8627b202cc5fb005229cc02284b709563e9c283859d0b563b8c233801d003e3b2c0878596804301640148c3d0bf60114014802b1cae32641d282cb0d7a04546b286b50b3a37e4055813709ce091a004c00700420014004891b019e17ec25a8aad098a0b2c72481150d8216743e0851b0ca23f9400d85b30b7211ac2f68cc50d120962004c91b1cae008400284c50996067c072847d0a36194400d802300c20022091c5fb008a12dc1d286c10d721f046638630801338ac6498499001205cc82e913b1a26079c172881113d9002602284b700121bdc0d98d850ffa0682010c02112362f3a010c4cb000a067c07285fb0ca2008c00d802112362a0c7f2819f0b72051c765846b1c9617040918138828f2fa454184fb198a383c5ee81239d4605cc0d9411f85963afc08ac90f1b09043e33786650bba37ac3a787ae819f395c615400985960b3464a4007800e002408780cf096a288c50f800500522ebc08a8b8d011217ec7c78b990562051a08ac029175e00146da8b99056217ec7db87690f1634cc0d28554819f2dfc0028029175e033c5c685fb0229033e0148baf096a132c0fc82b9019e17ec5cc887922e6066a087c0070012043c01487ad175d043e5b784b5000a2dfc0148baf0bf6047c0cd810f171a0456313819f1731043e87d87751731004672584648013001c0048011021e00a45928b21096a045462c80890bf6048c0558249028f071c0ba826c824700a42648b27000a02f485b411580522c9c01f84ad000a36d405582490bf63edc3b4854903be1e2c69981a5033606740b383b71ce1043e0028029164a2c9c5908bf7005612d40878c5902fe13cc35c811f212a39ac73b819b08ba116c1d181150596322c0208e2b10d1045608f85fb219e359431481138ce208f2087c029096a2fdc01585fb023e16f40cd90fb015500460088009000e153c2658029021e31642fd8d97196e3abc64585130b3a13ec0798571033613ac10a410f80522c9c01f84ad099600140fc82b91ce232dc2ce809b0492424a04dc19704c9004600380090996039c0148bf7005630bc022808716422c94259810f03d2026c62c853502fe13cc00886b9037e331c67182ed023e3d240cd8805089a1ffc1c68d06821f12cc0148bf70056051c055409b805643ec089819a80131eb400380090996) (q (ReplayFast.packedGroup 6 0x35942ce8d510daa122c3148d411aa61d4c27d8787021a19e400a86551e91020e16280070516424c86c8c9880f700a400b8007000207642fd807b096a132c02a80ab016a020c0b2904a816b000400381d90996015400b85fb049202ec2568053007634ec03e85c71151020e265800700aa02ac5fb891517f901ee0148017000201ec2fd84b5000e0764265800700aa0f2203dc001002e020c00380950782132c00381d900aa09240558fc117ee29cc5388bef11ca1da43b386e709c62f64689807a8107005c00080070106025605d88508107001c26581d900aa09240558fc100a62fdc53985ff11ca0afc84987690ede1dc42ce878b0da6354437d8d3b1a82125c24c84fb1b9a2f640f183b31ade04c40c38035021a3a240ff4001802e02d419480b5012a033c01480070996000400b84b501b6020c64c40db9c921ae466380f8819f005c05a80950052001c265800111da301204ac095002e02d405580291956033c602818900522d5c5ad800710320b3486785390b3a213465240cf816a025400b80291956033c65285ff16ae0b0c20f40958052025400b80b5000e2d74265800100ca036a04ac0b5002e0ca400b80b500522d5c5ad8115194a02542ba8c04812b00a45ae8095095a047c64c814583ee0fea08fc02916ae001c15f83f6822b005c0148007022a30146d48875000d04560688f9c8227066489840f999b622cc19840b5816a001c26580170156389400040b5805202d42c4801701f2044c61784ad0052001c6cb8d3b07ce309a089c5fb0b123edc3b48d330f16069425a8931095a17ec01480071b2e34ec2ce909305723514089819d09fe3242089c1b1057e314207cc5fb096a00a405a801701f230bc8268bca81f307a405a84cb01d216247db8767096a005c089858901f2001a089c5891f6e1da435d85fb096a00a4089904b1c920b14645411380522fdc5368bef057e0f3a07cc5af1dda41bc6658d3b0a46010c24b880111dd02d62fd80b5019f23b400340b5802e12d42c484d70ed21aec0148e57016a2f2c7248c26816b395c01484b50b1202d47e18bee816b189c25a858909ae1d9c66387691a6602d401985bc816b00a40f48095000e00ec5398bd911122ff405a82e505e20bcc7af8f71036a010c07c40b580520ecc1688a7303d20254003803b1c560aca057c59d1099023e22f86390c5d005e7488007896a02bc003808f00520b1400b80b5145628bc5c185391a9102d60578113015e023c48d8007058a005c30080cf16f6412c5c340af896a02bc0478029002e1eb405a816d032238fc5de40b5811e001c16290cf0c0202443608d470bc218a435c813d002e00a45178a2b0b962ef41fc867108ba116c3ca8753091502be003808f058a1fc40a6408f811e005c0148b73002e00a40578e7d177902be01480171456001c05a8249022a2e0c05784f6822b28c451690b8816b00a400b84b5145e001c7a380b50ed21d9c5da86e709d602845ce8b9102ea01ea00dc4eb0035023e48d87ad011e005c5bb8115002e1eb40478a070b120e1208ac7ad011e005c5b38007029a1d9c6638152811f023c089c017000e067c0678a0a811f12b42628145012a32dc757847d1cdd01ee25a80890fca09440dc8e6a803703ac4284017811e001c00b84c5003611f47f287ad123612d42dc807b1dda033c5228bcf033e33145e181f7122a2f2203dc08f0036005c3d684b51236001c30080cf148a2f3c5e2819f057e2f0c2c48ff121261dbc2ce87c102e5006e00b891b0036005c0038301007e12b423485ab00f613ac0a286870a363f940cf84830b820dc429582ff089e350c10586a080f700fc00b84ad08d21694262847d08ce02540a28cc480371eb400bc08f000e00a430083010996006c00b8a6d1796039c25a80451cfe14bc17586c71fba1e2c69986e70d12172c60280af04922ff4226869b087a19bc5ec817b0a6a040c728856518c6201200bce7d0036001c01486011b2e01ec65b8eaf0b3a16942d5850309d6005c6558b5709da30f200bc4eb096a001c014860102260afc13f80171ff214d4550809b1821044e0038c27160a02bc648407b800e00a43008301099603ac67c82b9196e167484985df04922d5c1eb8c3c8037023c01484c9022a29cc537801b180a12ac64f80588037023c0038029022a12d45378a7314da29c4264860102ce2fbc15f802f04fe047c0ea8163078243ec5ec8535002e16742cf85a102261c4c3de831105ca42fc0d0801b1c5611ac03d822d0a460312089cd330dce040c2f08e510256116c089416397de0afc1808bfd05c619dc493834d03261ecc3da87b90e0636b438c824507c20c4410f83f2823f12d404780070052180418084cb17ca03b41248ff1023e1dc417286fb02c602da0b3c08f000e00a408a84b514de29cc2648601008216bc0b381d51dda38ac03d84690a3a126412e816917fa23c43de830905ca1a342b481a082cf12d40148a6f14e6001c18084cb17ca03b448a8cd517fa089c40782d52136400a08ace7d0992001c0148601007e12b46cb8cb70b3a04540ea80bd091e42d482f8cf91d4e327c1528e1d1ce201ac1ac8b3a822b001c0148095193e39c45ae8b0b04920f5205ac0070c02244c7a3408f800e0b14015808f0d82351c30080b509563e9c283859d20ce3b8a05ac007016a0b14015808f0d76) (ReplayFast.packedGroup 6 0x49a099c1e9006205ec02283fd000a044c3608d4701e20b340df84bd0d72331c71381550bce063c17682ef0d7a1ad43a5873b124a0d340d386770c9e04cc2f183e30c8a0d8c12c859d086611e4885874304f21d541338d7a837f12ac7d385070b3a16942d585eb1f32178a0d3c5f9059a0f040f48005087a0cb422a86a10d3e19bc6b0865f0bc60f8c66286870c4614b431b891f041e21fa0aac0f1059a24940188f61138a35942ce866f1f4e379421e40f1924a01e407882b9059612f40bd81130d72331c73481b51c4e0b946618031008a0ff4492838502aa071c0d381731fda39420aac17b097a044c35c8cc71c4e0b9473481b5070a00c402283fd000a24940438e5704160d3c0b38535033e122a09dc2591cae0ac2078c92502f612f408986b9198e389c1728e69036a01e40aa82ed0d7a1b5435a874b006201141fe81e9027610c43a1873f0e8a1f6c38687550f3611cc078825905a2098a078c087008a0b940da8385050a07a4078812705a206fc0e3428599860ce419d839509262592131c6430c8a11e413389c881e301140f48087024e098c1b080f100de0a1413688151c850cbe22c8e4282ab0e140bb413b924a01e425e817b02261ae46638e69036a389c17286c300620e1419781a7027605540ad41a7867e0f5a0aac07908aa0b4448381a703ce37940aa83eb137d0cbe4928079097a05ec08986b9198e39a40da8e2705ca00c402283fd000a0e141a981c7066211541688de50c0a0cbc483867d07d6083c6d08f6c86a7249403c81130d861ae4018817b008a0ff400280870a6a056c78b813b02db067c0d2413b88aa0b44409413385963cbc35e86d50d6a1b0439d8191006219dc1a683e3024e03c409983c8824f341c1c4813a822705ec7978925008a00c41fe810f1a920e94046800500f20ae40b68177205e0f5c224832d02ce3f640898041044e42f41788353024d00963058615077a009220ec0f31ca21fec353432780820c9c20f4385876642ec412417b924a00c425b8e2502f60664255850706b20c04146c005214905ee4928031096e38941ac838502f607a41808005097a064425d8171059639ec36086bf1a8e1f043c78de508aa1814337869f0bc61a242ce85a10b3e442c2e4828d0b6617dc172845d09f61194235852d0936007c20e8f02897724940188e57096d121e13c8486896f01541ea44b580b60a4a259c1d900ee071224ec07704a512461308217048e394c35e86d50bfa060c16287cf0b3a00ec01881e71b623b42247c5fd06263fbc2f9448d87d2150c0d6448b9e2e0702244c5af1b35121671280548907342475744819dca01ba23dc4a51c1a038c26d43fb88f60fea23fcaf900a911f60c5877c88ef01e427f82c302e511762b3856504da14cc298866a88a3028c1a843b1876206ca09fc0870a6a06dc09f444f9c72413a226c261057e059a068c19901a2091a104c4a90411111636a8ed0887f19dc42241ed852608b415482f50ae900860c1803105d612f42fe82c51ca60ff40f686bd0016008436a810b066e15d221ec03107ad03f616a80fc887309e410341ed8f7a1f0c3e086bb0e323ccc0f6809082eb05d40c5828a8423082c2ae828a8337164c10887ec82bf13040af4147833613fc33b8193069a051c2f1443785ca06d40f743db9c4e0f6c36382cb0d763c2c0b3441f8b623eca20cced91cd1102603c81b3069a22f47f4891887f3040c3638ee887ef02840f143f184563aa21a5c545069508a6847822887cf2bdc57d843518f50f7650b8a13086a2e621ebc303061210d413043d5831205ec1c2843487a332d412943cf82e639fc0b843cd9e2e43ec29a81e2875b18241d643cb800215cc03c43c98066152a1dfc2cd0125092e017804504fe34f2108c1b703a50446164834d0222092a000c00104210eee000850c876f0004566439580022b221c2c00114650de60008a3486b3000451c433180022b3a196c00116c901e600080788653000453b4317800229d2187c00114f10c260008b62860700045af42ff80022a9a17cc00116190bd60008aee8563000458842a980022bca14ec00116e90a4e0008be6851700045ed428980022bd2143c001155109b6000858c84cf0004244426580021232130c001194d09660008b2c84a30004594424980022cba123c001180d08f60008b60845b000463c42178002321a10ac0011825082e0008c5283d7000456541e7800231a20f1c0011725074e0008c64838f000462d41c580022eea0e0c001192d06e60008c028363000465741a58002328a0d0c00116a906660008bbe832f00045cf418980022ec20bdc001146d05ce0008c8c82e300045d44169800231c20b3c001193505960008bf082c70004587415380022c4a0a6c00117f105060008a7a827b000460f411f800230a208ac001187d03e60008aa481b7000455140cf800230ea05ac001170902ae0008bcc81070004618407b8002015463c4029887e0bcc19540178e2a379a00ac039044e0bec14a8126800f099c37f4001800e3834014807b002e000400a800716ba3f043df4015802e001c00081d900f612d40298ca5180a0b14265800700aa02ac2fd801519560f442148289031232641718141219e00cc11f82e50b3a0f7469d83a3111d005600382c5010a00ec03383c10106352c0c180310f9e1b0435c86bd027a))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc2c9829d1d2206e2026c0d50346112416f809f0432087424d81d707e23c0a000c9250042043c04d8329033e06e4000814d09ea17f4078870b02ca1a2429a80410b5e0a2c02684688003026c01080011cae0592000c09b00420ca40cf84bd028201142a7802f02be073c0bd90fb00f2000433b82c9069a05e40b687b5198e36b467183e105ca0e8c0128da10e3a083c7b6417b839e1524194819f039a153c03c80010cee0b241a681790f6a36b41f083e3074610840b5821b01de04c429441798bc2178c2fc859d1bca442c2e48d61213d05b62a4814106521ebc39b85e10bc60f842fc859d074615640e5911482bf011404d802f00420ca40cf81b9010e116425e828b0a6a1d6c08186c7092a1bac0af849b19c60b9420e415f80420a2c194819f0372116425e8141010e03cc728812b0d4e0e8c0da821f19c60b9415b849f0942175c6a187e70a2a004204dccb11b2e026c0af84f5000a05b20afc1c102c6067a04dc485007e12b4051846f0d32057c0a981730e1639c429a809b0415057e01f84ad014600bc65b84670b3a13ec00d813b80f211dc33b8193069a178c3d986d50e064012087c48506f2067c0e28459097a008414e803f095a0d640438cb10312365c7388171196e0afc2ce87250a6a026c0f140f1808a0bac7ee404d839e0972010c021009a12fc6ec404d8042023c0268067027501d63039054809b01340108075011e03c401883dc80eb01d478f802080eb05e4026810f004203c401885d91c1a18e41f380210bb2140c252805108b203c401880871e5e1ae435e8cc7198632d4172859300ea2b84372841d02be017a0bcc59d004244bc078804d0a9a31da0acc4a509b105561668ce6809b00842528f850099023e2528f84809b013401084a501e2022c05184c11f2604242a484d91afe038c0358f1f011e176209dc02101e2022c22841138fce1762026c183004203c4018808b014601347848f070d72331c0898075157612947c984d920d6038c2fc83271e3e31342ce9076822700c42c98ac1158a10d2026c1130062013456a8c5d15a210d2026c1130062028c767804d1949044e01080f10116028c260847a821f44bc01040df81de363c2a483ee81531a3c70b40659d22078a014c3f501be0f1a010c4bd005206442a780f10062022c043810f022606b40108f2f0d721af466386b50daa01941ea81ed008a39fc7478e27026e0ecc0da82e500de15247608b4702d606941e780ef065d0196078808b1e5e1ae4663854f035a12f40c880651cae007c17283db015232d40da8ec10389007e1d982d1060200140f7915f055e06d424d85d7003e39a41ac8e7080cb065c74784371c4d0086089810f005203c4010806502760a24093413b897a06440188d4b0d72331c0aa8ecd0276338a0aac6bd0daa1b046a386c3053e01940c880310086002c0078d6f02b604c408684fb0aae35047ba859d0bc60b2c0a98126827706d42a780f1011606b417281ee8267127c24d8e710cce160a010c03b00ce00a42a780f10116044c0d6810f078207b479786b9198e0ecc0108005049238ac7488275034a32d461b82e5208d008679786b9198e1b046a882eb0bfa1fb416280210f8e0c4a089c10f078200a40c880f10116028c0898067026603a40f68f2f10761ff478386c304ca056c3a8853306ae0eac41b83b3038e0edc1ca85748267019414f81270c0a447a093c2d1007638ac093812f85e6416a093c2d107e20a7c809844f1dee413c221851f0742008c3fa8321103d044e08784bd005206442a780f10062022c05180e51e5e1ff435c86c302b6331c29a81130116028c72b82d1067a0b2c0b48171041604bc1ed4113897a0f5473f8e8f038e0ecc882410f805206442a780f10062022c051807903660b3408786771ec21b0435c86c30bf2351c66385e30b3a044c09380f10062022c05183d501d220cc14b85d2824f06cc72b910b053e01e40728171099e442a089c0790cee12f42a7808b0146019c71380e5108a17a43fe884702b6197c41f8d090aa220f2014c0f10062022c0438113042e12f421e81831a961ae435e8cc70d6a1b5472b8167005201141ed81371d1e0d74172806f036a079c76085490362090422c81b31d56390a014c11301e2085c72b81670596352c36087c10e0e351c0c1830300620c2421a84bd0116066414f80291a8216742ef85e30bf219bc2e885b3024e01e475381b3069a20bc33a891f11e60884387412785a2443c8ba82f68053044c07882171a961b046a38029053e117c8854029847a0cb401d8e2b053e395c0b382cb1a7639c4233859d09f6177c0bc85f900f20b441da802907e20ad4011904e822703c470684ab0a0e3e9c711859d0b4a16ac089835906f2065c0b88e191a960b2c77041138956141c233801d1f4e16ac2d2859d01e2388c0188045022605a40b18153097a060c76681b5036e016477181590415044e255850705960e943608d471dbe178a084c50313d503c6492803102f601141fe8133027607a400281130d82351c07882cd037e05542fc818f097a1ae46638e2705da0bbc1728e690d7e1e3c35e86b50e760424128824902e60f5c0938eed044e19dc1ef850b0a0624d2084c1e9000a0b340df818f0062395c6f282f902ce19bc09385e307be0f8c2ce84810692196c084879f04da4562093cd151c5a) (ReplayFast.packedGroup 6 0x164c7ee86c70d9a1a2469987c120e216cc0308f4f040e108413c869b1c6e173a030c02100ae000402683010032365c22640219fd6006602b8001004229fc54182470982006402b80010042091c0268b7709ea40cc5f940579c1a39f40268021116e0a7427a8e2302c901360268e7d0042015c02688b70299015e02b804d0956141c01081410519015e03a804d800200840268bfb000200840478246809b229c02b804d000200141308001065a018409c81b080c30004169832d03d211bc256803f1a8a33e47388e2b0c2a06bc1f883bd0b7e0acc1908d2680af000402b82611962085a02bc0d90002035c63d404d8002015c02680d9041231ea026c057000a0004130832d009a085a02bc0010042015c0338037000a3fac130832d01a20b7c04e849b025e0a7c80940578142000402b81e701b2317202bc001118a2ecc06c8198809f0b2486d40458002066427a8d9702cd00f6074847f01cd009609b810c8047151c33384a280032494000401984ea129408940018002006200fc4551cb9003e0538106800300040128301000a003c144801f08b204e4129401f801e00942a7801f1052065c016804500be03cc29a84bd010e040c0ad875b0d4e1b1c376821f19c6394416983f2801f003c01f84ad003e0cc40128301000a153c73889090c0a1a341bd81ae803f028403c8677004a23b401e818d060200140788023038a011400f403d814201e40128301000a0a24256803f0a920b4c3ee813904a6395c7388e2b08da05a430a83bd193e0fc41a682c90b7e1d6404d89af0af211c44d8400f807a003c25e88ba807b14d425e83f902b6002c3768efe804b000402b8079004a00f449382bf0f5e1ed46d68777198e19dc061829b05ea0aa40c9834d07c60f842138423202e013c3fc403d804a08bc0008057014600d401e80eb1f5632dc27d859d027500f602b8001045a0924002854f1a0206bc09c8060804b000402b8079097a018c1168025007a015c03c800100c608b4748806181be069201ec05700f20004031867702e608b425e854f014603ac05281c7007a0b5c11385ad013a14040304063924e1ebc0318cc705d6030c74883d080c7249c3d78cc71cfe030c0cb405780ae018c0008e91013e220c129409f80c6027c02b8e91057e02841d4819a80af018c04f800109ea0bac25e819700ae0fda04fc001013e0284105833103d6051204fc06305d612f404f805702d20b8467c409f8a6a028c075870b0209015e04f8056820b12f40528e9104a5029609f809f801e22ea031c0a100c6062403d84bd004b071c29a80f31dfe1bb40ad800f0049018e03380a30035005e6b38dbb0c76346437280171b1901860508c2d1ace36ec0ae863b1a7e346438a882d112e07c4427402381e2041400c82d3013e01e40618005097a152432880630046010c0308fe306fe3b040da80a50d9a1f047f285b30a360c9434485f70bda14ac2c782e50bf20e7419541058c923f940d040f188de037e04f8079018600140c686770032028c0788cb71d5e167427d810503f20b5c06f410580a2007e3ee82d31d5e142c27d8109196e00fc03c84bd1cae041413c831d003e0d6472586e51df9007e2ce802d026e01bc35986b10da61c0466381111cd2054c0da801e820b169472b810900f2042c01681370266043400180ef069a06040a98e4b0dca0ef408282b28267167425e86d90da2351c66385dd19c639a42fc82e5036a447c00f410b8b4a0d6472586e5077a0fc415985bf020b0c842e840f1800a23b465b8eaf021209242ce84fb0a161b941fd80df82e600d409d409f8142006204dc9b50566275418f83c513b1019603281d280af06dc0818526804b22ec0e340198042006474881b900a2000414984bd0a9e22ec145809b0042050474883290076152409981b900a2028c02b8127076621a40a680e902ca17f415f84390049015e18c810900423a440dc814106520a4c03c89ad00ae0ee41de814d1c2e12ba04dc02100323a440dc84bd00020a4c02888bb0516076c0f0803b02820ca4051809b1c2e027c2ed409b8042006474881b900020a4c25e805111760a2c0ed81e102120084748803b02820ca40518e4b1c2e176c34680e90c0a1a7c3fa8e2b077a0c7c8944025882a2a240b583b11b1d007e0128e4a803300840008293030e12f418b830f0a9e021c14e8045005a04dc45d828b01e206e422c801f09f63bb40b28019013601bc13d8281020a06d40de81bb01be1ca408587830db21b442728d47198e1d2c351847919c608c411a8ec8820b12f40438c3708321b1c2a887d2813712f401082930d661ac43698cc70fe639a40da80de803311640168045010e041404d806f0d661f4c00c8557047208dc857409b810e08fc11d82330d461aa43d78cd902b5007e01080a300020a7414980f10372011409b802d01ca061c2a7801f036a30dc36386c90d961b4c35a86f9000601bc0fe834704f2108404d810f02ca092c0a686050665043e02084888137000c149807903660f2c1e9842910660594167814c803f00840518001053a0a4c25e804511760a2c09b802d01ca061c0a083290a9e037c08686d1198e026c67182e5004a395c00f816500f206cc2048d09087d03c60108fe50a36131425e800105260a7402288bb051615240a083290b720e9c2be409fa21603a204dc021029a)) (q (ReplayFast.packedGroup 6 0xb0473d86c11aa200ec03f82e3120d01fe264805303b202ac03f82130142362a055c4c904f20e6c18680af08ad02a600181d902e610a40b3818702c6054c1e081e9015206cc0b288390236000c0588323082902a600183c103d2228c060400f815239f400740a9816a02ac05a800f03d203b405440b59c1a003e0078014815f0b94050400f831a0084014800303b208bc1e081e9001e02ec05381b303b9003e01083c1016a02bc00740b5800607a449680b4818338bc00140b5800606bc717400f805213ec0018053125a3f141a68035051606d400740af8042005457486bd0daa00a427d800300a6318409883c68153383405480ab80b600f2054c29d058e08bc1e0818908520d34171885906aa2172053c3c103520aec0a640a58fa23cfc35e81f30889028e04485350db63b42050c1e5017100060008a84813f000454c409d80020bfa04dc001050d025e00081c2812300040e4408780020852041c001152102060008c1a80fb000409e407b8002047a03ac001182d018e000811480c30004545405780022a5202ac00101f1014600080da809b0004067404580022a3201ec001016900e600080aa806f000404140299eea3eac01c8029000600ec0ec805508ce11ac24b849b0b3a00f40b4817302ca062c16280910d82351c01b403d8006076401d8fc10b3a014c0228141029a0afc01e8cd301721ebc3dc8cc30d8607940da8003028200f40ec814d00aa0a4c02980e1045644a40c3802702c204ac1084045800607640428033008a01ec78486b9000607641248fc10076014c01e80b90ca2077c0d287cb038d01162ce8eb1057a09ba01ec05305fa0bec07040399c1a019c00a403799a605ca014c1432119005e16081648007000401480ab1b2e000408f8001005202ac674803701060afc70681150006334c3d780a1042a022429a8f171d22033a001c001009a000401b808300aa04f403c8429058600e401480ab031a19dc01e80170a5a04c449380030f6a0d1c8534017800200a4055803d006e015409e8079031a00e400b81312046000e0008083124e1ecc36a8003069a36ec08f4017800200dc02a813d00f219dc0c6854f010610a41618039005202ac14380f90a5613c449387b51b5a005c1f1834d023d00f627d8faa8073000401480ab0532047c6748037050e03e47068fab196e045427d85c7006a0c6470b843b027500a601b808b007a00e40408029021e03f48118eec8053000414380f9006e022c01e8039082a0ffc73c80cf010204c40418055027a0b147068115201a1af436a86c10e0e351c35c808505fe036c08f802919a63d1478b80790b3e168433885350a62154c1d783ad110d00e600080f9050e00dc0418055027a383408a82c5201a1b046a88d4704f217f47a283150cde108418c80a90d3500de01c8001008a1b0401b88ed012202aa022c001008a047c01c912500a100e600088ed0156011408f803905220a1c07c82b9059a01e472f82271b860a5482e8e3900ae0dfc1788dc904ee0f942e090e880af000447680ab008a047c113803901f20b3403c8295050e417471c802703ee397c07d85b080a30004022811f1a8e23b405585e30cde00dc3e785f900a21fac3504051800217e46a38045023e0a440ab8001008a047c16d803905220a1c07c8e5f044e370c02881f7052a0bc431d8e3906fe009c07d90e480a30a4472f82cf05e616746e485df082617e48744037800223b40558183006d01160008045009b383408a40458002011403c88ed01560b2c01980370316024c3608d47015e0552022c001050e03e409340378002389409e40258756216a010c00106f202d43d68025031207140cc8021053a02140c880310bfa0b147b08d571cf601e435c8f170a6a154c01b81e301da1d242468860806f00c404285fd058a3d8473d8079079a1ae2012c1d109650086000803f095a02d4264835906f236fa00cc02d0049005600a801900420004619804504c10086000801903b244bc08a40198002066400a8bb3222e2e1a00ac301003217f400a8021007200dc029804d00aa085c6f48247044e009c077818300a21f3c729803105ca167436086bd0d7e34ec23590d71aa21b5437c849709f601e405c810d085206d46a9820080a30c0402a82170072060c3e78cf10b3a09e4231404d8042437401bc001004240cc08a40218bfa0c040108037009a08f4196805502ce091c10b8eb10d821af46a386d519a616740c1805104f20a3c1508cf105ca1c9a028c24700aa085c0c1803b08d613ec69d849700660cb411e805300fe04c40a1814b021a106c2e7849101de02e41388e1a809b17f40108037008b014c26180c700763c7c252905700f900de000811518562f3c75886c11a8e334c2ce8f1e80430084000811501a6138400086030229008601084c30f25008605d8053006e059c4288cb700fa11b42888078803300040108b87033201145bb85fd0031011626180c10952137a010c6030331006600a8e530d82351c7a2866f19a616746a881990c06121c870401580020ae400c8015022a32fc1628bce802b0b1415c8021197e32748418daf0e2e2a0c16180151801008615c82c5012e091a00cc00103322e1c15c82c5057e2ddc6dc8baa8003000445380188003015c0268001008a0062000c057009a00040108e91097a17f417581b100a2) (ReplayFast.packedGroup 6 0x121401e802b0ac20efa008c00700250026003800900260052004c009000a00440038017013600dc00f868d00b1005e45b80108013004445b8007090a00f473386bd0d6a00ac00885071c2a1214003803d00aa0024026804b00de09fc776807a8023001c4928062800f16d400380050fee0de4010816304fe17f4035836906e60c04151884903d607544a38341131a054447d837106860dd400882b70f5a18b42e840118022001c002830100d60084153905f017a09aa008c007000a01ac1a183410042004415a849b09a20afc0b14011800e00843fb836906e6001418082a300d60d0c1a082b5093613441bc816304fe17f44ba4007808200840ea90b50fee13240f4851d19ae00442918f95017a001c00b80230c7e1f7c3ec87e10fc61d5c38d879b0d5a09b44af88cd006a0994036894506d6171c4b180390a12256c027839712a6090c4a682e307820fa4013404f80e60dfa01ac0410022148c0ea800703d213243fb90b50042147466b8017004618fc3f0879b04da23344af87e30d5a1f7c3ab826500da25141b580350073114c18d866c806b07540f4850912b61a7c350868d0d220f041f58027885e10044ab4023899207543fb90b50042010428e8cd70022148c00380171f2a02f40f4896711a609b43cc879f07da1d54356805d1ab614244ae802305460e5c4aa80270d3e1a8434686350ad61a1c1e083eb085e10044ac402783d2171c4b48243129e0b8c06283e912d604b44ac402392c225240368264802f07a41c0801704da1e643ed802311a601741c7838b1ab60a8c4cc402387220e1c795864d07260e3446786211186231c465824f11a9005e466839312cd001e0ea90b50992010400885230a3a07a4003838106be0d8404886f50f3e09b400b84411c25005e00b89ef0726239a00bc38b071a23aa003c00703aa42d426480410022148c7ca80bd0a3a335c01c802103d2013c31f87d70fc21f8c377879b0d5a09b401a802711ce101479084330782008c0538016804f147426481190122025c208840b080a053c4e689f113c604a40568577004d013e00381d5216a132402080110a46147401081e9009e2744032803513dd01964758119080a024437987451e420f043d889df07860f4c4f382a51395013e0ea90b50992010428e805d1ab6013a02ec36d06ee384a027c0410022148c28481e904da1e5c377800703aa42d42648f950a3a013c0488411081610144e789f513ca02b42bb80ff004f0aac156802708c2128a027c0410022148c0f4826d0f3e1ab40ea90b509923e5405e8cd700420d9408c88e903ea10cc1e082c300c9001e0ea90b50992010400885231f2a02f428e8cd700421fdc0f482e5081e42fc02e8d5b000e0d8408c804f0c7e23ac474826d0f3e1ab40fa843307820c14032c2e311c1013e20787e10fc61e6c356826d11ce3c8421983c1060a008e17188de800f103c01186f10dea1bcc3ed870d0f3e1d141368007009e407c12f88eb13de27dc1838254800f1f6c1b58ffd05460e0431f89df13de0cdc003843313f60c2c2e289fc800f190c003404f93420f6446b4023881e0242008c34b03aa42d4264852d009e00442a380231959013e0a4834b03aa42d4264849904ba403c3468f030cda392c13482730b9d010629581d50b021a3c26490b5016500e626480cb20be00e41ad8f0c8073032c0ea90b510be1324258402183aa42d426480210196045c7ca835b201e032c0ea885f1e0500d622084531c2500867768507008200d428d85af00420d1430d806b03021722010c1d5003a097434684c90932403c24d85af1b2e3bb401a852319ae147428d87f700420104278850f216a3db412d90a10cc208a42d985bb0bf21a4c15c837f218a01e4027804b00721d3435d8d331b0a05344938246809f06e46b181b0807312e423c403583aa13242bf8499003900ce0bb83ba803703a400d80e4805f24940074029924a065a00ec5af1c05006e0ec80028027229c0098d9700f5004e4538035114e006c01b8029007a33a4757803909f6007403c867705921f740c9882f0bc6035400987b3006601f200ec8a7005200f475784fb095a026c01f80551ce2006c01b802f02fa007404386d1011214d42a38f170246013201cceaf09f633a401787050e061b5c3d9801d215a01e200ec03f013205f403e903f010d006e01488a7007a09fc01c854f0036007403c401b914e0c04014801a8073229c01ace7d00c500ce36a801880533fac001401d80c6249c3d98ce90e06013a00ac9250071003e007807900fe000c04a807f001e01e400a8003099215240ef8d8100a611d409283b305fa0bec7a8816b003a038200ac07f0052383400a402982ea00cc145807f1d2206e425c8459000614d404480a102ca07640a6802909f6014c01d8035057e3c5c2fe80a30e22354c3c44033806602140ba854f014207a40d68031011a1b0435c86bd0d7e351c36a878f014a0e5403283b704160af478b8cd31e8a14c429985530b3e1684357875104ca24ca052c07f005213ec0544033814201fc01484fb000607640e381730a6a00cc0528d4a8143028403f40a99da23bd40f9885480ff003c03c80210d0612ac309400f80fe003c0b880210956388403f8507004101fe706800f00fe0286206800280ff000c0ec83c103d205cc0b38187085202a405d81b302ca))) (q (q (ReplayFast.packedGroup 6 0x2242558d4b008a246c01340458d7a1b5435a86b9124a003c09b802d08b2012c0378e431c42007a00dc4ab00022494007806703d20064021803f008a36cc1538054803300640098047055a006a027c051009d016e1628292800302fc0004009801204ea02bc009028d015623a800080a70cd40004051882e0002027c0091b15013609080008093335400040478a860002022cd0d0001010e00480ec808302e4000403d815a000201cc00904c100de0048248806b0024116402f8012071a014c00908ad009e00481a4804b00241514023818e0002010c0530001007e0048172803702dc000401983be000200ac0090299004e2648000801714140004009800e023c004808b002e002a006c83f001a2082005c01500010026005801300120002009c6070017004c000800b000e01dc0dc400b8002002c06484b4802f1eb4000401580b61272009cfe1000100360fd88388017398c00040038002001c2a1915b0e91000649280030002002c0318055013645ea005c08f114e001c1a84001803e002c0098001000e00341a88036801b249472b807a801708bc000801100260054015854f002e07a4784818b0d82351c006800b07823d840aa85f90b3a056401b801b22163f24435400d924a0142005c011002600540008017031607a4165800b124a00dc03c801b0896181442e82571071002e00a802b002e3c2435e86b5001609ec0248dc68017005400b81e90596002c1af800d0fae18fc492803700f2006c1688866801b005400b802b1e12002c203840308420b2c3608d470f821ea40068043009600842fc8e3d0bc616dc2fb81590f99003600a802b002e3c24361800b0802101c006840505961b046a380230d7e1be400c85310d5e167c2f18553199d008e33985a10bc500663d480150056005c78486c300161004203800d0806108435c86c10596021478b80190cde1eec010c7c11a8e177c2db85ee803300ac78486bf0f1e1af435a86c11a8e062c1658085040a178c2b281fb0b42167c03786af046a116c27486a6801b19c4299865c801700ac78486bf0df21af435a86c10e0e351c35c818b05960214005800d00de01c4140842d0e861cfc3a087550dfe00840ff811d003219c429982048033021478486b90eaa062c00c82cb010a124c29886a3044608d43ca8673105500861338f170a6614c42a985e30b42370200bc007124a01f2006c00d002e0a041c18244802f2234216400b871604d4374400180260054008802b010a399c16285fd1ac6359436086b90d7a19cc3388d471aa21c1c35a86d50bbe01040008d55200209fc2cf831105d2007c0058245001a35ec037838b002e008c012871f0f2a1d442988018802f399c3608d510bfa400413f86bd0d6a00ac037838b1af60b1418882e91a8e177c2cf87071aca19c433986b91ac6021421780170e8614c43aa80199e2e099a005c02b0016062c012879509fa03d400c401f924a0272005c383085e1d0c39f800b000e0182005c6ff1f1238b2000c5fd0026005416280111cce1b046a385df0d72330c3e08d51005635946b18301000200a40058591005e089c00f802705aa00841728b47055e0e8c01a853502fe259201ac00700bd00862fe900b062600842f7873f1e45007e00a80111cce1b0416285fd1aa201046a385df0d7a1ad43e0802b1aca19c46b183010a9e07a40c580e3003e0b9480583130be200842f7842509721d4434587f90dfe04d4023826700e100be492807a803f007c819807880530054180854f0c82190c04f80830bde001c17280e300c2062c00fcb4705aa44fa005c0130602005400882c50bfa358c73386c10d72330c0008d510082351c2ef86bd005635943618085006a116c2988f1700520c54189828305d2002c07a801f0d46011c01e86fc803f004400980150bfa00ac1628d651cce1af436186c11a8e177c6a880410602358c35c8cc3000200d404285311e2e00a418a828306260ba400582250e62007a005c67300560214005802f01ee083437e402f88b61a9c35287a70b45002e298800b008e01a41b382030ab613ba014c013002a004473386b906020b142fe8d630d82330c0008d510082351c2ef86bd0d6a00ac6b2867300721094017820d005100be16285fd1cce1b046a88d470bbe1f040158d650ce600bc010c7a91a5a0082020c2e704fa0c4201ec72d003d00e62fe8013002a004473382c50d82351c2ef802b1aca19cc00f87790e5d00d60098301002a004416285fd1ac6399c36086b9198600046a385df0056359433886730d5e00be3d085a280530c1c012401f802600542fe8d63004e007c0038074804f001c040402588561bf4011c1351ffd00862fe848f06260c4425c90d2803f17f40098015058a00440158d650ce2358c18082d5000e00542a780e3003e06b423e8832803f053c1d980248003005419c906d008a015c000800705aa0ecc071885a802f00ac6aa900104fe1abc03783110e7e0e2c174842e8023001c0178028801303342704007924a001c00880150012005c03c90fb010e121401e8055033e0134015817f011a1ae429a80851e2d005e0038011002a00240ca8485007a00ac1df86b90d821cec6a382cd0cee0154028809d002e00dc0cf804d1cae01ec1a683e307c210040428f1702aa14cc29a85310b3e16841d64017800e004400a8009032a) (ReplayFast.packedGroup 4 0x347c0058399106220d48518842806b0004001402f800e24942108005003e000410b8015052639ec36087c11a8e1ae404280170bfa3d14129866f1e2e12e434d85350d12017c2f9800305ca008c017401f95e20a2400cc4ad007e00247384011800208f4738400b809a0e7c68f40018002249428384ab020217ac0038af100b1000645b8001001607a473e8022800339f428384ab03d20004771824d0d060062005c0070016129c00f400b802212ac007828915e2002c233402180421fd200cc019035500be00d8054805b0df41b78d1f0b29007e00f8f7a804f008c0078292804b001c0098821009e20e2011c067008500860338024802300ec008401f8046004200dc0210021005602d80048013004c64f4005924a00140038034800b2494002800f00ce07a4004801b124a001401c800f026e00b400e801f006e13ec00a802f011214d476886d1002e3c5c0134015924a0014007806703d200540218002802b24940028039001e04dc65b819d0b3a015a004c925000a00e4007802d002a365c65b8eaf1a8a007c2ce84fb05b2002200ac925000a00e4007806703d2005402180851e161ae400b8003004e1f2c017401b895a006a01bc925000a003c03381e91d5e006e02180030359001673e8925006e00140058925002a006c01780f302de)) (q (ReplayFast.packedGroup 3 0x6e1a0834305ba00f415740158026003c003802c801b0034009c0070006007c1494003801600040038003001e085c0c880310116005404986c11aa2006c35c8cc300a60014009804105ca17f41894017806a06b400e40038002022c0038023000600cc0d6801d107e210c09b8016803b002c41c8049000e009441084471a3d005e000808b000e008c00180330056085c13680dd0f321af43ed86d508e5002e492802f001e07a40058023095a002401f8017003a00b4738836906e601ac010400b802624940178005085201e4428800a801b04dc007400b800200bc492800f000a10a40f48421009200d401981ad001a) (q (ReplayFast.packedGroup 1 0x91c0138187002d0016000800b003201e40098007095a002401f8015002219dc0c280050586120c6c68e7106d20dc4014401990a20b6400d80150031) (ReplayFast.packedGroup 0 0x249400080070006004c007800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31701 : (runProg 6 (evenMask 217) (s31701,get4 s31701 0) p31701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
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
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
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
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h47 h54 h55 h74 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4023 u8 8) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z801 u8 8),Z5907,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z6986,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u54 Z2875 54)⟩,⟨⟨(R Z192 u100 100),(R Z4836 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1003,Z6079,Z1003,Z1003⟩,⟨(R (R Z1814 u97 97) u100 100),Z7438,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u10 Z460 10),Z5087,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1201,Z6358,Z1201,Z1201⟩,(R u108 Z2144 108),Z3489⟩,⟨⟨Z681,(R Z5345 u112 112),Z681,Z681⟩,⟨Z1394,Z6737,Z1394,Z1394⟩,(R (R u111 Z2431 111) u112 112),Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4733 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z833 1),Z5982,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1606,Z7076,Z1606,Z1606⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z298 u69 69),(R (R Z4866 u8 8) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1035 116),Z6136,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1901 101),Z7637,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R u91 Z544 91),Z5125,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1237,Z6457,Z1237,Z1237⟩,(R u111 Z2214 111),Z3574⟩,⟨⟨Z707,(R (R Z5400 u112 112) u124 124),Z707,Z707⟩,⟨(R Z1446 u124 124),Z6787,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u54 Z2559 54),Z3775⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4764 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z899,Z6008,Z899,Z899⟩,⟨(R u128 Z1642 128),Z7293,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z383,Z4917,Z383,Z383⟩,⟨Z1109,Z6257,Z1109,Z1109⟩,(R u111 (R u101 Z1986 101) 111),Z3378⟩,⟨⟨(R u108 Z598 108),Z5196,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6501,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2310 101),Z3615⟩,⟨⟨Z738,(R Z5447 u112 112),Z738,Z738⟩,⟨Z1500,Z6885,Z1500,Z1500⟩,(R u116 Z2674 116),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4806 u8 8) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z6048,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1756 98),Z7345,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u121 Z3136 121)⟩,⟨⟨Z399,(R Z4963 u124 124),Z399,Z399⟩,⟨Z1138,Z6304,Z1138,Z1138⟩,(R (R Z2062 u100 100) u112 112),Z3436⟩,⟨⟨Z656,(R (R Z5274 u100 100) u124 124),Z656,Z656⟩,⟨(R u27 Z1365 27),Z6606,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2351 u38 38),Z3666⟩,⟨⟨(R u111 Z766 111),Z5648,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1525,Z6934,Z1525,Z1525⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4139,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z806,Z5956,Z806,Z806⟩,⟨(R u27 Z1564 27),Z7053,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4844 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1019 116),Z6110,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z7501,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,Z3211⟩,⟨⟨(R u10 Z475 10),(R Z5092 u100 100),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1208,Z6367,Z1208,Z1208⟩,(R u108 Z2155 108),Z3496⟩,⟨⟨Z685,Z5352,Z685,Z685⟩,⟨(R u27 Z1399 27),Z6764,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2450,Z3742⟩⟩,⟨⟨⟨Z35,(R Z4739 u8 8),Z35,Z35⟩,⟨(R u65 Z866 65),Z5988,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,Z7087,Z1620,Z1620⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4885 u8 8) u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1077 85),Z6140,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1935 101),Z7697,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3327⟩,⟨⟨(R u91 Z554 91),Z5134,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1248,Z6461,Z1248,Z1248⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3579⟩,⟨⟨Z717,Z5417,Z717,Z717⟩,⟨Z1470,Z6798,Z1470,Z1470⟩,(R u98 Z2577 98),Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4770 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,Z6032,Z906,Z906⟩,⟨Z1646,Z7299,Z1646,Z1646⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z387,Z4925,Z387,Z387⟩,⟨(R u54 Z1113 54),Z6261,(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R u111 (R u101 Z1999 101) 111),Z3385⟩,⟨⟨(R u108 Z610 108),(R Z5205 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u10 Z1319 10),Z6509,(R u10 Z1319 10),(R u10 Z1319 10)⟩,(R u111 (R u101 Z2317 101) 111),Z3620⟩,⟨⟨(R Z749 u47 47),(R (R Z5470 u100 100) u124 124),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1504,Z6890,Z1504,Z1504⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3835⟩⟩,⟨⟨⟨Z149,(R Z4811 u8 8),Z149,Z149⟩,⟨(R u91 Z967 91),Z6058,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z7371,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,(R u121 Z3144 121)⟩,⟨⟨Z403,(R Z5009 u124 124),Z403,Z403⟩,⟨(R u55 Z1157 55),Z6314,(R u55 Z1157 55),(R u55 Z1157 55)⟩,(R u57 Z2074 57),Z3445⟩,⟨⟨(R Z669 u69 69),(R Z5300 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),Z6715,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2372,Z3690⟩,⟨⟨Z777,Z5703,Z777,Z777⟩,⟨Z1534,Z6940,Z1534,Z1534⟩,(R u55 Z2815 55),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4303 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z817,Z5968,Z817,Z817⟩,⟨(R u27 Z1572 27),Z7059,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4854 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1027,Z6115,Z1027,Z1027⟩,⟨(R u37 Z1881 37),Z7513,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u10 Z483 10),Z5111,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1224 u8 8),Z6371,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2193 u44 44) u47 47),Z3545⟩,⟨⟨(R u10 Z689 10),Z5361,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1403 27),Z6770,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3747⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4752 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z884,Z5996,Z884,Z884⟩,⟨(R Z1630 u64 64),Z7110,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2972⟩,⟨⟨(R Z347 u69 69),(R Z4899 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6234,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z1958,Z3351⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨Z1252,Z6469,Z1252,Z1252⟩,(R u37 Z2281 37),Z3594⟩,⟨⟨(R Z722 u74 74),Z5435,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1476,Z6821,Z1476,Z1476⟩,(R u98 Z2587 98),Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4784 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,Z6040,Z930,Z930⟩,⟨(R u128 Z1650 128),Z7311,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z391,Z4933,Z391,Z391⟩,⟨(R u85 Z1123 85),Z6269,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R Z2032 u38 38),Z3412⟩,⟨⟨Z621,Z5235,Z621,Z621⟩,⟨Z1329,Z6570,Z1329,Z1329⟩,Z2330,Z3652⟩,⟨⟨Z755,(R (R Z5569 u112 112) u124 124),Z755,Z755⟩,⟨Z1510,Z6917,Z1510,Z1510⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3841⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4816 u8 8) u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z977 91),Z6067,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,Z7403,Z1773,Z1773⟩,(R u54 Z3166 54)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z5062,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1175 85),Z6318,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u121 Z2093 121),Z3463⟩,⟨⟨Z673,Z5316,Z673,Z673⟩,⟨(R u91 Z1383 91),Z6720,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2378 u112 112),Z3696⟩,⟨⟨Z783,(R Z5737 u112 112),Z783,Z783⟩,⟨Z1541,Z6951,Z1541,Z1541⟩,(R u55 (R Z2829 u53 53) 55),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u112 112),Z5972,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u91 Z1590 91),Z7070,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z294 u69 69),(R Z4858 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1031 116),Z6127,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1891 101),Z7533,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u27 Z518 27),Z5118,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1231,Z6379,Z1231,Z1231⟩,(R u108 Z2200 108),Z3551⟩,⟨⟨Z700,(R Z5370 u124 124),Z700,Z700⟩,⟨(R u91 Z1423 91),Z6781,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2519 121),Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4757 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z892,Z6000,Z892,Z892⟩,⟨Z1635,Z7122,Z1635,Z1635⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z352 u69 69),Z4908,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1095,Z6246,Z1095,Z1095⟩,(R u55 (R u37 Z1970 37) 55),Z3372⟩,⟨⟨(R u10 Z577 10),(R Z5174 u112 112),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6497,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2296 37),Z3602⟩,⟨⟨Z727,(R Z5440 u124 124),Z727,Z727⟩,⟨(R u85 Z1487 85),Z6833,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2623 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4800 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z6044,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7334,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z395,Z4953,Z395,Z395⟩,⟨(R u85 Z1129 85),Z6293,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R Z2058 u100 100) u112 112),Z3418⟩,⟨⟨Z640,(R Z5255 u124 124),Z640,Z640⟩,⟨(R Z1356 u74 74),Z6578,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2339,Z3660⟩,⟨⟨Z761,Z5603,Z761,Z761⟩,⟨Z1516,Z6923,Z1516,Z1516⟩,(R u54 Z2764 54),Z3859⟩⟩,⟨⟨⟨Z188,(R (R Z4828 u8 8) u100 100),Z188,Z188⟩,⟨Z989,Z6071,Z989,Z989⟩,⟨Z1791,Z7426,Z1791,Z1791⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z5081 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,Z6326,Z1182,Z1182⟩,(R Z2112 u97 97),Z3472⟩,⟨⟨(R u10 Z677 10),Z5325,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1388 91),Z6732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u111 Z2426 111),Z3710⟩,⟨⟨Z793,(R (R Z5783 u100 100) u124 124),Z793,Z793⟩,⟨Z1548,Z6974,Z1548,Z1548⟩,Z2859,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4035 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z803 u8 8),Z5923,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),Z7001,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z193 u100 100),(R Z4838 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1006,Z6080,Z1006,Z1006⟩,⟨(R (R Z1815 u97 97) u100 100),Z7453,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u10 Z463 10),Z5089,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1202,Z6360,Z1202,Z1202⟩,(R u108 (R u98 Z2145 98) 108),Z3491⟩,⟨⟨(R u10 Z682 10),(R Z5349 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1395 27),Z6739,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R u111 Z2432 111) u112 112),Z3724⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4734 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z840 1),Z5983,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1608,Z7083,Z1608,Z1608⟩,(R u57 Z2948 57)⟩,⟨⟨Z300,(R (R Z4876 u8 8) u112 112),Z300,Z300⟩,⟨Z1036,Z6137,Z1036,Z1036⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7652,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z3317⟩,⟨⟨(R u91 Z546 91),Z5126,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z6458,Z1238,Z1238⟩,(R u108 Z2253 108),Z3575⟩,⟨⟨Z711,(R Z5401 u112 112),Z711,Z711⟩,⟨Z1447,Z6794,Z1447,Z1447⟩,(R (R Z2565 u34 34) u52 52),Z3776⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u8 8) u124 124),Z88,Z88⟩,⟨Z901,Z6029,Z901,Z901⟩,⟨Z1643,Z7295,Z1643,Z1643⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z384,Z4921,Z384,Z384⟩,⟨(R u54 Z1110 54),Z6258,(R u54 Z1110 54),(R u54 Z1110 54)⟩,(R u101 Z1988 101),Z3380⟩,⟨⟨(R u108 Z600 108),Z5197,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6502,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2311 101),Z3616⟩,⟨⟨(R Z746 u47 47),Z5452,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1501,Z6886,Z1501,Z1501⟩,(R u116 Z2677 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4807 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z947 27),Z6053,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u98 Z1758 98),Z7347,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u121 Z3137 121)⟩,⟨⟨Z400,Z4979,Z400,Z400⟩,⟨(R Z1147 u118 118),Z6305,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R Z2063 u100 100) u112 112),Z3437⟩,⟨⟨(R Z665 u69 69),(R Z5292 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1366 27),Z6607,(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R Z2353 u38 38),Z3668⟩,⟨⟨(R u111 Z768 111),(R Z5656 u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1526,Z6935,Z1526,Z1526⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4175,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,Z5958,Z809,Z809⟩,⟨(R u27 Z1565 27),Z7054,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2931 121)⟩,⟨⟨Z247,(R Z4845 u8 8),Z247,Z247⟩,⟨Z1021,Z6111,Z1021,Z1021⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z7503,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u10 Z480 10),Z5098,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1210,Z6368,Z1210,Z1210⟩,(R u108 (R u98 Z2157 98) 108),Z3508⟩,⟨⟨Z686,(R Z5356 u112 112),Z686,Z686⟩,⟨(R u27 Z1400 27),Z6765,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3743⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4744 u8 8) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5993,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1623,Z7089,Z1623,Z1623⟩,(R u57 Z2953 57)⟩,⟨⟨Z331,(R (R (R Z4886 u8 8) u112 112) u124 124),Z331,Z331⟩,⟨(R u85 Z1079 85),Z6146,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7699,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z3337⟩,⟨⟨(R u91 Z555 91),Z5136,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,Z6462,Z1249,Z1249⟩,(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),Z3589⟩,⟨⟨(R Z718 u74 74),Z5431,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1472 u21 21),Z6800,(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u116 (R u98 Z2581 98) 116),Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4771 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,Z6037,Z908,Z908⟩,⟨(R u128 Z1647 128),Z7301,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z388,Z4926,Z388,Z388⟩,⟨(R u54 Z1114 54),Z6262,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2011,Z3386⟩,⟨⟨(R u108 Z611 108),Z5209,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u10 Z1321 10),Z6510,(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u101 Z2320 101),Z3642⟩,⟨⟨Z751,(R (R Z5491 u112 112) u124 124),Z751,Z751⟩,⟨Z1505,Z6892,Z1505,Z1505⟩,(R (R u116 Z2695 116) u124 124),Z3837⟩⟩,⟨⟨⟨Z151,(R Z4813 u8 8),Z151,Z151⟩,⟨(R u91 Z970 91),Z6060,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7399,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 Z3150 121)⟩,⟨⟨Z404,(R (R Z5039 u112 112) u124 124),Z404,Z404⟩,⟨(R u55 Z1158 55),Z6315,(R u55 Z1158 55),(R u55 Z1158 55)⟩,(R u57 Z2076 57),Z3446⟩,⟨⟨(R Z670 u69 69),(R Z5310 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),Z6716,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2374,Z3691⟩,⟨⟨Z778,(R Z5713 u100 100),Z778,Z778⟩,⟨Z1536,Z6947,Z1536,Z1536⟩,(R u55 Z2824 55),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z820,Z5969,Z820,Z820⟩,⟨(R u91 Z1580 91),Z7060,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z272 u38 38),(R Z4855 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1028 116),Z6122,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1882 37),Z7514,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u10 Z484 10),Z5115,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1225 u8 8),Z6372,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2195 u44 44) u47 47),Z3546⟩,⟨⟨(R u10 Z690 10),Z5362,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1404 27),Z6771,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2497 57),Z3749⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4753 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,Z5997,Z885,Z885⟩,⟨(R Z1631 u64 64),Z7112,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z348 u69 69),(R (R Z4901 u8 8) u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6235,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z1959 37),Z3352⟩,⟨⟨(R u10 Z567 10),(R (R Z5150 u100 100) u112 112),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1253,Z6470,Z1253,Z1253⟩,(R u37 Z2284 37),Z3595⟩,⟨⟨(R Z723 u74 74),(R Z5436 u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u85 Z1481 85),Z6823,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2594,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4788 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z6041,Z931,Z931⟩,⟨(R u128 Z1651 128),Z7312,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z3106 57)⟩,⟨⟨Z392,(R Z4934 u124 124),Z392,Z392⟩,⟨(R u85 Z1124 85),Z6270,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2033 u8 8) u38 38),Z3413⟩,⟨⟨Z631,(R Z5240 u112 112),Z631,Z631⟩,⟨Z1344,Z6571,Z1344,Z1344⟩,Z2332,Z3653⟩,⟨⟨Z758,(R Z5591 u112 112),Z758,Z758⟩,⟨Z1511,Z6918,Z1511,Z1511⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3845⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4823 u8 8) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),Z6068,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z7405,Z1786,Z1786⟩,(R u54 Z3175 54)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5075,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1176 85),Z6319,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u121 Z2096 121),Z3465⟩,⟨⟨Z674,(R Z5320 u112 112),Z674,Z674⟩,⟨(R u91 Z1384 91),Z6722,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2379 u112 112),Z3697⟩,⟨⟨Z784,Z5748,Z784,Z784⟩,⟨Z1543,Z6953,Z1543,Z1543⟩,(R u55 (R Z2830 u53 53) 55),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4539,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z828 u112 112),Z5974,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u91 Z1591 91),Z7071,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z295 u69 69),(R (R Z4859 u8 8) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,Z6133,Z1032,Z1032⟩,⟨(R u101 Z1892 101),Z7540,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u27 Z522 27),(R Z5120 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1232,Z6380,Z1232,Z1232⟩,(R u111 (R u108 Z2201 108) 111),Z3564⟩,⟨⟨Z701,Z5371,Z701,Z701⟩,⟨(R u91 Z1425 91),Z6782,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2537 u97 97),Z3762⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4758 u8 8) u100 100),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z894,Z6005,Z894,Z894⟩,⟨(R u128 Z1636 128),Z7137,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2981 121)⟩,⟨⟨Z380,Z4909,Z380,Z380⟩,⟨Z1106,Z6248,Z1106,Z1106⟩,(R u37 Z1971 37),Z3373⟩,⟨⟨(R u10 Z579 10),(R (R Z5175 u112 112) u124 124),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6498,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2299 u47 47),Z3603⟩,⟨⟨Z729,Z5441,Z729,Z729⟩,⟨(R u85 Z1488 85),Z6848,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u116 Z2624 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4801 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z935,Z6045,Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7335,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z396,Z4954,Z396,Z396⟩,⟨Z1132,Z6294,Z1132,Z1132⟩,(R (R Z2059 u100 100) u112 112),Z3420⟩,⟨⟨Z643,(R Z5261 u112 112),Z643,Z643⟩,⟨(R Z1357 u74 74),Z6579,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2341,Z3661⟩,⟨⟨(R u111 Z763 111),(R Z5613 u100 100),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1519,Z6924,Z1519,Z1519⟩,(R u54 Z2768 54),Z3860⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4831 u8 8) u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z992,Z6072,Z992,Z992⟩,⟨Z1811,Z7428,Z1811,Z1811⟩,(R u128 Z3187 128)⟩,⟨⟨(R u65 Z447 65),Z5084,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),Z6327,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2117,Z3475⟩,⟨⟨(R u10 Z678 10),Z5326,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1390 91),Z6733,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u111 Z2427 111),Z3713⟩,⟨⟨Z796,(R (R Z5844 u112 112) u124 124),Z796,Z796⟩,⟨Z1549,Z6976,Z1549,Z1549⟩,(R u55 (R u54 Z2862 54) 55),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4039 u8 8) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z5953,Z804,Z804⟩,⟨(R u27 Z1559 27),Z7003,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4839 u8 8) u100 100),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1011 u52 52),Z6105,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1817 u97 97),Z7455,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3203⟩,⟨⟨(R u10 Z469 10),Z5090,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1203,Z6365,Z1203,Z1203⟩,(R u98 Z2148 98),Z3493⟩,⟨⟨(R u10 Z683 10),Z5350,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1397 27),Z6740,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R u111 Z2433 111) u112 112),Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4735 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z852 u21 21),Z5984,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1614,Z7084,Z1614,Z1614⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z322 u8 8),(R Z4879 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1070 85),Z6138,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7654,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,Z3319⟩,⟨⟨(R u91 Z548 91),Z5127,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1239,Z6459,Z1239,Z1239⟩,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z3577⟩,⟨⟨Z712,(R Z5415 u124 124),Z712,Z712⟩,⟨(R Z1468 u21 21),Z6795,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u116 (R u98 Z2570 98) 116),Z3778⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4766 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z904,Z6030,Z904,Z904⟩,⟨Z1644,Z7296,Z1644,Z1644⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z385,Z4922,Z385,Z385⟩,⟨(R u54 Z1111 54),Z6259,(R u54 Z1111 54),(R u54 Z1111 54)⟩,(R u111 (R u101 Z1995 101) 111),Z3382⟩,⟨⟨Z608,(R Z5201 u112 112),Z608,Z608⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6503,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u111 (R u101 Z2313 101) 111),Z3618⟩,⟨⟨(R Z747 u47 47),(R Z5457 u112 112),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1502,Z6887,Z1502,Z1502⟩,(R u116 Z2680 116),Z3830⟩⟩,⟨⟨⟨Z139,(R Z4809 u8 8),Z139,Z139⟩,⟨(R u27 Z951 27),Z6054,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z7362,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R u121 Z3138 121)⟩,⟨⟨Z401,Z4991,Z401,Z401⟩,⟨Z1148,Z6306,Z1148,Z1148⟩,(R u57 Z2067 57),Z3441⟩,⟨⟨(R Z666 u69 69),(R Z5294 u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1372 27),Z6608,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2354 u38 38),Z3670⟩,⟨⟨(R u111 Z770 111),(R Z5660 u124 124),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1527,Z6937,Z1527,Z1527⟩,(R u54 (R Z2779 u38 38) 54),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4269,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,Z5960,Z811,Z811⟩,⟨(R u27 Z1566 27),Z7056,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4847 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1022 116),Z6113,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z7504,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨(R u10 Z481 10),Z5100,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1222 u8 8),Z6369,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u98 Z2160 98),Z3510⟩,⟨⟨Z687,Z5359,Z687,Z687⟩,⟨(R u27 Z1401 27),Z6767,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4749 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5994,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1628 u64 64),Z7107,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 Z2955 57)⟩,⟨⟨Z332,(R (R Z4887 u8 8) u112 112),Z332,Z332⟩,⟨(R u85 Z1083 85),Z6148,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7706,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z3339⟩,⟨⟨(R u91 Z557 91),(R Z5141 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1250,Z6463,Z1250,Z1250⟩,(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),Z3591⟩,⟨⟨(R Z719 u74 74),Z5432,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1473 u21 21),Z6818,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2582 116),Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4772 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z909,Z6038,Z909,Z909⟩,⟨(R u128 Z1648 128),Z7308,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z389,(R Z4930 u112 112),Z389,Z389⟩,⟨(R u54 Z1115 54),Z6263,(R u54 Z1115 54),(R u54 Z1115 54)⟩,Z2016,Z3388⟩,⟨⟨(R Z612 u74 74),(R Z5215 u112 112),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u10 Z1324 10),Z6512,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u101 Z2322 101),Z3644⟩,⟨⟨Z752,(R Z5535 u112 112),Z752,Z752⟩,⟨Z1506,Z6893,Z1506,Z1506⟩,(R u116 (R Z2696 u100 100) 116),Z3839⟩⟩,⟨⟨⟨Z161,(R Z4814 u8 8),Z161,Z161⟩,⟨(R u91 Z971 91),Z6065,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7400,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z3155⟩,⟨⟨Z405,Z5058,Z405,Z405⟩,⟨(R u55 Z1167 55),Z6316,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u57 Z2083 57),Z3449⟩,⟨⟨Z671,Z5314,Z671,Z671⟩,⟨(R u91 Z1380 91),Z6717,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2376 u112 112),Z3692⟩,⟨⟨Z780,(R Z5734 u112 112),Z780,Z780⟩,⟨Z1539,Z6948,Z1539,Z1539⟩,(R u55 (R Z2827 u53 53) 55),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4343 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z825 u112 112),Z5970,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1584 91),Z7062,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2939 121)⟩,⟨⟨Z284,(R (R Z4856 u8 8) u124 124),Z284,Z284⟩,⟨Z1029,Z6125,Z1029,Z1029⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z7516,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u10 Z485 10),Z5116,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1227 u8 8),Z6377,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u111 (R u108 Z2197 108) 111),Z3547⟩,⟨⟨Z691,(R Z5363 u100 100),Z691,Z691⟩,⟨(R u91 Z1421 91),Z6773,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2503 57),Z3756⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4755 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z887,Z5998,Z887,Z887⟩,⟨(R Z1632 u64 64),Z7119,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z349 u69 69),(R Z4903 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6236,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u55 (R u37 Z1961 37) 55),Z3353⟩,⟨⟨Z570,(R Z5153 u100 100),Z570,Z570⟩,⟨Z1254,Z6471,Z1254,Z1254⟩,(R u37 Z2285 37),Z3596⟩,⟨⟨Z724,Z5438,Z724,Z724⟩,⟨(R u85 Z1482 85),Z6830,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u55 Z2606 55),Z3814⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4789 u8 8) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z6042,Z932,Z932⟩,⟨(R u128 Z1652 128),Z7314,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z3111 57)⟩,⟨⟨Z393,Z4935,Z393,Z393⟩,⟨(R u85 Z1126 85),Z6271,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R Z2034 u8 8) u38 38),Z3415⟩,⟨⟨Z634,(R Z5244 u124 124),Z634,Z634⟩,⟨(R Z1354 u74 74),Z6572,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2333,Z3654⟩,⟨⟨(R u111 Z759 111),Z5593,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1512,Z6920,Z1512,Z1512⟩,(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨Z173,(R Z4826 u8 8),Z173,Z173⟩,⟨(R u91 Z982 91),Z6069,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z7423,Z1787,Z1787⟩,(R u54 Z3176 54)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5076,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1177 85),Z6320,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u121 Z2100 121),Z3467⟩,⟨⟨Z675,Z5323,Z675,Z675⟩,⟨(R u91 Z1385 91),Z6723,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2381 u112 112),Z3701⟩,⟨⟨Z787,(R Z5751 u124 124),Z787,Z787⟩,⟨Z1546,Z6971,Z1546,Z1546⟩,(R u55 Z2831 55),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4543 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u112 112),Z5976,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u91 Z1592 91),Z7073,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4861 u8 8) u100 100) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1033 116),Z6134,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1895 101),Z7634,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u27 Z524 27),Z5123,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1233,Z6450,Z1233,Z1233⟩,(R u111 (R u108 Z2203 108) 111),Z3566⟩,⟨⟨Z705,Z5372,Z705,Z705⟩,⟨(R u91 Z1426 91),Z6784,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2541,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4759 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z896,Z6006,Z896,Z896⟩,⟨Z1640,Z7139,Z1640,Z1640⟩,(R u121 Z2982 121)⟩,⟨⟨Z381,Z4912,Z381,Z381⟩,⟨Z1107,Z6250,Z1107,Z1107⟩,(R u55 (R u37 Z1974 37) 55),Z3375⟩,⟨⟨(R Z590 u44 44),Z5188,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6499,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u111 (R u101 Z2304 101) 111),Z3613⟩,⟨⟨Z732,Z5442,Z732,Z732⟩,⟨(R u85 Z1493 85),Z6850,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2630 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4802 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z938 27),Z6046,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7337,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z3129 u53 53)⟩,⟨⟨Z397,Z4955,Z397,Z397⟩,⟨Z1133,Z6295,Z1133,Z1133⟩,(R Z2060 u100 100),Z3433⟩,⟨⟨Z647,(R Z5265 u124 124),Z647,Z647⟩,⟨(R Z1358 u74 74),Z6580,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2345,Z3663⟩,⟨⟨Z764,(R Z5616 u100 100),Z764,Z764⟩,⟨Z1521,Z6926,Z1521,Z1521⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3861⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4834 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z995,Z6077,Z995,Z995⟩,⟨(R (R Z1812 u97 97) u100 100),Z7435,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u65 Z450 65),(R Z5085 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1188 85),Z6328,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u10 Z2124 10),Z3483⟩,⟨⟨Z679,Z5340,Z679,Z679⟩,⟨(R u91 Z1392 91),Z6734,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R u111 Z2429 111) u112 112),Z3719⟩,⟨⟨(R Z798 u8 8),(R (R Z5847 u112 112) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1552,Z6983,Z1552,Z1552⟩,(R u55 (R u54 Z2863 54) 55),(R Z3979 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4107,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z805,Z5954,Z805,Z805⟩,⟨(R u27 Z1560 27),Z7010,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4842 u8 8) u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1014 u52 52),Z6106,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1825,Z7462,Z1825,Z1825⟩,(R Z3209 u118 118)⟩,⟨⟨(R u10 Z471 10),Z5091,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1206,Z6366,Z1206,Z1206⟩,(R u108 (R u98 Z2154 98) 108),Z3495⟩,⟨⟨(R u10 Z684 10),Z5351,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1398 27),Z6742,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u111 Z2434 111),Z3741⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4738 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5986,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1617,Z7086,Z1617,Z1617⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z323 u8 8),(R (R Z4884 u8 8) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1072 85),Z6139,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1933 101),Z7661,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z3321⟩,⟨⟨(R u91 Z550 91),(R Z5131 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1241,Z6460,Z1241,Z1241⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3578⟩,⟨⟨Z713,(R Z5416 u124 124),Z713,Z713⟩,⟨(R Z1469 u21 21),Z6797,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u116 Z2571 116),Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4767 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z905,Z6031,Z905,Z905⟩,⟨(R u128 Z1645 128),Z7298,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z386,Z4924,Z386,Z386⟩,⟨Z1112,Z6260,Z1112,Z1112⟩,(R u101 Z1997 101),Z3384⟩,⟨⟨(R u108 Z609 108),Z5204,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1307,Z6504,Z1307,Z1307⟩,(R u111 (R u101 Z2316 101) 111),Z3619⟩,⟨⟨(R Z748 u47 47),Z5462,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1503,Z6889,Z1503,Z1503⟩,(R u116 Z2686 116),Z3833⟩⟩,⟨⟨⟨Z141,(R (R Z4810 u8 8) u124 124),Z141,Z141⟩,⟨(R u27 Z954 27),Z6056,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z7364,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,(R u121 Z3142 121)⟩,⟨⟨Z402,(R Z5005 u112 112),Z402,Z402⟩,⟨(R u55 Z1155 55),Z6313,(R u55 Z1155 55),(R u55 Z1155 55)⟩,(R u57 Z2070 57),Z3443⟩,⟨⟨(R Z668 u69 69),(R (R Z5295 u112 112) u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1377 27),Z6713,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2355 u38 38),Z3689⟩,⟨⟨Z771,(R (R Z5690 u112 112) u124 124),Z771,Z771⟩,⟨Z1531,Z6938,Z1531,Z1531⟩,(R u55 Z2813 55),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4271,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z5966,Z814,Z814⟩,⟨(R u27 Z1570 27),Z7057,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4852 u8 8) u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z6114,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1879 37),Z7506,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u10 Z482 10),Z5102,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1223,Z6370,Z1223,Z1223⟩,Z2170,Z3512⟩,⟨⟨(R u10 Z688 10),(R Z5360 u124 124),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1402 27),Z6768,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2461 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4751 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5995,Z883,Z883⟩,⟨(R Z1629 u64 64),Z7109,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 Z2956 57)⟩,⟨⟨Z334,(R Z4894 u8 8),Z334,Z334⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6233,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z7770,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3341⟩,⟨⟨Z560,Z5144,Z560,Z560⟩,⟨Z1251,Z6464,Z1251,Z1251⟩,Z2276,Z3593⟩,⟨⟨(R Z720 u74 74),(R Z5433 u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1475 85),Z6820,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u116 (R u98 Z2583 98) 116),Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4782 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,Z6039,Z924,Z924⟩,⟨Z1649,Z7309,Z1649,Z1649⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z390,Z4931,Z390,Z390⟩,⟨(R u85 Z1122 85),Z6264,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2028,Z3390⟩,⟨⟨Z618,(R Z5219 u124 124),Z618,Z618⟩,⟨(R u10 Z1327 10),Z6569,(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2329,Z3645⟩,⟨⟨(R u111 Z754 111),(R Z5539 u124 124),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1507,Z6895,Z1507,Z1507⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3840⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4815 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z973 91),Z6066,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z7402,Z1765,Z1765⟩,Z3158⟩,⟨⟨Z406,Z5060,Z406,Z406⟩,⟨(R u55 Z1168 55),Z6317,(R u55 Z1168 55),(R u55 Z1168 55)⟩,Z2086,Z3460⟩,⟨⟨(R u10 Z672 10),Z5315,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1382 91),Z6719,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2377 u112 112),Z3694⟩,⟨⟨Z781,(R (R Z5735 u112 112) u124 124),Z781,Z781⟩,⟨Z1540,Z6950,Z1540,Z1540⟩,(R u55 (R Z2828 u53 53) 55),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4363,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z826 u112 112),Z5971,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1585 91),Z7068,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2940 121)⟩,⟨⟨Z287,(R Z4857 u8 8),Z287,Z287⟩,⟨(R u116 Z1030 116),Z6126,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1889 101),Z7531,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u27 Z515 27),(R Z5117 u100 100),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1230,Z6378,Z1230,Z1230⟩,(R u108 Z2198 108),Z3550⟩,⟨⟨Z699,(R Z5366 u112 112),Z699,Z699⟩,⟨(R u91 Z1422 91),Z6779,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4756 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z888,Z5999,Z888,Z888⟩,⟨Z1634,Z7120,Z1634,Z1634⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z350 u69 69),Z4904,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6238,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u37 Z1962 37),Z3359⟩,⟨⟨(R u10 Z576 10),Z5161,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6472,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2294 37),Z3598⟩,⟨⟨Z726,Z5439,Z726,Z726⟩,⟨Z1483,Z6831,Z1483,Z1483⟩,(R Z2618 u52 52),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4792 u8 8) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,Z6043,Z933,Z933⟩,⟨Z1653,Z7332,Z1653,Z1653⟩,(R u57 Z3112 57)⟩,⟨⟨Z394,(R Z4945 u112 112),Z394,Z394⟩,⟨(R u85 Z1127 85),Z6272,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R (R Z2035 u8 8) u38 38),Z3417⟩,⟨⟨Z639,(R Z5251 u112 112),Z639,Z639⟩,⟨Z1355,Z6577,Z1355,Z1355⟩,Z2335,Z3656⟩,⟨⟨(R u111 Z760 111),(R Z5601 u112 112),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1513,Z6921,Z1513,Z1513⟩,(R u101 (R u85 Z2746 85) 101),Z3858⟩⟩,⟨⟨⟨Z184,(R Z4827 u8 8),Z184,Z184⟩,⟨Z985,Z6070,Z985,Z985⟩,⟨Z1788,Z7425,Z1788,Z1788⟩,(R u54 Z3178 54)⟩,⟨⟨(R u1 Z421 1),Z5077,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1180,Z6325,Z1180,Z1180⟩,(R u121 Z2106 121),Z3469⟩,⟨⟨(R u10 Z676 10),(R Z5324 u124 124),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1387 91),Z6725,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u111 Z2420 111),Z3706⟩,⟨⟨Z790,(R (R (R Z5771 u100 100) u112 112) u124 124),Z790,Z790⟩,⟨Z1547,Z6973,Z1547,Z1547⟩,(R u55 (R Z2832 u53 53) 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z5981,Z830,Z830⟩,⟨(R u91 Z1596 91),Z7074,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z297 u69 69),(R (R Z4864 u8 8) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1034 116),Z6135,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1896 101),Z7635,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u27 Z531 27),(R Z5124 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1235,Z6452,Z1235,Z1235⟩,(R u108 Z2205 108),Z3572⟩,⟨⟨Z706,(R Z5378 u100 100),Z706,Z706⟩,⟨(R u91 Z1428 91),Z6785,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u54 Z2548 54),Z3764⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4761 u8 8) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z898,Z6007,Z898,Z898⟩,⟨(R u128 Z1641 128),Z7146,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z382,(R Z4914 u112 112),Z382,Z382⟩,⟨(R u54 Z1108 54),Z6252,(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R u101 Z1985 101),Z3376⟩,⟨⟨Z596,Z5195,Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6500,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2307 101),Z3614⟩,⟨⟨Z735,Z5443,Z735,Z735⟩,⟨Z1496,Z6857,Z1496,Z1496⟩,(R Z2646 u119 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4803 u8 8) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z6047,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1755 98),Z7344,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z3132 121)⟩,⟨⟨Z398,(R Z4959 u112 112),Z398,Z398⟩,⟨Z1135,Z6302,Z1135,Z1135⟩,(R Z2061 u112 112),Z3434⟩,⟨⟨Z650,(R (R Z5270 u100 100) u112 112),Z650,Z650⟩,⟨(R u27 Z1363 27),Z6605,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2350 u38 38),Z3665⟩,⟨⟨(R u111 Z765 111),(R (R Z5635 u112 112) u124 124),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1524,Z6932,Z1524,Z1524⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54),Z3862⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4835 u8 8) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1001,Z6078,Z1001,Z1001⟩,⟨(R (R Z1813 u97 97) u100 100),Z7436,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z3194⟩,⟨⟨(R Z455 u74 74),Z5086,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1199 u119 119),Z6354,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R (R Z2138 u34 34) u44 44),Z3486⟩,⟨⟨Z680,Z5341,Z680,Z680⟩,⟨(R u91 Z1393 91),Z6736,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R u111 Z2430 111) u112 112),Z3721⟩,⟨⟨(R Z799 u8 8),Z5879,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,Z6984,Z1553,Z1553⟩,(R u55 Z2869 55),(R Z4007 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31701 ok31701)
