import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s16330 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14765416540) (lf 155655) (lf 155655)) (lf 93696104730989123072213014) (lf 15369789603) (lf 3490135)) (node (node (lf 14027202701) (lf 1071964472849842244) (lf 14027202701) (lf 14027202701)) (lf 17114341567) (lf 1974385) (lf 900805696709787676)) (node (node (lf 32437673631771) (lf 1062958374045925402) (lf 32437673631771) (lf 32437673631771)) (lf 1679555) (lf 1693419988264583224) (lf 1080973874818842696)) (node (node (lf 434217) (lf 1071986466974711878) (lf 434217) (lf 434217)) (lf 16443416725) (lf 3326217) (lf 15839158412))) (node (node (node (lf 4630683653) (lf 87970057289736) (lf 4630683653) (lf 4630683653)) (lf 3825639449) (lf 15504007367) (lf 3506535)) (node (node (lf 14161240211) (lf 7231844330904412749838) (lf 14161240211) (lf 14161240211)) (lf 12953559201) (lf 132507057660081) (lf 878297596123529256)) (node (node (lf 103914386186389) (lf 1062957274936934432) (lf 103914386186389) (lf 103914386186389)) (lf 14027432077) (lf 208915598835804) (lf 1135030264486920288)) (node (lf 1333096278779019272) (lf 123159665344712) (lf 3277083) (lf 12013699092))) (node (node (node (lf 13355835527) (lf 130851011411976) (lf 13355835527) (lf 13355835527)) (lf 11585104751532957909018) (lf 131956697792680) (lf 3424633)) (node (node (lf 7822230218758660702340) (lf 114358739402766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7822338331541218279556) (lf 2056419) (lf 1080971124630487086)) (node (node (lf 34636831121423) (lf 129755526856772) (lf 34636831121423) (lf 34636831121423)) (lf 16040714439) (lf 14093884496544902529086) (lf 8855193845887406506012)) (node (lf 131403384938639) (lf 68725987057755) (lf 3506487) (lf 12617908343))) (node (node (node (lf 1216014783430647814) (lf 990879888347725856) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1135012671898730652) (lf 1135039063399366860) (lf 3441023)) (node (node (lf 10330320810210796666888) (lf 107762072190996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 44535120453641) (lf 7852433461) (lf 954870335869190202)) (node (node (lf 10625756950164884652056) (lf 14765490268) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5839151123) (lf 139654890127584) (lf 12013600776)) (node (lf 417811) (lf 9298154428528259072156) (lf 3211591) (lf 891820490371940420)))) (node (node (node (node (lf 1204357) (lf 1933491) (lf 1204357) (lf 1204357)) (lf 1515671) (lf 1603345245797105732) (lf 3244381)) (node (node (lf 792721504878035080) (lf 14765097052) (lf 792721504878035080) (lf 792721504878035080)) (lf 17114325167) (lf 24696987728) (lf 1026927927893983260)) (node (node (lf 102815008792731) (lf 15838953498) (lf 102815008792731) (lf 102815008792731)) (lf 1695939) (lf 8389615675) (lf 1008922877850550356)) (node (node (lf 1368103) (lf 1071986467645800528) (lf 1368103) (lf 1368103)) (lf 1540295949585891350) (lf 3260687) (lf 1112477078420455438))) (node (node (node (lf 13221568645) (lf 882808890184990728) (lf 13221568645) (lf 13221568645)) (lf 8120705081) (lf 9076870067985174806694) (lf 3441009)) (node (node (lf 29139004497941) (lf 8781370833098833657870) (lf 29139004497941) (lf 29139004497941)) (lf 565315) (lf 958547) (lf 900827139132686376)) (node (node (lf 88521223348365) (lf 1062970469076664352) (lf 88521223348365) (lf 88521223348365)) (lf 15906611405) (lf 139105067180253) (lf 1135032463510175844)) (node (lf 11879653513) (lf 123159531028632) (lf 3211553) (lf 12013748250))) (node (node (node (lf 9740061028098481635332) (lf 9530605582) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1126003273486450842) (lf 876643) (lf 3539321)) (node (node (lf 5838675991) (lf 130851414065166) (lf 5838675991) (lf 5838675991)) (lf 56630687899719) (lf 1859763) (lf 878304193998700596)) (node (node (lf 855771900802187414) (lf 990906279042711632) (lf 855771900802187414) (lf 855771900802187414)) (lf 1712209) (lf 17114816703) (lf 806222407751811080)) (node (lf 1071953480082833550) (lf 12839366271999406669852) (lf 3375425) (lf 114361223217232))) (node (node (node (lf 9597722761) (lf 107763951829060) (lf 9597722761) (lf 9597722761)) (lf 4362592315) (lf 62129856897071) (lf 878307490654584856)) (node (node (lf 10330428900450345582600) (lf 114359142055956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1646791) (lf 16980549813) (lf 1144021520219095098)) (node (node (lf 106113677910169) (lf 108864805060676) (lf 106113677910169) (lf 106113677910169)) (lf 51132995625029) (lf 138554573062336) (lf 98417029251104)) (node (lf 1466515) (lf 1585320401323032608) (lf 3195211) (lf 13154803780)))) (node (node (node (node (lf 1597587) (lf 129751768432648) (lf 1597587) (lf 1597587)) (lf 1466519) (lf 15906676933) (lf 3440993)) (node (node (lf 936845490254889096) (lf 130857722544238) (lf 936845490254889096) (lf 936845490254889096)) (lf 1441187619047669792) (lf 132507192107185) (lf 1135014318951071772)) (node (node (lf 8043618172539877081226) (lf 11812470816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1794243) (lf 16980598971) (lf 1135023667417153620)) (node (lf 11342766243) (lf 1108003719927611542) (lf 3195157) (lf 990890333842407438))) (node (node (node (lf 1105927) (lf 108860778528776) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 16175128745) (lf 3391859)) (node (node (lf 99516071190675) (lf 990895281644732430) (lf 99516071190675) (lf 99516071190675)) (lf 1728707) (lf 111830139851395718072385586) (lf 107213658980392)) (node (node (lf 121506572181645) (lf 1071986464424575008) (lf 121506572181645) (lf 121506572181645)) (lf 7449747535) (lf 16980549821) (lf 1135033563021803622)) (node (lf 163834346553390) (lf 6241869851) (lf 3195179) (lf 135802303807520))) (node (node (node (lf 13490135177) (lf 882786900220870676) (lf 13490135177) (lf 13490135177)) (lf 103916399665309) (lf 16846266603) (lf 3391869)) (node (node (lf 14429708439) (lf 7231844334202947633172) (lf 14429708439) (lf 14429708439)) (lf 8486466157489772093634) (lf 8389599349) (lf 1008913530995081268)) (node (node (lf 18144022470681) (lf 129757137469532) (lf 18144022470681) (lf 18144022470681)) (lf 1513271053890756686) (lf 17114833089) (lf 103366106611720)) (node (lf 106114751783081) (lf 139103322218709) (lf 3547567) (lf 130853897633902))) (node (node (node (lf 11879440521) (lf 107764757135428) (lf 11879440521) (lf 11879440521)) (lf 4228341791) (lf 132507192058031) (lf 1026927927625547800)) (node (node (lf 10805780629) (lf 1071986463619268628) (lf 10805780629) (lf 10805780629)) (lf 1646789) (lf 991351) (lf 1026927930309902400)) (node (node (lf 10805813401) (lf 120959433146436) (lf 10805813401) (lf 10805813401)) (lf 12544308438262509879316) (lf 3318163) (lf 12617613431)) (node (lf 9002857885867424759956) (lf 15101304993) (lf 3244369) (lf 936857586157355078)))) (node (node (node (node (lf 1409359877) (lf 78074452492296) (lf 1409359877) (lf 1409359877)) (lf 1368215) (lf 61029808365639) (lf 3359079)) (node (node (lf 1812111379) (lf 1062930885449515022) (lf 1812111379) (lf 1812111379)) (lf 12953575613) (lf 1974509) (lf 963877533244899358)) (node (node (lf 51129237069845) (lf 129754989854752) (lf 51129237069845) (lf 51129237069845)) (lf 1925259) (lf 2072701) (lf 117660831383638)) (node (lf 15503581351) (lf 15101255833) (lf 3490073) (lf 1071955127135223822))) (node (node (node (lf 4764852231) (lf 120955406614536) (lf 4764852231) (lf 4764852231)) (lf 12953526425) (lf 131956832239784) (lf 3309941)) (node (node (lf 117110136316053) (lf 1062957273728974862) (lf 117110136316053) (lf 117110136316053)) (lf 11953868501719538221060) (lf 2007251) (lf 900827139535339566)) (node (node (lf 8117414157133615890572) (lf 891820490170613828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7449731087) (lf 139104664527037) (lf 1144046259834699888)) (node (lf 61027123585039) (lf 14698569883) (lf 3506485) (lf 12013797408))) (node (node (node (lf 1269899) (lf 103364428922906) (lf 1269899) (lf 1269899)) (lf 139101174472861) (lf 1135039063399416036) (lf 3539325)) (node (node (lf 18143619768329) (lf 11812372500) (lf 18143619768329) (lf 18143619768329)) (lf 8486466157489704943750) (lf 8389566565) (lf 107214464286772)) (node (node (lf 53330676293663) (lf 891820490975920196) (lf 53330676293663) (lf 53330676293663)) (lf 16174948553) (lf 16980517089) (lf 1112497968739041288)) (node (lf 16174817457) (lf 9298167940976811344076) (lf 3260741) (lf 108864269082694))) (node (node (node (lf 11879424137) (lf 15839232140) (lf 11879424137) (lf 11879424137)) (lf 8523341855) (lf 8855513644349823500462) (lf 1144021517937393688)) (node (node (lf 10805780617) (lf 882808891392950298) (lf 10805780617) (lf 10805780617)) (lf 1646729) (lf 2089207) (lf 963880284506996808)) (node (node (lf 15100813465) (lf 1071986466840494148) (lf 15100813465) (lf 15100813465)) (lf 16443482325) (lf 3383707) (lf 1466508)) (node (lf 466967) (lf 6913040483) (lf 3359063) (lf 129755661099078))))) (node (node (node (node (node (lf 548883) (lf 16577691740) (lf 548883) (lf 548883)) (lf 1515699) (lf 1876069) (lf 3539287)) (node (node (lf 11879587977) (lf 13288702022) (lf 11879587977) (lf 11879587977)) (lf 12819325087) (lf 202317723713616) (lf 900827138327379996)) (node (node (lf 50031738707987) (lf 8781541976481743814682) (lf 50031738707987) (lf 50031738707987)) (lf 1794253) (lf 206716307161144) (lf 109964249989192)) (node (node (lf 827433) (lf 120960238452816) (lf 827433) (lf 827433)) (lf 121510330671253) (lf 3162383) (lf 15838838903))) (node (node (node (lf 565253) (lf 882802293115224072) (lf 565253) (lf 565253)) (lf 8120639541) (lf 16040911047) (lf 3539303)) (node (node (lf 1220629) (lf 8117288046444081840142) (lf 1220629) (lf 1220629)) (lf 12953526449) (lf 1974481) (lf 878300894658461736)) (node (node (lf 103914386186381) (lf 8781532972581023940640) (lf 103914386186381) (lf 103914386186381)) (lf 14832738501) (lf 16980599021) (lf 1144037463741677664)) (node (lf 11879653543) (lf 123159665344664) (lf 3326235) (lf 16577101844))) (node (node (node (lf 13355901063) (lf 1071986462813962248) (lf 13355901063) (lf 13355901063)) (lf 138001394393243) (lf 1925227) (lf 3449251)) (node (node (lf 7822230220957683957892) (lf 120955809267726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8412634141899923931268) (lf 2056403) (lf 107214061633582)) (node (node (lf 10551816850933027127318) (lf 990900781484572742) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 13893165199) (lf 1720444884832141374) (lf 8855247889082935050268)) (node (lf 131404458745999) (lf 68725987057749) (lf 3522871) (lf 16577429680))) (node (node (node (lf 1216014783430770703) (lf 10738565152) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1135011022429913244) (lf 1957999) (lf 3473791)) (node (node (lf 10330428900450345598996) (lf 1062957274131628052) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 44535120437257) (lf 112434676557187076642734132) (lf 1008913531397734458)) (node (node (lf 10625756967207516225564) (lf 1071977670210601052) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14430150867) (lf 139654890127552) (lf 16577003528)) (node (lf 1482931) (lf 9298167940976408625308) (lf 3227975) (lf 1112497972765573188)))) (node (node (node (node (lf 1597573) (lf 16577839214) (lf 1597573) (lf 1597573)) (lf 2023609) (lf 15906676963) (lf 3277149)) (node (node (lf 936836692953890952) (lf 129757137174620) (lf 936836692953890952) (lf 936836692953890952)) (lf 17114325151) (lf 16175194349) (lf 1080949679992627228)) (node (node (lf 6862900449933387776138) (lf 130852219371546) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1794255) (lf 8523833403) (lf 1026937276360065108)) (node (node (lf 3154452519) (lf 15839494236) (lf 3154452519) (lf 3154452519)) (lf 12618104419007622332438) (lf 3326223) (lf 98418103009294))) (node (node (node (lf 10000375941) (lf 12617580552) (lf 10000375941) (lf 10000375941)) (lf 3825541145) (lf 16175128805) (lf 3457393)) (node (node (lf 46732801155093) (lf 11812323342) (lf 46732801155093) (lf 46732801155093)) (lf 581699) (lf 1007715) (lf 1008913530189774888)) (node (node (lf 103914654638221) (lf 8781641058972081029152) (lf 103914654638221) (lf 103914654638221)) (lf 14832738445) (lf 139105067180221) (lf 1144039662764933220)) (node (lf 12416524425) (lf 1794139) (lf 3277089) (lf 129754385825818))) (node (node (node (lf 9740205143286557491204) (lf 720657313635237908) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1126004372998078618) (lf 1007723) (lf 3187075)) (node (node (lf 5838725143) (lf 1071986463216615438) (lf 5838725143) (lf 5838725143)) (lf 98531217821735768226848834) (lf 1728691) (lf 878307492533633076)) (node (node (lf 855771900802187406) (lf 13960085584) (lf 855771900802187406) (lf 855771900802187406)) (lf 62128917192777) (lf 17114718399) (lf 806225706286743560)) (node (lf 1071961176731410574) (lf 12839492374438441861148) (lf 3408193) (lf 1466544))) (node (node (node (lf 10805698701) (lf 1441932) (lf 10805698701) (lf 10805698701)) (lf 4362592303) (lf 69826572574767) (lf 900827138058944536)) (node (node (lf 10268893333) (lf 1062970468271357972) (lf 10268893333) (lf 10268893333)) (lf 13490512009) (lf 16443547861) (lf 900827140743299136)) (node (node (lf 123705863954585) (lf 1062958376864497732) (lf 123705863954585) (lf 123705863954585)) (lf 64327672045637) (lf 3162371) (lf 135800424595488)) (node (lf 1482805) (lf 193520556802080) (lf 3244363) (lf 16577495108)))) (node (node (node (node (lf 1597603) (lf 5460875831733246869512) (lf 1597603) (lf 1597603)) (lf 1564839) (lf 16443547845) (lf 3490145)) (node (node (lf 936845490254872712) (lf 7231790287708884205582) (lf 936845490254872712) (lf 936845490254872712)) (lf 175926223028256) (lf 1974511) (lf 1144021518205829148)) (node (node (lf 1286173) (lf 882808891795603488) (lf 1286173) (lf 1286173)) (lf 1925315) (lf 17114816731) (lf 1144030866671910996)) (node (lf 11745435815) (lf 15101255893) (lf 3326229) (lf 12013649934))) (node (node (node (lf 1006706695) (lf 1062958372837965832) (lf 1006706695) (lf 1006706695)) (lf 12416622761) (lf 16175112393) (lf 3424627)) (node (node (lf 99516339658901) (lf 12617629710) (lf 99516339658901) (lf 99516339658901)) (lf 1859779) (lf 2023669) (lf 1135014319756378152)) (node (node (lf 121508719730837) (lf 120958896963676) (lf 121508719730837) (lf 121508719730837)) (lf 5436465167) (lf 16980484317) (lf 1144040762276560998)) (node (lf 1433647) (lf 14832853203) (lf 3309867) (lf 1112496870838009888))) (node (node (node (lf 7379454317793297612932) (lf 9933258772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 139100906021021) (lf 16846282987) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 87970862596116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7896134315035445444742) (lf 8121131109) (lf 1026927929504596020)) (node (node (lf 35736342749213) (lf 1933488) (lf 35736342749213) (lf 35736342749213)) (lf 1513271053890756680) (lf 17114734817) (lf 882803942382665736)) (node (lf 11879702697) (lf 123709890928797) (lf 3178821) (lf 135805659381870))) (node (node (node (lf 11879587983) (lf 108864268763206) (lf 11879587983) (lf 11879587983)) (lf 8523341883) (lf 140203773452463) (lf 1035935126880305176)) (node (node (lf 101715094446217) (lf 7231844337501482516506) (lf 101715094446217) (lf 101715094446217)) (lf 13490495625) (lf 1040503) (lf 107215269593152)) (node (node (lf 12953329821) (lf 1062970471492583492) (lf 12953329821) (lf 12953329821)) (lf 14832804051) (lf 3326211) (lf 16577429644)) (node (lf 1098979476296319124) (lf 15101304993) (lf 3342673) (lf 1112503470458011718)))) (node (node (node (node (lf 73733) (lf 1062927586511929352) (lf 73733) (lf 73733)) (lf 2023575) (lf 13208400242012121219110) (lf 3408231)) (node (node (lf 5570207763) (lf 8781316789903305113614) (lf 5570207763) (lf 5570207763)) (lf 12953575601) (lf 16175177937) (lf 1026927928028200990)) (node (node (lf 51129505521685) (lf 1071960076145508384) (lf 51129505521685) (lf 51129505521685)) (lf 8634058124478226382986) (lf 208915598884980) (lf 1144031966183538774)) (node (lf 1384489) (lf 15101239497) (lf 3522841) (lf 806229005626982420))) (node (node (node (lf 9597689991) (lf 1062970467466051592) (lf 9597689991) (lf 9597689991)) (lf 12416524441) (lf 1080990369708572840) (lf 3252619)) (node (node (lf 117110136348821) (lf 108861181181966) (lf 117110136348821) (lf 117110136348821)) (lf 11953940559313576148996) (lf 2007219) (lf 954870335063883822)) (node (node (lf 1302559) (lf 936856486444400708) (lf 1302559) (lf 1302559)) (lf 14027448519) (lf 139104127525053) (lf 138551552344184)) (node (lf 131403519221927) (lf 16846119067) (lf 3522869) (lf 16577200160))) (node (node (node (lf 918820095354028164) (lf 103364831576096) (lf 918820095354028164) (lf 918820095354028164)) (lf 139100905971869) (lf 1080994218402152652) (lf 3359103)) (node (node (lf 18143619751945) (lf 129754184450068) (lf 18143619751945) (lf 18143619751945)) (lf 1646665) (lf 8389566549) (lf 1135014320561684532)) (node (node (lf 35736342732825) (lf 13154877508) (lf 35736342732825) (lf 35736342732825)) (lf 8855446076609906966728) (lf 16980517057) (lf 936847137911209992)) (node (lf 1080969475564880040) (lf 8265136760400524181660) (lf 3293509) (lf 120958896988252))) (node (node (node (lf 14026907785) (lf 990899679557025860) (lf 14026907785) (lf 14026907785)) (lf 12953575611) (lf 9372026984762365821102) (lf 878294296783290396)) (node (node (lf 12416458905) (lf 12617728026) (lf 12416458905) (lf 12416458905)) (lf 745551) (lf 2023655) (lf 1008916280780783688)) (node (node (lf 123708011454617) (lf 1062963874556936262) (lf 123708011454617) (lf 123708011454617)) (lf 14832803989) (lf 3178761) (lf 1146999)) (node (lf 417815) (lf 7181492323) (lf 3408215) (lf 1112510068198965328))))) (node (node (node (node (node (lf 1161964988953313284) (lf 129757137494108) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1564857) (lf 6778806341) (lf 3178845)) (node (node (lf 14027202697) (lf 129755660779590) (lf 14027202697) (lf 14027202697)) (lf 17114325179) (lf 24696987758) (lf 954870333855924252)) (node (node (lf 10404368998033204142098) (lf 114359544709146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1925325) (lf 2056315) (lf 1135017070347386952)) (node (node (lf 6778429481) (lf 15839395920) (lf 6778429481) (lf 6778429481)) (lf 9003002017000365523092) (lf 3211535) (lf 806225706689396750))) (node (node (node (lf 9463472261) (lf 11812274184) (lf 9463472261) (lf 9463472261)) (lf 4362543145) (lf 16040911015) (lf 3285391)) (node (node (lf 29138736029715) (lf 87970459942926) (lf 29138736029715) (lf 29138736029715)) (lf 12953460897) (lf 1974449) (lf 878304193193394216)) (node (node (lf 121506572230797) (lf 108862389141536) (lf 121506572230797) (lf 121506572230797)) (lf 15906480325) (lf 16980599005) (lf 1080989267981631588)) (node (lf 11342766217) (lf 117661972889752) (lf 3440927) (lf 129754385776660))) (node (node (node (lf 7305658333200028598407) (lf 666610819571810318) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1126004373065261234) (lf 8255299691) (lf 3473785)) (node (node (lf 1237015) (lf 1062970467868704782) (lf 1237015) (lf 1237015)) (lf 8412670172895966150788) (lf 2056371) (lf 1135014320159031342)) (node (node (lf 105014032031887) (lf 13288996934) (lf 105014032031887) (lf 105014032031887)) (lf 16040714383) (lf 1720444884563640382) (lf 98415687041032)) (node (lf 855780697969049742) (lf 68725987057693) (lf 3359035) (lf 135802840809540))) (node (node (node (lf 11745353871) (lf 129753110642720) (lf 11745353871) (lf 11745353871)) (lf 1135012671898681500) (lf 62129856929839) (lf 3506559)) (node (node (lf 10330428896601853558792) (lf 1062958373643272212) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 13490512069) (lf 16980549861) (lf 1080971125435793466)) (node (node (lf 10805829789) (lf 1933500) (lf 10805829789) (lf 10805829789)) (lf 8043744303020015894674) (lf 139654889996480) (lf 129754385678344)) (node (lf 1532083) (lf 1843297) (lf 3342663) (lf 936856486645727300)))) (node (node (node (node (lf 1597575) (lf 882782501905924104) (lf 1597575) (lf 1597575)) (lf 1564851) (lf 15369789637) (lf 3342685)) (node (node (lf 936845489046913160) (lf 1933452) (lf 936845489046913160) (lf 936845489046913160)) (lf 1581121) (lf 16175194349) (lf 1080971123422527516)) (node (node (lf 8043492070650799079562) (lf 1071986464021921818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1925327) (lf 17114833147) (lf 1080980471888609364)) (node (node (lf 6912548903) (lf 130856648556636) (lf 6912548903) (lf 6912548903)) (lf 14430134471) (lf 3391763) (lf 135801498353678))) (node (node (node (lf 13221601413) (lf 107761266884616) (lf 13221601413) (lf 13221601413)) (lf 8120639529) (lf 15504023753) (lf 3482023)) (node (node (lf 46732801187861) (lf 1071953477867782158) (lf 46732801187861) (lf 46732801187861)) (lf 1614019) (lf 1007699) (lf 1026927928699289640)) (node (node (lf 121506840682637) (lf 15839002656) (lf 121506840682637) (lf 121506840682637)) (lf 15906480269) (lf 16980549869) (lf 1080990367493259366)) (node (lf 828759099802173576) (lf 6241869907) (lf 3326241) (lf 1071955127940530202))) (node (node (node (lf 9740205152082650513412) (lf 96766956503060) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 106115557187741) (lf 16040960235) (lf 3219847)) (node (node (lf 10671562903) (lf 7231817312605183361044) (lf 10671562903) (lf 10671562903)) (lf 98530627489893313900199942) (lf 9224480056518695862450) (lf 900827139937992756)) (node (node (lf 855771900802154638) (lf 129756332163152) (lf 855771900802154638) (lf 855771900802154638)) (lf 1513262256791076936) (lf 1148555360443678910) (lf 806229004821676040)) (node (lf 8781505959783715618958) (lf 12839492372788973043740) (lf 3440961) (lf 1441911))) (node (node (node (lf 11879440525) (lf 15839133836) (lf 11879440525) (lf 11879440525)) (lf 4362592287) (lf 61030076833839) (lf 954870333587488792)) (node (node (lf 10805780631) (lf 15838904340) (lf 10805780631) (lf 10805780631)) (lf 14027399365) (lf 16443547829) (lf 954870336271843392)) (node (node (lf 12953329823) (lf 114362363281476) (lf 12953329823) (lf 12953329823)) (lf 51132995510293) (lf 3195139) (lf 12013928588)) (node (lf 11363716797751741530132) (lf 15101305041) (lf 3178833) (lf 129755526881348)))) (node (node (node (node (lf 7158066364012550996100) (lf 5682236760618164142088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1564823) (lf 1099008066820260036) (lf 3514795)) (node (node (lf 1204243) (lf 8117234003248553295886) (lf 1204243) (lf 1204243)) (lf 1441187619047669792) (lf 16175194289) (lf 900827138461597726)) (node (node (lf 18143888236565) (lf 990895282852692000) (lf 18143888236565) (lf 18143888236565)) (lf 1925339) (lf 17114816699) (lf 1026938375871692886)) (node (lf 11342766215) (lf 14430150809) (lf 3375385) (lf 16577052686))) (node (node (node (lf 4764803079) (lf 114358336749576) (lf 4764803079) (lf 4764803079)) (lf 12416622745) (lf 15369576617) (lf 3473779)) (node (node (lf 117108525703317) (lf 129754989707278) (lf 117108525703317) (lf 117108525703317)) (lf 1613893) (lf 2056437) (lf 1144021519011135528)) (node (node (lf 121508719730829) (lf 1540272) (lf 121508719730829) (lf 121508719730829)) (lf 7449731143) (lf 16980484285) (lf 131954482544752)) (node (lf 7449468943) (lf 16846135515) (lf 3391797) (lf 936847139521822752))) (node (node (node (lf 1155211) (lf 129752305336340) (lf 1155211) (lf 1155211)) (lf 106115557138589) (lf 139104396091627) (lf 3441021)) (node (node (lf 1253401) (lf 1062937482922033172) (lf 1253401) (lf 1253401)) (lf 8486430125394151096454) (lf 8121131093) (lf 1035935128759353396)) (node (node (lf 35736342749209) (lf 15973351534) (lf 35736342749209) (lf 35736342749209)) (lf 16174948559) (lf 17114734785) (lf 1112496869227397128)) (node (lf 12953460911) (lf 139103322218653) (lf 3195205) (lf 107764757454916))) (node (node (node (lf 14027202703) (lf 120958896668764) (lf 14027202703) (lf 14027202703)) (lf 4228243487) (lf 9372026984762366017742) (lf 107212585238552)) (node (node (lf 10268876937) (lf 11812421658) (lf 10268876937) (lf 10268876937)) (lf 1712329) (lf 974951) (lf 1135014321366990912)) (node (node (lf 15100813469) (lf 15839297604) (lf 15100813469) (lf 15100813469)) (lf 14295916741) (lf 3514795) (lf 135804451127388)) (node (lf 1098981675319574676) (lf 1843409) (lf 3391829) (lf 1112510067527876678)))) (node (node (node (node (lf 4630585349) (lf 81372987424776) (lf 4630585349) (lf 4630585349)) (lf 9076653869361316282518) (lf 13208400238163494748198) (lf 3424615)) (node (node (lf 82814444134824463330082835) (lf 84671925010446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115557171377) (lf 16175177905) (lf 107212987891742)) (node (node (lf 88521223397517) (lf 8117450185926272122912) (lf 88521223397517) (lf 88521223397517)) (lf 14027432133) (lf 1711436586065756252) (lf 1026943873429831776)) (node (lf 2751782921) (lf 15101239449) (lf 3162395) (lf 103366106710036))) (node (node (node (lf 13355786375) (lf 8781641045777941495816) (lf 13355786375) (lf 13355786375)) (lf 864792845361676440) (lf 126459139653800) (lf 3375481)) (node (node (lf 6641530511650192507012) (lf 1062958373240619022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11953940565910645915652) (lf 2056439) (lf 963877534318641198)) (node (node (lf 18144022454287) (lf 990899681972944964) (lf 18144022454287) (lf 18144022454287)) (lf 16040730831) (lf 9335178535360133824700) (lf 139651063988344)) (node (lf 131404458762415) (lf 1810525) (lf 3359031) (lf 12617908275))) (node (node (node (lf 1171471) (lf 882793497290637344) (lf 1171471) (lf 1171471)) (lf 864795044787683484) (lf 1135039063399416012) (lf 3383707)) (node (node (lf 31337759285257) (lf 882808890990297108) (lf 31337759285257) (lf 31337759285257)) (lf 44535120453701) (lf 8389566517) (lf 1144021519816441908)) (node (node (lf 53330676293661) (lf 13289095238) (lf 53330676293661) (lf 53330676293661)) (lf 5839167571) (lf 16980385985) (lf 1112503466297262088)) (node (lf 434227) (lf 9298167940976811344028) (lf 3342661) (lf 1540275))) (node (node (node (lf 11879587981) (lf 13154484292) (lf 11879587981) (lf 11879587981)) (lf 12953575599) (lf 9372026984762097385646) (lf 878297595318222876)) (node (node (lf 12416393353) (lf 107762474844186) (lf 12416393353) (lf 12416393353)) (lf 1486246157188972610) (lf 2023639) (lf 1026930679290298440)) (node (node (lf 15101075617) (lf 1062970471626801222) (lf 15101075617) (lf 15101075617)) (lf 16443416773) (lf 3211529) (lf 2023564)) (node (lf 516135) (lf 15504023779) (lf 3424599) (lf 13960110160))))) (node (node (node (node (node (lf 1106053) (lf 135805525524572) (lf 1106053) (lf 1106053)) (lf 1515687) (lf 7852564549) (lf 3195229)) (node (node (lf 14027202721) (lf 13959790672) (lf 14027202721) (lf 14027202721)) (lf 12819226783) (lf 202317723713616) (lf 1008913529384468508)) (node (node (lf 10404369013426501156891) (lf 1062970468674011162) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1679499) (lf 8523849851) (lf 1144024269602144328)) (node (node (lf 827445) (lf 130855843250256) (lf 827445) (lf 827445)) (lf 1761367) (lf 3244303) (lf 806229005224329230))) (node (node (node (lf 10000343173) (lf 129754184351752) (lf 10000343173) (lf 10000343173)) (lf 4362543129) (lf 15503777959) (lf 3375473)) (node (node (lf 46730922074131) (lf 1062937482519379982) (lf 46730922074131) (lf 46730922074131)) (lf 7121298999747529801888) (lf 1007733) (lf 878307491728326696)) (node (node (lf 121508719730843) (lf 114359947362336) (lf 121508719730843) (lf 121508719730843)) (lf 13758931085) (lf 16980598973) (lf 125357412778084)) (node (lf 12416589993) (lf 123159665246360) (lf 3178785) (lf 135805524934676))) (node (node (node (lf 1122313) (lf 96766553849870) (lf 1122313) (lf 1122313)) (lf 9224227824150620029082) (lf 909419) (lf 3506553)) (node (node (lf 2080579607) (lf 15838855182) (lf 2080579607) (lf 2080579607)) (lf 1630279) (lf 1859795) (lf 1144021519413788718)) (node (node (lf 720663361889681550) (lf 129755661074502) (lf 720663361889681550) (lf 720663361889681550)) (lf 1071971074416623758) (lf 17114816751) (lf 135799082385416)) (node (lf 1071961176731410598) (lf 68725718556701) (lf 3350935) (lf 108863665078342))) (node (node (node (lf 7600842271574514024582) (lf 1071944681640542240) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1564735) (lf 69826572574823) (lf 878287699444989976)) (node (node (lf 10330428900450345598984) (lf 8781541973183208931348) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 13490512069) (lf 16980549845) (lf 107214866939962)) (node (node (lf 10805829785) (lf 130857722937454) (lf 10805829785) (lf 10805829785)) (lf 1744981) (lf 139654084690112) (lf 135799619289108)) (node (lf 1466531) (lf 53332555735073) (lf 3162443) (lf 1112503470323793988)))) (node (node (node (node (lf 1204363) (lf 9396355080) (lf 1204363) (lf 1204363)) (lf 1466535) (lf 16443613413) (lf 3318163)) (node (node (lf 936845490254889100) (lf 15973056622) (lf 936845490254889100) (lf 936845490254889100)) (lf 175926223028280) (lf 132507192107217) (lf 107212853674012)) (node (node (lf 8043618171440365453450) (lf 103365905481760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1695883) (lf 16980599019) (lf 116561319755860)) (node (node (lf 6912598055) (lf 15973843054) (lf 6912598055) (lf 6912598055)) (lf 14430036119) (lf 3178773) (lf 103366106660878))) (node (node (node (lf 13221666949) (lf 1062957273326321672) (lf 13221666949) (lf 13221666949)) (lf 8120639513) (lf 15504023721) (lf 3539313)) (node (node (lf 83418980732527781374738436) (lf 882808890587643918) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1630403) (lf 811091) (lf 1080971124227833896)) (node (node (lf 103914386137229) (lf 130852622024736) (lf 103914386137229) (lf 103914386137229)) (lf 5436465223) (lf 16980549853) (lf 126456924405862)) (node (lf 483375) (lf 8255152219) (lf 3457321) (lf 103366106808352))) (node (node (node (lf 11342651529) (lf 103364026269716) (lf 11342651529) (lf 11342651529)) (lf 139101174472891) (lf 15906726115) (lf 3375485)) (node (node (lf 14429659287) (lf 846764700808249364) (lf 14429659287) (lf 14429659287)) (lf 98531217785703672605851654) (lf 2007157) (lf 954870335466537012)) (node (node (lf 1318945) (lf 14765391964) (lf 1318945) (lf 1318945)) (lf 1513271052884099144) (lf 17114833121) (lf 98418102960136)) (node (lf 1071961176664227982) (lf 12839492374438441811996) (lf 3522881) (lf 15839158448))) (node (node (node (lf 14026924173) (lf 130853696012398) (lf 14026924173) (lf 14026924173)) (lf 8523358271) (lf 69826438291503) (lf 963877532842246168)) (node (node (lf 10268893321) (lf 130851816718356) (lf 10268893321) (lf 10268893321)) (lf 14027399365) (lf 16443416757) (lf 963877535526600768)) (node (node (lf 15100813471) (lf 1062963874422718532) (lf 15100813471) (lf 15100813471)) (lf 12544308438262509879364) (lf 3227907) (lf 12617613363)) (node (lf 1098981675520925874) (lf 1843421) (lf 3211601) (lf 1112519962998456388)))) (node (node (node (node (lf 1089541) (lf 8117206978352254140424) (lf 1089541) (lf 1089541)) (lf 2023615) (lf 1892455) (lf 3457381)) (node (node (lf 1543675923) (lf 81373390077966) (lf 1543675923) (lf 1543675923)) (lf 175926222979104) (lf 16175194289) (lf 954870333990141982)) (node (node (lf 51129505521691) (lf 12617777184) (lf 51129505521691) (lf 51129505521691)) (lf 1794187) (lf 9372081034554964132026) (lf 1080981571400237142)) (node (lf 15503532199) (lf 15101255881) (lf 3424537) (lf 129751901954062))) (node (node (node (lf 1543626759) (lf 1062963870396186632) (lf 1543626759) (lf 1543626759)) (lf 12953526441) (lf 131956832239816) (lf 3506547)) (node (node (lf 99516071190661) (lf 107761669537806) (lf 99516071190661) (lf 99516071190661)) (lf 55531042054213) (lf 2007267) (lf 878300895061114926)) (node (node (lf 6936696433977169445004) (lf 15839232176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5302181903) (lf 16980353213) (lf 1135039060579942512)) (node (lf 61026049777679) (lf 14832853147) (lf 3424565) (lf 1112503467907874848))) (node (node (node (lf 1171595) (lf 96767359156250) (lf 1171595) (lf 1171595)) (lf 139101174472885) (lf 9298240007368016167116) (lf 3473789)) (node (node (lf 13745439023113) (lf 8781370836397368541204) (lf 13745439023113) (lf 13745439023113)) (lf 8486466154191170060422) (lf 8121131061) (lf 1080971125033140276)) (node (node (lf 53328528793625) (lf 130857722839150) (lf 53328528793625) (lf 53328528793625)) (lf 15101206729) (lf 17114603713) (lf 891811141637423112)) (node (lf 12953460905) (lf 139103053717661) (lf 3227973) (lf 135802840907844))) (node (node (node (lf 10805682313) (lf 1540236) (lf 10805682313) (lf 10805682313)) (lf 8523341871) (lf 9372026984762366017710) (lf 1135014318682636312)) (node (node (lf 12416393365) (lf 1071953478673088538) (lf 12416393365) (lf 12416393365)) (lf 14027399305) (lf 974935) (lf 954873085252239432)) (node (node (lf 12953329817) (lf 130855037943876) (lf 12953329817) (lf 12953329817)) (lf 14832804037) (lf 3547567) (lf 1146931)) (node (lf 516153) (lf 1843361) (lf 3490133) (lf 13289021510)))) (node (node (node (node (lf 172037) (lf 84671522357256) (lf 172037) (lf 172037)) (lf 4362543157) (lf 16040911075) (lf 3457383)) (node (node (lf 10403094675) (lf 1062934183984447502) (lf 10403094675) (lf 10403094675)) (lf 12953559217) (lf 16175177905) (lf 1135014319085289502)) (node (node (lf 86322065875085) (lf 107762877497376) (lf 86322065875085) (lf 86322065875085)) (lf 15906513101) (lf 208915598884956) (lf 123158389522528)) (node (lf 3825541129) (lf 15101141145) (lf 3195163) (lf 990890334245060628))) (node (node (node (lf 11208351879) (lf 15838806024) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 131956832010408) (lf 3408249)) (node (node (lf 7822122132367603810436) (lf 8781541969884674048014) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8412670172896167502018) (lf 2023651) (lf 1008913530592428078)) (node (node (lf 18144022421519) (lf 13154779204) (lf 18144022421519) (lf 18144022421519)) (lf 14027448463) (lf 1720444884832141422) (lf 810731503863889944)) (node (lf 131403519221903) (lf 53332555817045) (lf 3424567) (lf 12617932976))) (node (node (node (lf 1216014782356905990) (lf 891800696545394720) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1135012671898730676) (lf 1135037413930598604) (lf 3408255)) (node (node (lf 31338296188937) (lf 12617678868) (lf 31338296188937) (lf 31338296188937)) (lf 40136939708425) (lf 7852564565) (lf 900827140340645946)) (node (node (lf 53330676293657) (lf 13960183888) (lf 53330676293657) (lf 53330676293657)) (lf 6107619411) (lf 16175079617) (lf 990890333439754248)) (node (lf 483379) (lf 9298167940976811278492) (lf 3162439) (lf 2023612))) (node (node (node (lf 14027071629) (lf 129755526561860) (lf 14027071629) (lf 14027071629)) (lf 12953575583) (lf 9372022478413690945710) (lf 878300893853155356)) (node (node (lf 6789122479188201341064) (lf 1062957274534281242) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1695949) (lf 206716307161204) (lf 1035937878545055816)) (node (node (lf 124256760676515) (lf 15839313990) (lf 124256760676515) (lf 124256760676515)) (lf 14295802005) (lf 3227913) (lf 15838838835)) (node (lf 974871) (lf 15772459235) (lf 3473751) (lf 16577593424))))))
set_option maxRecDepth 524288 in
private def p16330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11fa51cc0df0b86180a4d8c0271361274609e89d100bd28de04c80ae946b0a0c2f34a338066012a518c0db009518e61a08638945f10444cc4029864a00a2516c451089f113c2664a2b817a02fc27781ee945313b40fa4a2793f21334228831a944b111c2df4991889a0d04245899094470ee42664a21882e0b3a294c329081e102c4fc83df07b614a44d64a1f8a5a133250ec329143714cc22b4029882200a250cc36d0571285e20882f11331285617382c2942715a42b3850d0a99284614285150a99271620789c4941f0bfc186845a858b00bc208837f0589283617882c294171134248845a9413100c22d4573855200d416f85730bba0ae2503c44d0916116a502c37506fa1332501c183057527ee192849d0822116a4f8c5730bb927961fb83a893bb026408c810493af268c02f45a18b42162402f49d38b0a017a4e1c5d3076216324d7c03d0029267e50082ba8c370fdc1d345eb8bd6186a083c3b1020d26561b682bc9327027c0864991884611e2329c03300bd194601981b500c119361a1804100cd192e1d585be848b145414282448c87000402f463b85d20b5231cc42305a9174602085d08c27268c03043e98c260fa231bc4fd132918d619789fa8c670d144f8463187ea270a316c45313b903ce01380f28c2f13d44e9454389ea264220ec4f50839106e27a841a85730aa415c42bd85520af215dc2a905750e2627b83888a0313dc4cf44f189e214021c5c4f7071513ce27985428a8b13cc2a2453f89e614fa2a0c4f30a810b2e15582ca859f0aac16742cd85560b3230ac2691325179e0f289e48ba30d044eb459b8ba2166a2e3c6430bcd15b6321856c8ae7171c2b945a38b8e168a2c9c5c70b25162e2e3858a8b7f19342df40058c9a0012300c6150c0117de30a85f68c1f18b430b45eb8ca618c204ec653013917a6329865089c7183c271456f8c7615ba2f1c63b0bc51636325858c8ad7192c2b544e38c72138a258c6370961179e31984b08b8318d425842fd8bd60bf22dfc5e905f916362f382fc84031704100456d8b7e080204ec58d013900162b680048ae715cc002456f8ade00122b5c56b0009269619b89a4805300a4161465d80aa19720f8c27703e1016602c89ae82170164085410f80b2043a088c05902210b6615782d885a30abc168406780ae019a39fc2290e7d092e0f2824a84930794124454d89f21532086c05902190d96158836480b7015402d42c1855a0b024cbc4fb132d10a627d842885af0abc16b42d3855e0b4a15fc2ad057d0b1615682c485870ab4161417f83ce05fa1c8c4fd07210e0e156838293330ab44cc4a018baa15f24fcc3b513f1277e19189de93ff16940a149fd882e10ea2c0c5c70b0127ee170834e93f30ecc26649f7835608722e1c2010ba2170a2cfc64d0b3d27d611b82a693e7198432084fe939b110421f83fd0851266e156832305e600a44e6431d855a0c74160462583ca266a305c60b0c4a17624f8c54b038611ea123c1e5048d1876321861c86c70d8c26646318c6212c24f7c02b023e027c06145918c9a16424e1c4a31385184630885fd8c8617f24f6c193038d09160f2824493d7124c2b049e987de0f7a2d6c5c70b59279e06a80be93cb144412249e3856613324f0c239054d274617d89d093bf0ddc1ed49dd8926151c23d45ab8c4a16aa303c64d0c0d168631285a093b70dec09983dc8a63149c29884cc93b307a40f3801493af108c17382d493ab17cc306834d05f60f22007c00f00120cb402d40f3835603cc0294383805e0c8c1c182c093a706344c8465d864e016a0f8c50709e611ac2a040b383c602cc11a81f08b7b0fdc2b445838096160c325857a8aff17542f7430f87e20f7a17bc63b0afd09062de81dc83bf19740a789d309460c1c02a830f00ae0d6c17b80888203077c08082408cbb0fd44e9465b8cba196a4e9c14f00aa015c04749d1813204124e7c5850bab19342ea49cd86ee0b024e5c5e30c76161a2dbc6430b6d272605581dc8b8b19742e2450389e2140a4e3c2870389271620584cc936f26dc0ee49c385ea0d6a4d6c373099916ee07880bc8aef050c10089ad0b4907b62bb85ba83bb07740f645f58ca617d2479c11911e526f64df80e48b5f08b427889bc834316bc0d049c18b9a19063218640937f15d432341f583c607d24dec1a10a0216be2d7862d0c8926ee0f1823103e126de2da863e82970dec0614147828e08540a545cf8aee173a073c9b701cd165e3218596937317fc30fc62d0c3d16f62e585b58ca616d22bcc5790b7a080230cc65d0c3126de2cb86430b9918ae316862a936b13b40f9475785f203e4029459985ba1d5a2bac5750b3126ce0f284f90a2a13320f7c1e303dd07ce0f181f2936303d402945f98c3219742ca41cb8cba17e20e4c1c90426072a4d7c3b702190a6e151829b0439175e31d85d6933300b44cc49ad8c8616fa16ac2af05a916ce312860a8ae315c42d949ab889a0c6a4d4c287043916c632685b0934f0e2425885fb0ca618c22efc64b0bbd058606d8160934b00e403049a38c96160a2cec64b0b3926862cf864d0b09184e30a8612933f0d741c4499d89f6065c10e499b850a14541234999864e0b0a239c4f908e6265e0cc8428932b0e4406783a88347069c0d1821c9327087c147499187f2106a27fc4f109fd1cfe10f82270e7d) (q (ReplayFast.packedGroup 6 0xb3a14ec29d03b507ee29a845883f30ca40fd40e981961402070c0e903f2038229fc5070a7d0b0619382c0950f04945454a79809e08ec07f4a7580660ccc4ebc9d7009529a631b83a094c700d416f804a94b301041a182d294a7075c2204a4185c60d32510c3370599277619182be93a3135427849a9865604d402d49678066143c026414b83c607a40a5495d884611e40e2863b808218ea49bc01d133e24ce171801d0095246e19980608b070ccc019858300c1246629b83dc8c2312343084915881627e232fc507089214742f4865e921f008415c48cf869e00842cb48b589ae29623e1c5090a351f0632086288f7f0be41d347bd865e0d3a3d8c4fb09f211d216ac0330099010e02182d48f5f190c082461d8b820b74306c5ef0baa28621f1c039059d0f761ee830307c5182e08a8a528b6716cc1e742cd80720b322f5c3b113b9168e2d1860c8bb70ae430583c88b830b74536459d806a0b322cbc57f0571163e06d8115013202bc2c789a30b3a2742230c4d309fd116622c830508c1066626284bd033226a22b8c02f05ca29020b3c16700ca0532271c2770a81137e16e834c89630cac09683da8893141c2a0441989b6089c4e443eb84da0a42059c25b01650f0611484f113820a421afc31f06b50bf60ce80c90a5107fe5338634814b257c53c80a5105507ee1f78a68814b21dc53180a512b9029e221851908b902960538035003a0aa416d80a503f61ef43e085eb1265040e081861683f700d400e81fb0ba617742eb89a30b0217c4025834d14da055c329806d116107ee01a801d05520aec15c896114da17bc2f685f10bbe0bdc16782cd0096013427a80d90206185c51282f303c20012081c6210c021402052c935014e00d400e82a905b607ec2ed85d30bba175c2ea85df0b0217c416782cd009601341a6863509ea0324115818d02062a4c294836d088e10642c683af06be0f041c481cb0c0218f4281857303c202940c184e3096107ee01a801d05520aec15c84df020628641b48a9303fe15ec17b85df0be20b3c166834d0c6a13d41fc83bf0b1a289422584850c5217f42e381fb0a0107fe26f80350096013411582fd0bbe07fa17ec22b059a032407189670b2907fe2f6834d0c6a0efc2df8a250892112c24286290c56165c07181ff03f61702081c07d1229029e16d80a707d600d400e82a90bb6174c2ee85d70ae2177c2c085f1059e0b34518804b009a18d406c818d0a52111c23482fd06be0e242fd856b03620784081809c8a53121431484af8c3a17f420d84af07110fae1de8035003a0aec15c840309be14a42f685f10bbe0bdc1f545298c6a12044b2853308c10fae518804b059a03641ae40a785b6029c3df87c3121e04b41f883eb0bae17c431a8481126e14a453b43eb803a0ae41b383e30a6624da053c01d05520b6c1f58a81014d0fae1de803505b6174c2ee85d70bbe16042f882cf059a012c026834d0c6a105c1c380c901aa066c1f284810f5e111c1f547af88720e8c45a88cf00fa1ec43d78528919f01f448c48b5825a0f5c48d89190c23113422e43eb8b1a0d7c1f586110711029e01a801d05520ae445a85ef0be20bdc05388ce92cf072c28048b5803a0ae41b382bb080600d4154834d0c6a0f942408a8d12ce233c053857b1346177c51088b4919f01f44674967855228941d583d907b604b453a48b5916a281c03e891a916b24644b3812d00e60f6c45a830b062a2a1a053c04b014e0012546c481080600d42be85e1009a2a341674a9785ee279a2f5ca6d0bde17b42f885d50bbe0bdc15d82b9059e013426f836907f20bcc2df8a25089617ac30b42f3806a0bca54ac3bf05712a4e01a801d0afa1784025804d059a032411580e30b2a072c280838906c215ca548c31508b52a3e2018a8d882e066c21c4a8b876e0f6a544c58d06be0e22543c47903662692542c4f1150727041474a81805604c402d4a31803228c253fc37306f228b253ec11f1325275e535834c81f703ec076821c8a1f275c2bd444f88c2116c287844e94f710445034a7985e2256a53bc53307e60f7c18a845694eb14cc48c4a7387ce04f41998a6f069929c62c585f294df17b44d1865293a702644e94a6d87ce0d32535c5810be529a629983d894cf178c2f84a65876216fa531c32f12b92986226847a939f007419b82df0ca6273c15d4a5f89da07ba123c511048d289619a8a2494bb00ac1938a3e94b700e419b805e93cf007415c89e700950bce1d783ad003a0b7c166804b01920bca4f3c36713cd0bce15c82bb059a0b3c1b583f9134d00a61798028947f0bc451f438385e20e0a526c37f149928d60878a35021927de01e89f694b3088c2784a57836a2692000c001015d2806010803505be280231cc2e90c710006000804a940328c45008a198042286252ac5e90a35274601989d094a700640198a310afa15ec2cf89a313a1294609e8652949f0ddc526c2e50581274e1558039027a00144e94a4b805a0c9c1bb82f1058127de175863881fb06944fb40ef81fa03bc10e4a498b2618320e1c2b70de107060e081c304390b2e1c382ca948f0b041618a45881a2812521c3ef07b1051608781450bcd0d761ae838906e217d42fd447f88fe014a520c325147f0dfc1604a3d8b86180c1c48501075a0f2251dc3b1027a1684082447f8352023a215c47b0856) (ReplayFast.packedGroup 6 0xdec5a583ef076629a20d3c06d034d2d4e228824a951f17bc2f685f10baa0bdc5824865949620ba430c2dd10590df61b382c086eb0bc459041a786c20df41ba888d00e2203c429803505ba0cd406d860d146224dc2be857b05ee100c2ea85df0be22a345648993069a0d9c20b838707ca069a425c03505ba17bc2f685f10baa177c17b82bb15922a3c02641a7893a01c421c83a3034e03fc108821b0ed222221bec37510ca212c1be885a9097212c16e833510c228642eb85f1169a0d3256bc4030ed30fbc299832915ae29fc22b437d893a1dac3b485fa824f0ca4093437590fa0dd4443837d10ca1dac3b482be8e8b0bc421d437d803601c4170803505e20df4518804d10aa066c24e841108810df617882e1066a118c2bd82f70bbe17c45648a6d082e0df4445849d082210da1bec2f106f907ee20881fa889f074c033437d86ee0fbc25283a90742033c07f82050472284a1bac87d16a601c43a28747057f0c94208849d057e0dd41be844e96ab10445694b5380e220425a8c071101d0afe19282f1057d17ee29d862115460c542078a2d06e607e21b0c06d110d02761b0809d0bf60e223d3c7a70f4a08725a7c2f9087d2d361f3886296970dec0fc4b49819a0522093c53b024d273659789cc8c8700cc5184105827a190c082445585760ae4201836708a92d1e24e8b3489bf0cbc26f4b4588062d0e24e8b40967b081c59e4b418a66116259fc31f06770cec3184b3d840a073a59dc53315ad232619888c893fb100c4fe4b399656150a59bc52309992cd614f85350ad1283e1e5823f0a3209824d3c49d141d188624e8aec8bb3105c2ec454387c6288452d89a5031e150c4d3862096670a0423d4b2d807a2bda0ddc1bb16592c560f48b149663100c0d484a515a12cbe27d843e965b06f410e4b2b934a11a41f14b2983461102593c0c906b92c360f18b0c964b129429e4b2385d22c8625284408a7b0a7c0ed44bd896612f427c853c963f1fc416f875a9387270c50c450f8066143a23bc4f908ed2c6e27c8566808712941a08423163e010c58d81a2963f129458e4a23944604422cbc597069d2c6658c84e508812c76211843e963706f42a584769633110421f83fd082926b61bc89ac824f0edc09383de923304cc48c45e787ee159a127c27b049e179a58bc39107492c560f180c096270edc0884b1189ca1052587c41715912c36118821c961303c409480bc8b472c242d185ea96170d9c5464b0987620db408c83c88b37180c2cd8ac28bf3185c2fc8ac2820700d400e804d0b3a0b3c56580c902052c1e261854c85b30b4c21682d8960b0aa42ef82f30b19269e30080e886d70dac1b489a696070cc44aa45d9836611da2d9ca1906da046c2d985d89603124c21c463b868618ea29ec53d0ac52bfe1f3894e95fb01a44464afb870e0e92165c3a5082e0b2a57cc23f03612bde17c89b095eb04840874a3785f228da4edc53713b519363f9864d04fe0a2c2b247f3851209f42b2475d8eb21d7416f87f28eb30b8c16e875888bf0d0c22f4af38762045c1e44aa186562a82578c1a5084a10fa577c09f023e02fa4fcc3ef15dd197e1b6865e8a5f2bbc29789f895df0f7c1ee837913f10c56181831508b9117e27d84fd00820b6222ac32908b2115422f481f8762207a576c53b08b1289e1948a2695af0ca422b831507b10bfe17f8ad693270cd42ce4145813e05144c94aeb83c607941314ae983d207940874ae785ba0d3a3dec2dd0f792b9624c845a95c70fd41ad4a238776288a570c303062a117a1f0c37307c12b7e12f810904c92b762a881da93a70cdc4e94a4785e2291a2b9c01d0ae528ee08b8a3a81cf055407345c1865e170249bc2e3126d29de1948a76859b0cdc1664adb89a613c22c7c0190b1d059e1438166813b078404e49958042265256cc26f15590f8e19b83e2947f00bc51f4a4d805e2932540c32b15012ac612b8ab0858300b416040b389d202ca56bc30d08b92b561f283de95a712740fd457f8afe0d3a551c329154515fe2bf82ba95a30be42204acf84fa0732563c53b158d2b362e982ba8cbb00b432e4acb806a24ca306c60d14d92b2619782e115152b1e1db812707c128de077805293cf100c50549e38162005231cc0410c71275615889e28b27047c04f89e680030f9c171801d06da036c08d89d50b02164c0004115822a28da562c03514610b0e01682c285df10444ee42c3864a0bbc20882c2857f104415f4a4f8646293a537c33314de29b2543c32b150d2b0e50c80e2859b0b7c1664ac1805a0ddc1604abf866629b223ec02b00b50166092800f00b111de23e830d08ed2af6196805a9577142428e44d989b21f0a4e8c22f13a12ae61168502956f173432085028a1709cc28540e7818e089c07383ea950b135c5424ab589a213c2559c4dd03b92ac61188aaf89d207ba317c5cf0c5d2ab628384f29557172432d85409553196c27943c189a20f02553c2331369142e28584f2954b127c29a845c954714ec22e4aa1824a016a54fc3e706a1058608d816094d700d41708a6a953b08640d64a6b94d618d254dc00900b500de01b813f00bd143e287804a94d729ac0264583836a160a548c3031521151613c8544953305043294a9386620d3a082c3b1022e0412546c01d05c60ae24eec2f106ee277222ac329062a11541f04a8b806a))) (q (q (ReplayFast.packedGroup 6 0x103c2058b368cc71e74278448788d61504243862b0cc511f6097847c8f4f084c10281ac8f4b0ccc0828abe8f43296c53884de8f3f175454b4453806a1d3a182c30508a511f6196847c8f3b1f0424345218982130c1c882190851147e1198aae852f147c253852085270a5c0fb82928f3705f4153479989ae26dc45a430f86520c3a246c22709191e4e1558a2489930cb42644791845a2ad20b3c0cd02cd1e3e00087b48f17151c23a4787854a16f23c2c0330ecb06d448d474d9346177c2a1405980b221da082c5ef020a17b202cc05900f224d202cc059116621dc0368934866b102c19a450f805a1d4202cc877126a20ac019874d12be0ccc4b2807d0eca245c3c2878711be036c518860b0a1e0bdc47d813b0be229b402c89608f0f24d403e8917105625943b2874d12be00ac5408abd12c2047c53988fa8f0b24d403e8917105625943b2874d12be005c00c8abd11be047c54088fb14e625823c1c06d12a51e06178843e88a7114c523477f85d2010a3b6c01d05ee175c50182d48ecb1d344af87df0fba0b8c15f895a8e9f0cbc17089d685db0cf4318402f805e0bb23a6c877010224d23a5c391074d0c764e58a20850f0a1c0e642ed85da0dfc18e42438776090a187c533061d194629989e8899701cc00241058b3e268c08244c98a6a1842258c13d14b512360aa83ea874721d4427811910b10c9619485330c2107fe094809083d300043f2410383fe2b22010c32500421fa2022c1e303d216ea010c021000201f43bc402190120c943a68021008a040a0a5c2e91639040e3a78203041e06b408182e9090200741718001088210fc201842305761f442e9833113461db4328806b0f15040e3a7801d05c6080c10781ad09020004264810308521f443e3843908060aec2e989a30bbe2cac3c5806b0ed9040e226874f0976132c081838500020fdc101820f035a132c1088391074603543fb8035159624dc2bd84030bbe2c3c580410389020ca4299845c80430084022c76d0002078c0f4802b161100863a6804500021db4035814b00421d3c3e882a900020cc454985ef0bda17544d182b906ce19443c28a19088e1e442c683f1075612c2022c74d00422024246804480430074010874a808b202400081e503c61db4081812b0089040e3a685990fb2118c3a6874f065e2b9c2f785d505720aec2f882f70bda177c081448d86821134107820d09191d861948403143503e607c89e48ebf03e430d474d8ef201dc000432590120c943a6875e8ea30c943a8475f882228323a8c41114291d3601687788e930c9453d474584220e4230ec4110e89183632a86411169176e00e884a891b12344ae438387ce0084306836d05f6176a1b0c32f0c39011629a826280031f2c3c187b9000201143c941e786fe0b02098c1e503d22c4a022c1310ef201140f381230fb9079e09887a8808b01143d5413182621e0440281e70f4a01e43b28a7305c629743f641e780aa0ccc04c836114761d9401c802503ce1fe2098c20d0422083c101877902621e9c1b080790ec90d86305858f05b60b8c1b382c10fd904c6015813082170d24045400180021de2022c20d042207940f4814d021500063c187b90f9601e402287610e921d3400083830c161e441b0878e870701e43a480db003a0cb43bf83830f0e00cc2c1893713ce1eb23a6c74d0ebe2af43a88a81025e1f6a3a8c74d0ea11d7e01587518f3e0d843ce474d83ca07a43a88abd00561e145378a730276042c3a647518ea21d345398785025e1e3a3a8c11f0f411d361f3801d0f0e1e6c55f8a75005617bc06a85d516162c523a4c74906661d443af860d157e1d2c2f785ed0056167c4d18abd020a047c3a6475186c21d423b0c079008a052e1718760808b011416d8a2f0fd101163f4804506660cc43cc844d13f5011603c8761041e084403c802d00aa0ab44ec804500620cb40a587e1149e1e423f0ca6d0be20bdc5188a4d0f09052e107821100f200b402a82ad13b2011432e832d029629443f082f70be22afc40081250f511f860168055055a2764018832d146229343d0414b841e08440168055055a276402280310b0e268c17b85ed14622afc0a58a4d0f3d052e0168a4e826304c40a547538b321d4c17087e08b330b8c2cc47838ef201b43e5477f80022002330c6610bfa0e2a248c1bf068a1134248847883cf079c0f482af135d0e0e09283828ee3087c12086148edf137455d456f813228ea1c1c3b715d10d8609a853b15d50cd62078a268487027c1218af4858b13b426641a7823621ea002c06d10c601b40028b5082670d9c2018b3a813b103c48a400580da00140d382c5034e0d84099833505c20e0c2f685df132617c417b85ef006a028c1558a251116006c1d8804b0ade036404e438394da222a099c133000b001443e42c5864a0b12099c383034d0016036876f088e0b7c0d383350556221c3b881331112007416f8035055629b42f785ed0be2175400285df05ee078456484f5160904ce00e8133065214ec22a85d30bae16342f883ab15aa29023b8c77105be0cd44458a6d0bde17b42f882f70baa111c19a877e8ee3111c19a82ab0ee2174c2eb858d0be20eac52083e513b51dc6546836707de24623b7c06d10f2257c22382df066a21d43b78771151e29b23bfc77f0f062c1243cc1a7058e01c443c8329014a) (ReplayFast.packedGroup 6 0x1c1426887ed0dee13c4322862b0fd21c0c2a7870509a2155c375822909e218fc2f482b3056213ac4d987c30dbd1fb633586eb0e0a1c0c4e886450c7e18ac2da84190d9a1e443f4c701086e17d43efc46309091e4627687de844b1c0c2a984410d520894375855d0aae1c1438384d10f22141c31f85e90a361c12112c6a9045a154c11287050a9e1f46383826f0eeb2a0c2814225851a14643c887290ac619242e782250dbe145416281810d99154e381855f0ab2154c37587050e0e08a426887748f9f1c3c38182b70e4d1f2e33582b70ce11f260f184e909991b7636b86dd05660abc25b85410d6e118c23389970da91a1e34388b509e2135436746e984de09a437445bb855a002c15880110b760e12396c20b042e0a9a343c0b507af139c1eb44bf89ce18321ebc2ad05620f5c1c240ad815a1a1a237c46f097e1ce2237c46b08de1cb23ccc20d054d1dd6278863d0cb62b623b8c31306020ab41588457081e1f2414b476785660ab43b342c585660ac40f182c48e5313e42b144838c56120a2fac2b3055e17d2384c22f09e1089e11782270de51b9e26e84d10db1138e23784e28c4f064c567452f84520a542e6864109e21344269872881a30ac415780d0897f11a439941f18c52189c320865b0f221b0c0f8873c891f1b9c3b886d8844b0894243c269051d0ff613b848687c30a041fe4299803a298a11dc23b097d05960b28298844308844e4433d867a123a17dc02b15dd0a1e0e9828685e70bec1794303860614ba1d9c3b307c10e0e08d83828d5b1b9c0d786c28307060c35681870d450f4e3cc870881770ab415880bb07a61dd23e4c3bd07090ff61898311042e09ec1fe479f8e220adc39447138e0e1cac15b87128d371a6c15b869688631bfc21886a882d70a2c0b58b488f330adc38e47258e4a0adc386477589de0e12056c6d1015a1c223b7c66507091dae164872c803f0ab4157896b124223fc471801f1282274c03688b88ecf13b420a476586260c2413e8b328eaf0c04005805a8ccb002c00880bd073a030a238c2b3055e11c44cb41838302060c3694661801600343ab465980421f92306c4f90a1a2752302c023057511fe005800d08fd17de4d185df165517d60cb84288387070c376435187ce0d422dcc0c9045e26f427845b386e60f621b2c7750ed616cc3b342d3800e00241c6836506160b4a253c4a709e50226268850701110736102820700ca0734231853e8b1f2704135458d84fa07542bcc17713c114b642d852d10e9132e03a84ca84830904149437184aa26ea0e8c1d106e10426084824a850718343b7424782120a0c123426b84d60a3a028c4f5031e014229cc0230b2d14b608d884e86a30ccc0828350829303340a4452b89322d0228ec50909ad0dfe27e83a6816f03c41bf80b6861f0c3c24c851c81a303441c8451d813a29da168c4fd09f60b4228bc2a10a6a16f226dc3c30edd12fe066828b13390c5e1d9831706160cd2200c3130602100422e44ad84461e62254c5230a5a275224dc5470ac51006295853913a90fae3d389f4879700ac08f8abc87170cbc1708a6c86df048c32e42718bea17a4138836e8397072c31e84f1094e12a433085408397196c0e58541095a0e2a02fc33300be29c455f43c986da0aa41e486050c1216342eb844314122652053c6070b7e029c1e543c1836a0cfa1bec09f023e00ac3cf41018a1204021b8c237032606b219fc2e300661db42c3891a863f00744cf82d481c700cc2f689a30ec902a605480e3137e22d20a9c15307d5056e0ad83c08523057c148427984f203a455686010cc90a660848065028d091e129824683db136c0ee85b903da17dc32c837104e312b428e42578012043211ac2df151502e605c819580421ff205cc7cb01021de205bc2f113c902c6305837d0b1d015e25287cf094a126c02b4089878a147202bc0210f91014613a80c70af100fe0198936805f08d402c825704aa09c427680b10a2e05dc07f80b90fc2014405b808900ae0a643ef8b0d007e065420087d1012600bc19f8415063e18c2028c4fd097e13e41d087d100a215823f0c29f00b11f7e15682b30626105424c81a08fbb0ac4156830107be0e1228bc271046a03d44da43fd8a2e27520d0c2ad0602117420a41918f2208b40d0417b89aa13fa058c235016226d413840b18abe016414f827109da095411a80b7016205ec02d87d103220ff41cf843e82f7016414f817b01ea0fd404947d188fa197420a408981221f4404441a790ba069c42847db8fb623cc46847db822e046c4664191809e06440d647d981262bf4047427180b20a7c13889528fa30c8402d47c78542016221ec441133a10da183c025157909c602c82570879064618383010321040613881008f8309e455646818d021a0c00a405180a205dc1ac8092896f11ac271443d8932116213fc95f10520b844ac417f809e10f20b4c4b702fd05260b4827f02911ee6433800510bd1ed627c8560832b02dc4f14191832a0642143c19300ca0a1a3a7c23b14f2013c54e437d85b60df22cdc3210c6108ae197801d05be00d426f874f0bde17b42f885d50bbe0bdc15c859d009a0da4064822b0b360e220c8c1910029123e247835e8f5b12643ce42bd80460af23d5c057068a26aa26bc4d7116a1ea652a863e8f3b1e74516852d081e11623cec45b08ba)) (q (ReplayFast.packedGroup 6 0x54e15682b107de1dba084c54f0156033c27c801306020acc158830906b6042425f85310e4a0f4c1a5895e82130c24067830106b602ac00982ad05620abc108844107220424000875f0ea5042600982af0fe20b7c3ad804f074d02ce15982b10f9102ae05580b9016502b629a841481570acc158815303d602b42ab80590156042438784eb1366097a084c0ab02a602b415682b1095a0424051871109d60fbc1c24109819e054c05685570156042411188b50c92173c13588b50c92173c31f85e9095a028c15982ad055e056420a84eb0d7611cc21f81d3032605e4336848d0d2e01944e3415985660ac42078771046626cc28486e082130acc15686f50dda13ac45a84ad0c7e028c2f48771082902ae02c8153015a155c08480ab02b21bca055c153015a155c02c81090156056645a84ad0c7e0db42f482968157087c27080ab0cea05642e685cb0b6e17a40ee836d052d0566135828f0d8609b40b3869c8157087c27081eb083202ac2da81ed0482123c2e583c702aa09ac347869d02ca1b0a084c73b095a02ac33b82230dea07ac542826d0d3e2b7c0b540ad82a6033c0568569030209e435940ad819e15a40a981590e3e016445a863f0b6a088c26e81eb03ba02b4126851d0dc502b60518109015905660a980cf0ad20c24180835b02b21cd411185030c7e17a402c829f05420c4c18082b3001611740d087d909d6016c386824d09b61b920acc0cf06120c041ad80130696257c2b4829f04590426188810882a7033c0098301061205640b6855706b6054c36b86e70da21b641a584ff0c7e17a44af82a1053e0c4c180800b08ba1f6402d851b049a142436441538612033c180816d0aae0d6c189800b02a608c452f416d82b21e4436580cf0dae004c36c86e7045213c432485cf0c8a18ac31e861902da10bc36a823309560a3c24481fd05ba10720bcc1790e9d05b636c82b3055e10fc239816d0d6d08ce26882290aa505b626882290b1e13c20acc0cf09f20acc157873b0db60b140ac86f50a92151c114816d046611cc2fa86c50d6609ac4e08ab884671cec114873706260c043988767154a10fc4f686c508d209ac317848482db05b452f8233087d089e276820986260acc0d0416d89f20b142a382b3055e10a41038a5e82b3033c39b801306260c0400583090aae1c841ad834b12be054e14f82a104aa11740a9410989d61f72080c2270521033e2528088819b0ac41578a688167139430640898932254a009c0cd0df602243758703045202cc0098ab70525004e37587030452004c005800d002205740ac86810d2a0a2c28186490b9e121c36f8515021102ce37586fb0e0608a4009800b001a00442b280cf02ba05640af86810d2a19ac05982470d9a1a1c36f89c10c29033e383826f0e0608a414a85c90cb617343208703094e13c2054c2b3056214c402c408981121544044855b019e022406683010026002c006830900220d6c38181c70202078c101820d0d9a15e415382230cd6053c0b681730d2a1a0406380a8838f0c0400582590a6a0a840a9c05b0fb1040604487070e02033c080819102a62cbc0d7c4a912a5064615982af08c6119c4cb86fe82a708dc18982b305620c240a985310f621f4a0a9c27d0e061634153866b02da08bc28186950c7a196c2a2410181121c1c3808309019e0c4c15982ad0d7211ec23587d3095204042fa8b11086d04061568b18819f02240ea86b9049e06bc36f40898112033c0ea8430819f054c04480cd0aaa13e415982b1055e033c35c84730202151c31b8391042213342758436820302242aa80cf0d720abc15984730502071c0c9843e819f054c38280890e06134414080cf0af219ac384863d0b8a04040c282a682030c44009800b001a00440b681730d2a1a0408681010c4a1b7a0c2c2b1055e08241c840cf8e0a022438184d10aaa0c24066830106b61bec18982a1019e19ac384863f08ba17a4496894d07ce0a5a067c1530e0a0224381855506120334180835b0df60c4415780d5072a033c13c86f707b200bc35483c30d9a062c4a18949030a064401a893682a702242aa80cd050213e415982af02a61bfc23983a702ee02e421889e10802254a218c6b9053e06bc12286de82a702242aa815304f3075c116c3130602073622e895282a7105c0448555087d022606681530d521c14383850701121bfc3818561045a11c428186b90c7a09dc55440898e0a1c1c28386fb0026002c00680110e06158426881d909fe18f431f865b0bd2138c3e086b90d2a1fcc0b681cd054e142c04486df049a1a020a9c7050e0e066c0a9870108621c0c26889f30a0e138c3e0853f0d721a54231828682a703342408560819b1c0c0a98707044a08a411782230dd619ac366855d073a00bc38286f7019e033437c82790d2908963818707044a1bac2ae870509a2141c2a9c7a909e108963e8870282a70894381854f0aae1c1437584d1045213c432485cf0f86154c009800b001a00440ba816f0d02054c34a47c383a609ac35c4553844a1f0c38185530aae1bac114854f0e0a134415982b109e219242e787e90fda103c4d984870dbd1fb62a982250e06153c38285570dd6134411484f10c7e16d43f687e88fef176c2e047ed8ece1d3c36680a303b91fa638184d1045213c4322862b0fd11f0e3818553044a155c37582290a9e) (ReplayFast.packedGroup 6 0xc44574801105660ac408985311469044e1888011021a05bc180800b00b60f9400982db0a320fbc33283648213016427c82b3056202e429840f18306038615982ad162102b617c80128157048c55e4013819e0c4c18080e1039a004c5978089855a2c6405c84a8808b085c10684a8802702b40d5804f01c2022402280ab05620abc00980f1021213ac10a8b168027022402280ad0356297c02780e105660ab427284150a66004c2ae837f0752044c3cc84a8822705cc2dd4013808a0acc15684e5082a14cc28c8301061218c404480ad0356297c02780ab0806004c157856707ca065425484fd074a0d9c0a981130ff60b743fa411382260f3c30485d7057902b602280e1011202ac00982b3055a0abc3d3810909ca105429980ad0ace0fd43ae84a90406083c0d640ad8a3e1e9c1f5857902e602b2084c5630ac208dc3cd41018dda0db40a340f18ac615843cd820d07c1038605c83010626038422e84a901122cbc00982af03521d74040877281c303c40558045020202e4009831305660ac418480e10d621ad435784ed165e10fc266811f0ac6075423d86a108d6042208fc5050d5e1444352811f0aba075435586a106960ff208fc27305660abc0ed86a7132e08a42318aab051d040615982ad03ae2c442b140e1855a1ac458c80e081e3022402280ab06260acc1568309055e066c20a843f1632133c27585630ac205f40ea82a308f610a410c818901e20c4418082b1055e290c1c883a501fe011c03c85af0a5a04e434740f1855e066c15680ab16321584009800d07ea26c40b640ad8b762792044c0450156004c04480f10ac60a7c18983010612117410484cf09da13ac21784750202047c056870d0e6e1ce436b86c1095a11bc13b865e815b05743988733015a1b520aec31306021174184831308ea0574233810882bb0c2418984750d8e11bc4ab411f8c4e2bf40e8410986020c24157863103850406184831308ea0c0422e82af0e761cf439a872f0a0e119c28d81c30cae0d2424140f18112011418982b3165e03c425d81a081e302ac0448563053e0ac4180879d12a5038635986b50d4602b628384d68113011415982ad09ca02b202bc2b30562084410d8530808b01142518309008a0c0457140458156004c157804500ae02242b3849902d9022604480ab06260c0418485590882055423d81d308b6254a02bc0890aba022402b81770472156c220815503ae1d940e382a680af0dfc044855b0882075c02b81ae808b022402284fb086e156407840458172011c02281090112139c05582b3055a0ac400684cd0a0a1444080811f0ace12a429885250926129457e8385014603cc07a81ef0392051c37486ad08c218f4323865b0aea13cc39180e10cf1051e37984ad0d95047e084808909ce0acc15880b9099a0ab40c98525070904060448559001a022408483d1055a139c1588385136206a40d280f301460e741c982b3017213342828047008a02ac189800b061200440aa847b0aba186c254853115fa1f6451581ef023e051c0e2826701cf039c37986ef0cd2134c2dc40e78e7e040433a80e70d39040626984610c7a18fc32d85b503ba1b7202bc21105620abc3a540458212022427382b3055a0ac4022838507a2149402b80f1017226b2078c4fb02fe0dfa02bc08902120ab427382b1008a0e141e8871d01561c9c29283bd07ae1a2400982b3055e03c437885670452057402b8503099a191c3ac83e881e3042404482ad09ce0ac402283850a66156c22081d712a50116044800b01e2156c220843702aa075c11b84fb0eca071c1538173008a06ba078c01302be028c055810901121c9c39586f104de08a428186470c9215d42e780f10ce204042ac839302aa1c5423180c903960b7c07241018de21cac13781010e3903c61ce80f10ace12940bd415f814602ac08480890e4e011c0c986f1045207dc2ac871d0a06191c2ba80e101ea19c2070c15f01c107de39386f10452011c2208567009e19c41c985030e2a07ae32380c90aea03920c9c00d01e6022400580110ab611040aa804f03ae1d9455881c7017a05660b982a6811302ac0ac85650ac20764044415986260c040f5855f032605620f6c24d00b507ae00980ab0ac612644c282af05ba25fa0e1c98905ba26020c9c55f14a505ee049809109321e0a084c109093204240bcc4a512a505ae27e83a0821302ac38987cf00260c4c184810902d6070c114826f02aa118c3d88179056e2b6c31e865b0a82141405981870d9d05e613782290e1605ec31e865b0a8214140598a850da505ae08480ab0aba0c24180835b0626055423d81d5038e16341d44155888217d421b4109886e1f3c009879f09a202ac3898507088217d423181090e16146c32a864f0c82196c56d81f7089104263cf84d10a0e1ea40bd40ab832602ac0b587cf0026033c392810909f20acc1588441086e17d423181eb0d36155c2a381c3045209b405c852f099a055426781ed0cc6013c1a4817883db1f2c33641eb83260fd406880ab019e10dc220816b00260abc1d2804f0476166458f4193819e04240c9416b819e04240b581938ad209e405580cf088105ae0b583f5073a0fdc0bc807100f211fa0bcc0ab0626033c180810908ae004c157816d82da0b7c16e883682db20cc171897a82d7033c055810906260c040acc45712a5)))) (q (q (ReplayFast.packedGroup 6 0x4c11c831306220c24008842508f61d940ea858d02ce087404980eb080202b4088801e816b158c02d83a5018a028c005800d009e2cbc21f80b5084a1d9451b40b581ea013c03283ef07ee0acc15789970166004c2b182ad00f20a7c09c81a7017902ce00982ad127d02a615884a901e2126c4e240a3808a016c00982ad020203e40f4406580b60332022c05b0dee1c0c26a870100ca011427f80b90c7a275432d85050146183428887070dbe12dc13986b903221502051c01306260c0415680d300ca0acc1568415008a02e418082b10f39019638184cf09fe011403284b509ca02cc37e81870d990196009805b0e0a18fc2f484cf0dee09c41e3868300ca13b437e805909b2094436f40658e0a191431587030e021b3426b85090a0e1b7c38387df1421016e009806500b6133c27384eb09de1c1438186fd0d9a088c27886450c7e183c2f484090956146a02dc0650172016c15682b113aa02d41de8385014602a41ce87030cd608bc112822f05660ac4286855713661c1437586df09a209a4278815b0c7e1a0c2da80bb15661b32054c05b017202a407340fd80260ab44ba40e780ca1bec02d80b913aa02d400982ad0e0a0f1434180e707ce247c0b985bc81cf0314063c2ad002625b2062c30106122b8a05ac013055a02d41f78970816b131402d8013055a031405a84a912e502d600982ad127a02d44b940c586f61494032870506221f7415982b10e0615a42b0837113661b3414186de816b03c42b4406580260abc156896906020c24032839d06b6004c15680e7016a07a43308100816b1104275843f06020c241ce835b055e016c18982b313aa031c4e689970432081c1098a13016a03d406281a0816b05dc4ea831105660ac40068309002203fc05a80fd00ce0524121810f028a26cc2b040fd8eae022a073c301061201941ce835b00b60ac402781010f3a0c041848065073a0d6c02780e4818f0acc15883090a8e031c31685310b1a159a072c013055a03f2032c06501ca0e9c07384e709d615a40aa8437088210940c281d7035903f641782e112dd039e180830900ca0d6c072810100260abc15683a700b60acc15880e70a6209fa073c05b06020c241ad810113aa0abc2b480e70a4203f421f410180260ab415787530fc903f60eb823705620abc54e839081cb0c04184806506b6016c00982b3055a002c158800d00a61efc0d581a901ca03f420a86590f3903f602d82b1055e0554073839100160044108821500ae12fc0628a2b02b2159a073c2b1055e031c3a289d481cb0c040098313055a139c27580d388ae25d2063c54713d5031615682b109ce0e1429289d480cb0fbc032830106260ab4158838509ce13ac22b801312e9019600982ad07ea25b400982ad05c220b41708013055a0fd41fb81e900b60e044ea850501460e4c15982b1001a0c244d880c5032e17d4079842f035218b42a38065087a066413387650ac614c40fb8aaf01cd01960068011042a034c03281c4818b0b841898309023e040438c866f045e140c31e86470cb615d407280c5018e1a643c58505050e1af425b871b0a9203f2080c2e105921cbc339822f03d6140a02dc013055a0ac400682af09661f8c022805b070a04041bf83f50fce0b843aa89b103521f1208fc76b0e2d040615682b10966016c1c28045055e004c3f1830106120e7407a835b019f1d5417087e680b70ab400984f907de158429b87d6808b1c040098313055a0c2427d84f90f621bfc38384670fdd004e067810100260114180831308ae016c17c883e82130cbc26f8a67059d016e15780cf008a0404180831308ae25fc067804500b615a4009810907ca0b6c18083130202115c4c28113865e176c1a64101820210cc009410186020c2431881008213011402d801306ae15a2080c045044e0114009805b0ad2158c1cf842d086a0acc158823d020226cc2078245050a14540228013072e016c39483130612153423c810902ca0992084c1e5008a004c1cf805b001a004406981bb04ca092c0ba81230fb10406022805b04be0162052c5ef0baa181202dc04500b608b41808309053e18c4052405b8aaa016a078c3130602076422e405b80b61f844a940bd8cf61a3434986910cfa07c4235848480b7016c02283130602157c22e405b80261f1c022805b0ac2076417c817a815b0c0400581ec80b701141ac8560808b011417a8012808b016c0848045019e159a022c0450ab602f2022c0ad04b205cc0eb823712a6011415340bd815a09640b980b9017a1cb40d740bd8626042405c80ad02e6016c0098301017a116c29984a9085a1ffc3dd83090626075423d880310160f9c23786be817b03845588182815b016c08480bd0ace1f840568952817b05e4056c5350172051c254405b80b600440568013073e002c1cd80bf09d2078c15982b103ea07cc1058530815b016c12d80a580260c04157815280b7004c15780ad0aba15641cf839b00b60f54189830105660ac405e843508b6254c0e980b901e214c405240f1821212f412986ad100e040439f86e90ee902f602c853501e1016e009839f00b60e6c342867f0cce138411085b50c7e22d4347405b823e044c180800b002202f4293852500b60e8a0a9c0ad0149047e08f855d04ba01620a3c3010016016c3b9411f8226079415982b10496092410b85308227) (q (ReplayFast.packedGroup 6 0x282c201806d015a0b7419788c3014a1ef441c809f003a2b32013c027015b285c4b8408f81b6160a013c013011e009c26f83e5168e016204fc9a30bbe17dc4d2803707c628840c785288127007401a82dd065e17bc2f685f10baa177c17b8a8d057616745658a31080e2c9a013c2dd0bda17c44d182f7012611f404f8039004e28c452b883c813f205c56288948127258c52b88b0811f0d24002898c8077036c2294015802a00ec014893e807700541a48093142e24fa00ac013002a02b416e83490076008c44485c10bde17b42ea85df05760ae404783670806122c226832f00020d143d882f90c662bc421b80ef059500ee16e832d0046253c2e085ef0baa0aec2018a06804f0b74011832f0bde17b42ea89a30bbe0aec15c80371442101c1ae40158046004c4a783610176213400980ad129e0b742e085ef0baa0ae405980bb06ce17b42ef80f505f200544238afb144100560ef82dd0b8217bc2ea82b906ce02f401d8af7034a0be407980f5004e027c06080bf002a04840b481ee817b17042f7885707621e4a05dc36111b202d623e8058816721bc1b088ef06ce170419780f505f623dc0348105115902b64a788250026170424c85da8017002c19a40a98016289a00ac00b0029028e2a389ad1485004e431891100f2004a045c9f9060614944d683da8113029c2c240678b42041a009c0131041015e005844d065a1eac24583171439014e00d8035055617b400885ed00a6177c27a8ac8809f13ec23b4013925a004c027874900ad01960cd8374809f2444009892500ca006c02383490116127401a82e1037e0d142488a61082e2b242f085e50baa1604026819b03b61544027845880cb004c02bc0470692022c009891106921ee2009c0571496004a02bc013125a0c940058911093a0cac00d8925065e0b84000806500ce02241a7834d07ca24bc2fb85d30a56100c15d87b300ad022600d8035065e0b8415585ef0bda17c42ea89a30bbe004417b89a514b62b242ce804d031e09d406584f5033e08042e186010c4602242368a888113248c30b82ba80cf002c19782e1000222843c485db069a0f9429580578a66015c3ce406580da244202dc01b065e0b8415585ef0bda268c2ef85f7134a296c564859d14d606dc23681b90196067c05185be80a7006c01a832f05c20aac2f785ed0be2268c2ef82f7134a296c564859d009a063c13a80cb033e15b42e185a50c46106c1fd85bf0762050a009c013142e24b2009c9251222004c496846300a60cb45058403123e014600d8035065e0b8415d89370ba617742ef85811592167417e804c8027249448880530902006c01a832f05c20aac1a4805b002624844988005114e17dc089857b0ba6013415d82b90336100c1df8439082e2b242f085e50b7e162c23289a48027006c4888925006a0cbc1708013009a15f42bd82f70baa268c2ef85f100da0d340288b2b005e2282028c92311520aec2a182b880272444240801b124a0cbc170819f002601441a683e5125e06d419f8b351225014601a832f05c20aac2f785ed0be217544d185df00220bdc4d28a5b14ae2b242ce804b0196014449185951585004e48888a5002624ba02dc91d069224ac00288a305c201943b6858680a7006c01a82e1020618d453584170bde17b42f8819b033e175417b804b00ce12543c0849508c60b8419785df0b3a03244d1819b082e02240298921065a124430888a1134a016c0d98adc81132474494857f065a279a033c6350bda268c0448066814715b41d889fe81130d2450b8931000a295c453406785c20cbc31a85ed0bbe167401a85f105ee012c06489a30bde175408184f514d60aac1a4801100ca019c0028a570f260bcc450406780a6248a032c92b000a295c451405b806a268c2ef891b0bb22b2202bc3170b65014e2fc857e809f100c15d891e808b0aec2fb85d2805f175454a8792803f002c0168305064e01540df834506360c9c01682f1148e2664289842a801b0ea400683a680270d240028924802307842b5400d89d60d8a005c00b001a03f2005c0fd00160c4c180801106260c04572401188661172006c0130a6a0ab43ea87d70951002e0058013055a12644ba400b808a0314009806507ee00441cc830901a200340058067018e007c156882d08fe01e449f401f80260ab415782e112d1002e00581d30165002e15882af00ca0114008839104320e6427e80c501460acc005800d00a610fc22089cd08e600bc0ea80a901c2158a008c045018a019400f80110a9e0c4c180845d01ca0c4c180845d00260ab4157896a805f004c15682af104624ec1708938803f004402d83a505660abc027843f08e6016459280b28023016c1d2801f009e2cbc02d83a5003e013c0448010803f004402d83a5018a028c022801f01ee03ac02b802f00260ab415780cf0fc5015e189830902aa1ec406280a300ca0fdc189830902aa10f423d81c1037a024200fc2af055a031402280650026004402d83a501460fdc00f827e805f12a4070401f85660ac42988057041603fa008c05b074a031403283f70ac602d400f81d7012602443a7800b001a0c2400880eb005e030c4f780ad02921634033401f855e0ab40628045016a016c1d280130ac608e4051806507ee002c0088b2f087e007c4e6821901fe00bc061827f015b0a7c0978092803f) (ReplayFast.packedGroup 6 0xcac1f883df0a6e2a6c51a4023858e000403e8093058e00bc0008077004502661dc810e81270b1c0008077005e0b6c4cc82e10822209a01cc9a30bbe032a00bc2c7000201f447a8017029e02ca00bc02f14960b1c009802100fa0164049801712a600bc096806b0f1a0c3a00bc95300720264017812d055614ec4d48017127e27c422a409380fa024a017c2c7000201f40178951142e030c4b8802f805e0b1c03e8000807700641f3803a805f00bc4a940cf80ee0002017c2c7000200bc0128059019b04ac55e402f942e00ba061c2c701860002065ca5b134a0f8c5108275031e032c0a184af0b4903262e985df1592007401a85dd0b0201340c68933065e167406485f70a51030e03e894f00fa030a063c5850bc217bc59c87bc8187030c02382b5005d030e03e80771049024e04988d881670b1c000409b8a661ed4187402f858e0004049806b005e22aa04bc5d51432225a017c14f127e209400e809714ae1614017822a812f014c3de84850c5217f446c8a1906da174c2b985df012e026c1c48a20814704bc32e4093858e000403e802b058e00040948abd12a5023e2218a6480e323d453e88d880470b844304015911a00a44074005888e2992000c01500460014000805780ae2232002c0a3000a008c00a801300e2024c43f8323133628fc408885505c2006c0474093802a008c05180050002024c177849d00ba0d244388aa306320332038c0711121028e0028023002a004c1de80a3112202cc0228811166221b2051c88f008a2d14435409f893202f2049c2ef10d101c61778880800b008c42480230692223c002886a80630fbc24c80c080470054038801300622a0401180930002015e245853307de1ed404f402388c60b7402b80c700460f9447680c3107e009417c80a306ce0ae42e989a309622a8448440a3950e0e844848387063a12c202bc4630002015c06380bf09020f9405180c5804a26a402c40bd8ed202740fc40a38ec614cc04fc76913d6102c04e8547135a07e202bc46301861e8c063848b15ae027a018c03100ae024e525897480af000452580c5116d00c60098001150200c402b806d00f2206202bc02312a60cac000848b01260f9402b80690f2a14cc06089eb0816027405140578ec6015c40c40938916113416e84df0bde17543b082ba806300c405e8783118d00c61de803101261ef424083e5006a0b744a980cf0afa28c446c40cf80461754546813305750316226848b00ae0d143d840c380720b7451880db0afa15ec49b85d50e9a243a038c015002601c406780d10186031401c82e11502034c3058a310af60bdc2fb85f106a6037c09283e5076e277c4ba40df949623fa069ca4b11c503460388013131e254c03c83bd107e02ce022840705ba00e404984df0f7a17dc2bd85d314622b2c54680d902ae02ca05fc2dd065e14e43de80bf0e9a17b2067c01500e2017402a80010692033629983ef09321ed41a38569018215841408b070015011601182dd008a02fa063c2dd0072008c3d084df021204fc2f785ed0baa268c2ef82b9057626945108405031e14044dc841a818314cc3da876880e301c406040c590ca266c4ba40c3949625e2060c8c70692254c002898e817f0cbc16e80230afd02f61f785330656127c18a845d0f6a29fc1ec407180020fbc299832b093215a42b087b505021534261879c8063024c26f402780e221aa00ac015111a009c03c8952804f004c4c58027006220fa056c36f00b100c61c585ed134626942ef8ac9031e13d4170832f0b3a17c417b85ef0c0e29bc09f814100720f9c155801b05aa28cc008819f02a228f2013c013004e262c018883e814b0d9c5794031806a0b841c585f105ee28c40188975064e01b402fca3f113100de51f88f08063236c52e8940804f0cbc00982dd004e0f9c2e085ef0bda17544d185df014a00e402f89a5006e0f8c5108141031e13d4018883e814b004c0138953014a02b4036881a815b12543fb8012814b0d24052881b000a210a052c5c10bde175416e802305720cbc05284050be20bdc2f685df06c20f9c1a4803508a62b242ce804d01aa03640ce80ac8177112c2df40ad89ea0d9c15585010bfe187c20d80050f2e22641b582fb088a299444f40278026254c01380ac813f273c0ab803e804f0b7401c802709be1ef4011832f1076027c2bd85d314622b2c15c82bb01b2055c20380b394b60d742c385e3059902b603688c280630aac00e8453151a004451c80e8804f024c41d4015802a009c0598013005201e443e849d035201c403c832f05ba0d842e0802305f202b4018803915ee2112059c015004e02cc00980bb000202f43a382bf101902f624e82e1006a0e2c2f685f10bbe0bdc5648417003601340cd861d10f902ee0098027002a02cc1f3880f05ba127408940a585ba02942e040b38026127450b806d016620b419683e7065e0aac1708035071617bc2f685f11346177c17b8ac90b3a28c427a801b08a6013406f80d9033a02ec02f8a99002205442e180a70c060eb41c440bb912611f445740b3865a0cbc15582dd06c217042f785ed0baa268c2ef87f700460aec15c8403080a116c2218a65016600e401b83e3144200442df84f5075e0daa059c81307962052013c015004e01e444440ad8bde17b42ea85df057627f41674027802a2224009832d004e))) (q (q (ReplayFast.packedGroup 6 0x2c8a002c88d018e0162001c005127e000c002803900020bbc4a34003800a000c4a74005802e20b400b80050019005e0018017005a02e4021801b00da005a00dc0170006006c016c0e71496000450b897c8037005c00180b9005a013c4bb801b024a0edc0258974803701f454080b7116e0cc4329858705ee006c48f803305d2238406d8049033625d424e8b2f0192256a029c49d00c9013e4b8802d805a293c027850f1189013e03e80ad005a293c02780530162143c4834053805a293c1938a4d0a1e23aa027c02d149e143c494403b893e17ea00bc01710f900160018039017200144c5403789fa0382002c41105ca269c16882be8007000c00280d2803f12640464005800a000c49f40058006254c287886a80070014001800d800220c2001c003000a203c287883e800b000c002800d00da005c001400d801a005c00f805900fa0dbc01d83e705ca0b041b383270a1e017c44f801901b600da01dc50f114d007e00b800d00660cc403e805906de028c287801f0a1e24b200fc9090ade23b200bc05916aa2232006c0170996003200bc00d00da220a006c00d0026000400f849d142e005a00fc00105e222f444281e711ca02c40568900801b0004006807d093a005e0fd8872801b01f44424005800a0034036888e801b000c00285d10006001400080b9037e1254027801f110500160018005111e005c05c83f7092e0a9458d82f10bce152c2a3803b081a003407680fb034610943c0403b892e0a942f385470a960bc41fb8b1b165210dc076841f01bd005e002810a801f000402188ba800b01f4002800f002e004c01d80cf126100ee02d8012802f0f9c00b83330f4a294416d85850582181c052401780020d2400b803b119615c444d400f805a0d240298013001e011c4964053869202c40298047118d014e00088bf07ce006406d82e505820d9c01bcaf314920452002c0b9000a00040168349006e014c4814037806e1d444864037808e2422002c0050692000401b805313020f2c473405b864e0d240238a4d11a900de016832700861d4401b403b864e0d240238a4d113100161a48005002600ec0298a171301014e023897e802f22fc02388bc801f1d444984005805a010c3a8898e800720b443e807d10fa01b448f80b910fa03ac0078331002e22dc01988f9019a28ec2c280030009005e00783e70662005c23e812f117223fc01980cd076204f408b858500a6058c0338607051a283a00bc00f07ce0cc43ed88b70066005c47188cd065a03341d88a3b093a022200bc033066215bc47e400f80da003c4898017079625d200bc8b7001e25d419683e7088e1e140da85850b121f5c46e85b10b561eb40d881610972131c050823f002d003e2318123014e1204068800f1242111c3c281b5079614d4569858500b616c457c400f88c6029c24080d10246000419884470f0a06d42c289a30b6217b40d88a6d047e0b6c077896b0fc60cb400780990f5903be0918975001e043c18583bb07722a4416889c481a3048c45c83cb0a6a2b4c14f8265136a2a9c59e829c814f029c4508785134617b406840a782460cc454f85f30b5a17b44d185ef07ce1e1445c832d0796003c449811b02c204ec086849d07561a2c05340d186622a4c54f80d080870d0417482d1008503ae05c80ea8113000c04440eb81ce25dc3f5877e81d30004441407780ee21aa073c00112d1039619988c881c313ec16b403981720b9c191803881bf28144f240c385d2108c0a584370336100c06140d380022512068c91f05c6208201cc3ef13ba0ddc527840d082600e40b582d30999033e2b888d680cb2a0429d8aa315da04d402d806516a5033619c8a50819704d41838090819301541948aa30a7604d418683b300161162017c11d005d03061f780c080730ed401c40c78932145a061c2e3063d02fe27b836a81770aa44e140b7916e247c09e88fc81672bfc4884093871a0e9a046c093143e158a045c05b0496019602d820504f626d4132405b84c6098411889b4808f011c264805880af00ac0ff8abc809b0f9c4104047809a011c31c808d0916108c4c881d305d210fa023c9f7008d014e2d485a70b3e268c3d74047808e013403c894480a30f9c09e85a2809b220c023c047099200044af404b86521942023c001110d011622889ac80731494521403586522b1a011c3af0175005e09d8a228003022c17082c70002053c0118017065e0aac05980350eee1dec01c8045111208ac05f848500a203243148405080e2a341b483bf018e02ec2e34045816600d400b80230072223c05c80568073005c022888d08062b4c02c40358166022c00d803505c20b1c000814f0046005c197804710fa22243be805b111e014c24a834d07ca0bc415287870bce02dc28c854710a6012c2be857b0c0e177c01c859d02320ec41c383cd06ce0e82025c2f10172012c061804c80b7005c3bd8777003600d4170832f00b60d3c2fb888d0af6104403240c381aa066c4f28a4506e90196032804c808f005c43e8017058e000405c83f306461df44ee837705e2011a059c023058e000403980171091022e01182c70002005c041880e808f1034023808a8127148c2b1404782e22792011c01710d500560238014802f0b1c067801705c20b7441682db1582008a017c0cd02de095a00bc2c70002008c00b8125076e) (ReplayFast.packedGroup 6 0x14cc17f4005801200040028081129d002e0058952801b00242cd8000801700040408009911a00240028888801300044358087001221ac02e802d0019002600082f5000221ac25083ed010e0d7c185830d154600241bd813700950026000886b09420fb41af830b03f1000600b801f000a006c005832d0012000429d847d00220fc41ef83b501162b82004c00900161e3c0108031013a012a004c05d0012053c0658000801704d4000400981720032002c0050012020400280090642002c19d89448017002c00280090642003c49f82f5094618c403d830b104a00bc500813b027a01c2007c009000a0b0c4a9400b8012002c03f800480170024002808112210026446886b004a223c0028009010e218a004c00911061ddc3be877906720014042880f14ae16142c382f70bc6002c15f887c80171754155801d05be00d411a82cd0532008c15c83f901b202fa004cb3f000b005c003807d0052002c007802b001217ac0024009801206d419c8026801f000400a800700f200a4007800b0012111c0da82a90672046c1b68013006601842c2864b0031003e1b7800e8053007c23e80008033006406d8028806b0b7c15d40298b6216440578095036208fc014810e80130094004402f85be0cdc00e8653139e259c2c384030336178c01a843a804b00bc023803705ea009201bc02f07ea011a017c01f005e223201ac417046900be19082ec805700ac00a402d842208340a68130805704f4002402982460002013c9a100c5009619e8046800300044af402180021eda00fc0011309006e0008982802f000444340158002249a009c0011069003e000896c8017000447440098002261a003c00112950016000890480072304000c003000a01a403c80011155001600180271092000600080050012001c005886b016a000c012800911b20144014400b8002002c4a74007800e0006001800900f206a400a8481169e000402e8349008e220c213801b00b1002e00a8481000a017400480210692011c00981df0a660fbc06087b5002e003c00f834706e6002a00bc01310d500560018005002a005c43580250012253c1a8802991ea02ac02c4017802a21ac0628002802b00140098003001201e40a7805d0692011c00a849d03522cb45a78ad1084e005c00dc29f0a7a14d40e782890ac5005e09c852d14521d0c0c08740802b000c03c80e880270024010800c801f000c004832d007a0bac01b8021002e027a002c00512220014001807910c500264a9800300f22232003c93f000600a44a9800300f20052002c003010601da001c003000e001441f4007800e00040028830800f001c1a480470055001e0098349001201644d480070036003c01a812700220e4c048853b0c42127417f82d8801f004c004805900a6003a00dc01300da003a004c013000a003c02c801b107200b423e8331065a00141a48047009a127401780ab0246002440e811b07920eac0878a11053e14d42b1402f800a0134198832d103e207408d83c8805b0014410402b800a210200fc533003d0036194800c8037003c03e8013800a203a008c3b7005e049a007c825000b003c0028952801f0014008800f00260d2400180471606006c048401f87de03040fc87b50139006e299801d05c602e409683f307ba0d9c2cb84810135004e00280030022003c24c8001128a14cc02a8349008e2c0c05c845f0686004c1b38a8d0bae17c452083e506f20dcc3268561015213042a640138a660ca400e82e308b2100c15d85d70be229041f2831507b100460028953000a253c1a480470022001400182e301662c0c52085ef0baa286446c80b5001d00460088005129d00460028953029e003c0028003003a0b8c1548349008e2c0c0358013115600cc00d88d91432174c2ee89a300221604329891b14660b540c5827501ba035c3e68576803700cc58182e312aa236450c836d119e02ec2e984650c25004e1a4800500ad003e002886a801b127c2998b4307de117418a87b507b20ffc0224005800a01b40064005800a02e4006800f00260cac3ca849d017a005e1b987ac8027231c007c00d000a000c0078a810026005c06d8b45007d005e1a48047078223ba009c07d0692011c1e0892e801f00340028003001e2a04171801d11da036c321860b14ea15f41f285d505720d9c5438908801f003403e892c801b001405c888d0efa00ec02c4005800a01b4009800d0172003a009c00d000600041a4804712fe1254061400d801a0014001801301ca0b8c463801700fa006c04b85ee802f0074171807d0796006c24f8016803729b44524017865a0aa42f785d50576100c22d808f1139004e0068005000601f4009892f00660b8c1c187a5157e242c2f785f106fa23ba009c00305c602e400d8017065a02d44698013003a0ccc1718a190bba175c2c085f10f7628cc52082e90f5a03541f28092803700cc171892d0f4a2afc48485ef0be2175417b801b070623b200dc02b0b25005e0718abe801b230c00183c11319001600280010172010c4414005800a000c05c8889111a0034447800111060cc400e82e308be01041a1863b05d2109c2108a59169a0e3c1c68a410bde175415d8403093a2c8414d8b29089e0a2c00f400d80e6001644780e91092000c4448005066200741718b4d148217bc2f885d505ee0aec16a84030336)) (q (ReplayFast.packedGroup 1 0x21ac000c0010012005a000c07500060002004c06d00050016037800380060204002400180022122001c0010005001645580018002002c002800d06aa) (ReplayFast.packedGroup 0 0x80050005000600080068007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16330 : (runProg 6 (evenMask 217) (s16330,get4 s16330 0) p16330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h38 h47 h52 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u18 Z1096 18) 21) 22)
  have u30 := (R u22 (R u21 (R u18 Z1100 18) 21) 22)
  have u6 := (R u22 (R u21 (R u18 Z1101 18) 21) 22)
  have u54 := (R u22 (R u21 (R u18 Z1102 18) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16330 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6654 u47 47) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z1377 27),(R u121 Z2523 121),Z3722⟩,⟨⟨(R u72 Z395 72),(R Z6999 u6 6),(R u72 Z395 72),(R u72 Z395 72)⟩,(R u91 Z1586 91),Z2859,Z4150⟩,⟨⟨Z621,(R Z7367 u54 54),Z621,Z621⟩,(R u101 Z1890 101),(R (R Z3076 u44 44) u52 52),Z4576⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z7794 u54 54),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,(R u108 Z2159 108),Z3359,(R (R Z6090 u6 6) u54 54)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6788 u47 47) u111 111),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1397 27),(R u116 Z2623 116),Z3791⟩,⟨⟨(R u65 Z450 65),Z7072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u128 Z1648 128),Z2901,Z4260⟩,⟨⟨Z703,(R Z7450 u54 54),Z703,Z703⟩,(R u101 Z1935 101),(R (R (R Z3184 u30 30) u54 54) u64 64),Z4668⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R u108 Z2270 108) u124 124),Z3446,(R (R Z6214 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6876 u47 47) u111 111),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1470 u30 30),(R (R u116 Z2699 116) u124 124),Z3860⟩,⟨⟨Z509,(R (R Z7147 u47 47) u111 111),Z509,Z509⟩,Z1760,(R u121 Z2939 121),Z4408⟩,⟨⟨Z732,(R (R Z7649 u24 24) u54 54),Z732,Z732⟩,(R u101 Z1996 101),(R Z3233 u64 64),Z5084⟩,⟨Z1193,Z2332,Z3578,(R (R Z6451 u24 24) u30 30)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z6940 u6 6),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R Z1550 u86 86),(R Z2805 u86 86),Z3883⟩,⟨⟨(R Z587 u44 44),(R (R Z7252 u47 47) u111 111),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1825,(R u57 Z2956 57),Z4480⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7718 u30 30) u47 47) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u57 Z2080 57),(R u128 (R Z3311 u124 124) 128),(R (R Z6010 u47 47) u111 111)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2380,Z3644,Z6534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6678 u47 47) u54 54) u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1381 91),(R (R Z2562 u52 52) u54 54),Z3745⟩,⟨⟨(R u72 Z400 72),(R (R (R Z7022 u6 6) u47 47) u111 111),(R u72 Z400 72),(R u72 Z400 72)⟩,(R u91 Z1597 91),(R (R (R (R Z2885 u24 24) u52 52) u54 54) u64 64),Z4168⟩,⟨⟨Z647,(R (R (R Z7389 u47 47) u54 54) u111 111),Z647,Z647⟩,(R u101 Z1894 101),(R u57 Z3112 57),Z4596⟩,⟨⟨Z936,(R Z7815 u54 54),Z936,Z936⟩,(R (R Z2193 u44 44) u47 47),Z3386,Z6112⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6829 u30 30),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1401 27),Z2646,Z3828⟩,⟨⟨Z471,Z7080,Z471,Z471⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2917 57),Z4276⟩,⟨⟨Z708,(R Z7476 u54 54),Z708,Z708⟩,(R u101 Z1939 101),Z3192,Z4688⟩,⟨(R u116 Z1034 116),(R (R u108 Z2275 108) u124 124),Z3470,(R (R Z6274 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6896 u6 6) u47 47) u111 111),(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1498 u85 85),(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨⟨(R u27 Z522 27),(R (R Z7165 u47 47) u111 111),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1773,(R u121 Z2943 121),Z4424⟩,⟨⟨(R Z773 u111 111),(R Z7661 u24 24),(R Z773 u111 111),(R Z773 u111 111)⟩,Z2011,(R u128 Z3241 128),Z5958⟩,⟨(R Z1197 u85 85),(R Z2351 u38 38),Z3614,(R Z6462 u24 24)⟩⟩,⟨⟨⟨(R u72 Z380 72),(R (R Z6972 u6 6) u24 24),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u27 Z1554 27),Z2813,Z4080⟩,⟨⟨(R Z591 u44 44),(R (R Z7267 u47 47) u111 111),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2979 121),Z4512⟩,⟨⟨Z809,(R (R Z7736 u47 47) u111 111),Z809,Z809⟩,Z2122,(R u128 (R Z3316 u124 124) 128),(R Z6042 u6 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z2457 u44 44) u47 47),Z3663,(R (R Z6550 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6728 u6 6) u54 54),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1385 91),(R u116 Z2579 116),Z3760⟩,⟨⟨(R u72 Z404 72),(R (R Z7034 u6 6) u54 54),(R u72 Z404 72),(R u72 Z404 72)⟩,(R (R Z1629 u30 30) u64 64),Z2889,Z4184⟩,⟨⟨Z670,(R (R (R Z7429 u24 24) u47 47) u111 111),Z670,Z670⟩,(R u101 Z1898 101),(R u121 Z3138 121),Z4616⟩,⟨(R u91 Z964 91),(R Z2222 u111 111),Z3413,Z6146⟩⟩,⟨⟨⟨Z88,(R (R Z6851 u47 47) u111 111),Z88,Z88⟩,(R u91 Z1421 91),(R u116 Z2680 116),Z3835⟩,⟨⟨Z488,(R Z7122 u30 30),Z488,Z488⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2929 57),(R Z4304 u124 124)⟩,⟨⟨Z715,(R Z7486 u54 54),Z715,Z715⟩,(R u37 Z1961 37),(R u128 Z3197 128),Z4704⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u37 Z2285 37),Z3519,(R Z6308 u30 30)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z6907 u6 6),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1532,(R u101 Z2734 101),Z3874⟩,⟨⟨(R u91 Z557 91),Z7192,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1812,(R u57 Z2947 57),Z4444⟩,⟨⟨Z778,(R (R Z7675 u24 24) u54 54),Z778,Z778⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3294 128),(R Z5986 u30 30)⟩,⟨Z1232,Z2367,Z3620,(R Z6486 u24 24)⟩⟩,⟨⟨⟨(R u72 Z385 72),(R (R Z6982 u6 6) u30 30),(R u72 Z385 72),(R u72 Z385 72)⟩,(R u27 Z1565 27),Z2839,Z4100⟩,⟨⟨(R u108 Z604 108),(R Z7290 u54 54),(R u108 Z604 108),(R u108 Z604 108)⟩,(R u116 (R u108 Z1858 108) 116),(R u57 (R u27 Z3003 27) 57),Z4532⟩,⟨⟨(R u72 Z814 72),(R (R Z7754 u47 47) u111 111),(R u72 Z814 72),(R u72 Z814 72)⟩,(R Z2140 u44 44),Z3326,(R (R Z6059 u6 6) u30 30)⟩,⟨Z1356,(R u108 Z2474 108),Z3691,Z6570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6743 u47 47) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1390 91),Z2606,Z3784⟩,⟨⟨(R u1 Z411 1),(R Z7050 u54 54),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u128 Z1636 128),(R u128 (R u116 Z2896 116) 128),Z4224⟩,⟨⟨Z678,(R (R Z7441 u30 30) u54 54),Z678,Z678⟩,(R u101 Z1903 101),Z3158,(R Z4640 u124 124)⟩,⟨(R u91 Z980 91),(R u108 Z2256 108),Z3437,Z6162⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6869 u47 47) u111 111),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1426 91),(R (R u116 Z2695 116) u124 124),Z3848⟩,⟨⟨Z501,(R Z7134 u54 54),Z501,Z501⟩,(R Z1734 u38 38),(R u121 Z2933 121),Z4384⟩,⟨⟨Z723,(R Z7643 u24 24),Z723,Z723⟩,(R u37 Z1974 37),Z3202,Z4720⟩,⟨Z1168,(R u101 Z2320 101),Z3569,(R (R Z6330 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6921 u6 6) u30 30),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1542,(R Z2801 u86 86),Z3879⟩,⟨⟨Z570,(R (R (R Z7233 u24 24) u47 47) u111 111),Z570,Z570⟩,Z1817,(R u57 Z2951 57),(R Z4460 u124 124)⟩,⟨⟨Z787,(R Z7688 u30 30),Z787,Z787⟩,(R u72 Z2056 72),(R u128 Z3304 128),Z5996⟩,⟨(R u72 Z1247 72),Z2376,Z3637,(R Z6498 u30 30)⟩⟩,⟨⟨⟨(R u72 Z391 72),(R (R (R Z6989 u6 6) u30 30) u54 54),(R u72 Z391 72),(R u72 Z391 72)⟩,(R u27 Z1572 27),Z2855,Z4120⟩,⟨⟨(R u108 Z609 108),(R Z7343 u30 30),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 (R u91 Z3038 91) 121),Z4560⟩,⟨⟨(R u72 Z821 72),(R Z7766 u54 54),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u108 Z2155 108),Z3341,(R (R (R Z6082 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z1365 27),(R u57 Z2490 57),Z3716,(R Z6590 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6656 u47 47) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1378 91),Z2541,Z3724⟩,⟨⟨(R u72 Z396 72),(R (R (R Z7004 u6 6) u47 47) u111 111),(R u72 Z396 72),(R u72 Z396 72)⟩,(R u91 Z1591 91),(R (R (R Z2880 u52 52) u54 54) u64 64),Z4152⟩,⟨⟨Z637,Z7368,Z637,Z637⟩,(R u101 Z1891 101),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4580 u124 124)⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R (R Z7803 u47 47) u111 111),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,Z2161,Z3382,(R (R Z6091 u6 6) u54 54)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z6819 u24 24),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u27 Z1398 27),(R u116 Z2626 116),Z3792⟩,⟨⟨Z459,Z7076,Z459,Z459⟩,(R u128 Z1650 128),(R u128 (R u116 Z2902 116) 128),Z4264⟩,⟨⟨Z705,Z7451,Z705,Z705⟩,(R u101 Z1936 101),(R u128 Z3186 128),Z4672⟩,⟨(R u116 Z1022 116),(R (R u108 Z2272 108) u124 124),Z3449,(R (R Z6216 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6881 u54 54),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1483,Z2700,Z3861⟩,⟨⟨Z510,(R (R Z7158 u47 47) u111 111),Z510,Z510⟩,Z1761,(R u121 Z2940 121),(R Z4412 u124 124)⟩,⟨⟨(R Z747 u47 47),(R Z7654 u24 24),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u101 Z1997 101),(R (R Z3234 u47 47) u64 64),Z5123⟩,⟨Z1194,Z2341,Z3579,(R (R Z6452 u24 24) u30 30)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z6941 u6 6) u47 47) u111 111),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R Z1551 u86 86),Z2806,Z3884⟩,⟨⟨(R Z588 u44 44),(R Z7254 u54 54),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1831,Z2972,Z4488⟩,⟨⟨(R Z801 u8 8),(R Z7721 u30 30),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u121 Z2093 121),(R u128 (R Z3312 u124 124) 128),(R (R Z6012 u47 47) u111 111)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2381,Z3645,Z6536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6684 u47 47) u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1382 91),(R u116 Z2568 116),Z3746⟩,⟨⟨(R u72 Z401 72),(R (R Z7024 u6 6) u54 54),(R u72 Z401 72),(R u72 Z401 72)⟩,(R u91 Z1598 91),(R u116 Z2886 116),Z4175⟩,⟨⟨Z665,(R (R Z7390 u47 47) u111 111),Z665,Z665⟩,(R u101 Z1895 101),(R u57 Z3118 57),Z4600⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7834 u47 47) u54 54) u111 111),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2194 u44 44),Z3390,(R Z6122 u24 24)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z6834 u30 30) u47 47) u111 111),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1402 27),(R u116 Z2674 116),Z3829⟩,⟨⟨Z475,(R (R (R Z7113 u24 24) u47 47) u111 111),Z475,Z475⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z4288⟩,⟨⟨Z711,Z7477,Z711,Z711⟩,(R u101 Z1940 101),Z3193,Z4692⟩,⟨(R u116 Z1035 116),Z2276,Z3472,(R Z6282 u54 54)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6902 u6 6),(R Z163 u8 8),(R Z163 u8 8)⟩,(R Z1499 u85 85),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨⟨(R u27 Z531 27),(R Z7170 u54 54),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1786,(R u121 Z2944 121),Z4428⟩,⟨⟨(R Z774 u111 111),(R (R (R Z7662 u24 24) u47 47) u111 111),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2028,(R u128 Z3246 128),Z5962⟩,⟨(R Z1198 u85 85),(R Z2353 u38 38),Z3615,(R (R (R Z6474 u24 24) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z381 72),(R (R (R (R Z6977 u6 6) u24 24) u47 47) u111 111),(R u72 Z381 72),(R u72 Z381 72)⟩,(R u27 Z1558 27),Z2815,Z4084⟩,⟨⟨(R u108 Z595 108),(R Z7280 u54 54),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u116 Z1854 116),(R u121 Z2980 121),Z4516⟩,⟨⟨Z810,(R Z7738 u54 54),Z810,Z810⟩,Z2134,Z3317,(R Z6044 u6 6)⟩,⟨Z1307,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3665,(R (R Z6552 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6731,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1387 91),(R u116 Z2581 116),Z3762⟩,⟨⟨(R u72 Z405 72),Z7043,(R u72 Z405 72),(R u72 Z405 72)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),(R u128 (R u116 Z2890 116) 128),Z4188⟩,⟨⟨Z671,(R Z7434 u30 30),Z671,Z671⟩,(R u101 Z1899 101),(R u121 Z3143 121),Z4620⟩,⟨(R u91 Z967 91),(R u108 Z2250 108),Z3420,(R (R Z6150 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6853 u54 54),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1422 91),(R u116 Z2685 116),Z3837⟩,⟨⟨Z497,(R (R (R Z7123 u30 30) u47 47) u111 111),Z497,Z497⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2930 121),Z4308⟩,⟨⟨Z716,(R (R Z7637 u24 24) u30 30),Z716,Z716⟩,(R u37 Z1962 37),(R u128 Z3198 128),Z4708⟩,⟨Z1148,(R u101 Z2307 101),Z3524,Z6312⟩⟩,⟨⟨⟨Z191,(R (R (R Z6912 u6 6) u47 47) u111 111),Z191,Z191⟩,Z1536,(R u101 Z2740 101),Z3875⟩,⟨⟨Z560,(R (R Z7197 u47 47) u111 111),Z560,Z560⟩,Z1813,(R u57 Z2948 57),Z4448⟩,⟨⟨Z780,(R (R (R (R Z7679 u24 24) u47 47) u54 54) u111 111),Z780,Z780⟩,(R (R Z2037 u8 8) u38 38),(R u128 Z3298 128),Z5990⟩,⟨(R u72 Z1233 72),Z2368,Z3632,(R Z6488 u24 24)⟩⟩,⟨⟨⟨(R u72 Z387 72),(R (R Z6983 u6 6) u30 30),(R u72 Z387 72),(R u72 Z387 72)⟩,(R u27 Z1566 27),Z2850,Z4104⟩,⟨⟨Z605,Z7297,Z605,Z605⟩,(R u116 Z1860 116),(R u57 (R u27 Z3012 27) 57),(R Z4544 u124 124)⟩,⟨⟨(R u72 Z817 72),(R Z7756 u54 54),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u108 Z2144 108),Z3327,(R (R Z6060 u6 6) u30 30)⟩,⟨(R Z1357 u82 82),(R u128 Z2477 128),Z3696,Z6572⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z6745 u54 54),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u91 Z1392 91),(R Z2616 u52 52),Z3786⟩,⟨⟨(R u1 Z415 1),Z7051,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u128 Z1641 128),(R u116 Z2897 116),Z4232⟩,⟨⟨Z684,(R Z7442 u30 30),Z684,Z684⟩,(R u101 Z1904 101),(R (R (R Z3180 u30 30) u54 54) u64 64),Z4648⟩,⟨Z989,(R u108 Z2260 108),Z3439,Z6170⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6871 u54 54),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1428 91),(R u116 Z2696 116),Z3854⟩,⟨⟨Z504,(R (R Z7140 u47 47) u111 111),Z504,Z504⟩,(R Z1735 u38 38),(R u121 Z2934 121),Z4388⟩,⟨⟨Z724,(R Z7644 u24 24),Z724,Z724⟩,(R u101 Z1985 101),Z3204,(R Z4724 u124 124)⟩,⟨Z1181,(R u101 Z2322 101),Z3570,(R (R Z6332 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z298 u86 86),(R (R Z6935 u6 6) u30 30),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1545,(R Z2802 u86 86),Z3880⟩,⟨⟨Z576,(R (R Z7235 u24 24) u54 54),Z576,Z576⟩,Z1818,(R u57 Z2952 57),Z4464⟩,⟨⟨Z789,(R (R (R Z7692 u30 30) u47 47) u111 111),Z789,Z789⟩,Z2058,(R u128 Z3305 128),Z5998⟩,⟨(R Z1249 u86 86),Z2377,Z3639,(R Z6510 u30 30)⟩⟩,⟨⟨⟨(R u72 Z392 72),(R Z6995 u6 6),(R u72 Z392 72),(R u72 Z392 72)⟩,(R u91 Z1580 91),Z2856,Z4128⟩,⟨⟨(R u108 Z610 108),(R (R (R Z7348 u30 30) u47 47) u111 111),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u37 Z1879 37),(R u121 (R u91 Z3040 91) 121),Z4564⟩,⟨⟨Z822,(R Z7773 u54 54),Z822,Z822⟩,(R u108 Z2156 108),Z3351,(R (R (R Z6083 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z1369 27),(R u57 Z2499 57),Z3718,Z6608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z6662 u54 54),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u91 Z1379 91),(R u18 Z2551 18),Z3742⟩,⟨⟨(R u72 Z398 72),(R (R Z7006 u6 6) u54 54),(R u72 Z398 72),(R u72 Z398 72)⟩,(R u91 Z1592 91),(R (R (R (R Z2881 u24 24) u52 52) u54 54) u64 64),Z4156⟩,⟨⟨(R Z640 u5 5),(R (R Z7372 u47 47) u111 111),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 Z1892 101),Z3105,Z4584⟩,⟨⟨(R u18 Z898 18),(R (R (R Z7809 u47 47) u54 54) u111 111),(R u18 Z898 18),(R u18 Z898 18)⟩,Z2168,Z3384,Z6102⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6824 u24 24) u47 47) u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1399 27),(R u116 Z2627 116),Z3823⟩,⟨⟨Z462,(R (R Z7077 u47 47) u111 111),Z462,Z462⟩,(R u128 Z1652 128),(R u128 (R u116 Z2903 116) 128),Z4268⟩,⟨⟨Z706,(R (R Z7456 u47 47) u111 111),Z706,Z706⟩,(R u101 Z1937 101),(R u128 Z3187 128),Z4680⟩,⟨(R u116 Z1025 116),(R (R u108 Z2273 108) u124 124),Z3463,(R Z6222 u54 54)⟩⟩,⟨⟨⟨Z139,(R Z6884 u6 6),Z139,Z139⟩,(R Z1495 u85 85),(R u37 Z2714 37),Z3862⟩,⟨⟨Z512,(R Z7160 u54 54),Z512,Z512⟩,Z1763,(R u121 Z2941 121),Z4416⟩,⟨⟨Z764,(R (R (R Z7655 u24 24) u47 47) u111 111),Z764,Z764⟩,(R u101 Z2000 101),(R (R Z3236 u47 47) u64 64),(R Z5954 u6 6)⟩,⟨(R Z1195 u85 85),Z2345,Z3589,(R Z6456 u24 24)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z6943 u6 6) u54 54),(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1552 u86 86),Z2810,Z3885⟩,⟨⟨(R Z589 u44 44),(R Z7262 u54 54),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u108 Z1846 108),(R u121 Z2977 121),Z4500⟩,⟨⟨(R u72 Z805 72),(R (R (R (R Z7724 u30 30) u47 47) u54 54) u111 111),(R u72 Z805 72),(R u72 Z805 72)⟩,Z2112,(R u128 (R Z3313 u124 124) 128),(R Z6018 u54 54)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2435,Z3651,Z6538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6721 u6 6),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1383 91),(R u116 Z2570 116),Z3749⟩,⟨⟨(R u72 Z402 72),(R (R (R (R Z7028 u6 6) u47 47) u54 54) u111 111),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1606,(R u128 Z2887 128),Z4176⟩,⟨⟨Z666,(R Z7395 u54 54),Z666,Z666⟩,(R u101 Z1896 101),(R u121 Z3132 121),Z4608⟩,⟨⟨(R u27 Z945 27),(R (R Z7835 u47 47) u111 111),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2198 108),Z3403,(R Z6124 u24 24)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6843 u47 47) u111 111),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z1403 27),(R u116 Z2676 116),Z3830⟩,⟨⟨Z478,(R Z7116 u24 24),Z478,Z478⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4292⟩,⟨⟨Z712,(R (R (R Z7480 u47 47) u54 54) u111 111),Z712,Z712⟩,(R u101 Z1941 101),(R u128 Z3195 128),Z4696⟩,⟨(R Z1036 u82 82),(R u37 Z2281 37),Z3475,Z6286⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6905 u6 6) u24 24),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1529,(R u101 Z2729 101),Z3868⟩,⟨⟨(R u91 Z544 91),Z7178,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1787,(R u121 Z2945 121),Z4432⟩,⟨⟨(R Z775 u111 111),(R (R Z7664 u24 24) u54 54),(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z2033 u8 8) u38 38),(R Z3263 u111 111),Z5966⟩,⟨Z1199,(R Z2354 u38 38),Z3616,(R (R (R Z6475 u24 24) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z382 72),(R (R (R Z6979 u6 6) u24 24) u54 54),(R u72 Z382 72),(R u72 Z382 72)⟩,(R u27 Z1559 27),Z2819,Z4088⟩,⟨⟨(R u108 Z598 108),(R (R (R Z7284 u47 47) u54 54) u111 111),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u108 Z1855 108),(R u121 Z2981 121),Z4520⟩,⟨⟨(R u72 Z811 72),(R (R Z7743 u47 47) u111 111),(R u72 Z811 72),(R u72 Z811 72)⟩,Z2135,Z3319,(R (R Z6054 u6 6) u24 24)⟩,⟨(R Z1330 u30 30),(R u108 Z2472 108),Z3689,(R Z6558 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6732,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1388 91),(R Z2592 u82 82),Z3763⟩,⟨⟨Z406,Z7047,Z406,Z406⟩,(R (R Z1631 u24 24) u64 64),(R u116 Z2892 116),Z4216⟩,⟨⟨Z672,(R Z7438 u30 30),Z672,Z672⟩,(R u101 Z1901 101),(R u121 Z3144 121),Z4628⟩,⟨(R u91 Z970 91),(R u108 Z2253 108),Z3432,(R (R Z6152 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6858 u47 47) u111 111),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1423 91),(R u116 Z2689 116),Z3839⟩,⟨⟨Z498,(R (R Z7125 u30 30) u54 54),Z498,Z498⟩,Z1712,(R u121 Z2931 121),Z4312⟩,⟨⟨Z717,(R (R (R (R Z7638 u24 24) u30 30) u47 47) u111 111),Z717,Z717⟩,(R u37 Z1970 37),(R u128 Z3199 128),(R Z4712 u124 124)⟩,⟨(R u21 Z1164 21),(R u101 Z2310 101),Z3564,Z6318⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6914 u6 6) u54 54),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1538,Z2781,Z3876⟩,⟨⟨Z565,(R Z7199 u54 54),Z565,Z565⟩,Z1814,(R u57 Z2949 57),Z4452⟩,⟨⟨Z783,(R (R (R Z7680 u24 24) u47 47) u111 111),Z783,Z783⟩,(R u72 Z2047 72),(R u128 Z3299 128),Z5992⟩,⟨(R u72 Z1235 72),Z2371,Z3633,(R Z6494 u30 30)⟩⟩,⟨⟨⟨(R u72 Z389 72),(R (R Z6986 u6 6) u30 30),(R u72 Z389 72),(R u72 Z389 72)⟩,(R u27 Z1570 27),Z2853,(R Z4112 u124 124)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z7338 u24 24) u47 47) u111 111),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u116 (R u108 Z1861 108) 116),(R u57 (R u27 Z3014 27) 57),Z4548⟩,⟨⟨(R u72 Z818 72),(R (R (R Z7760 u47 47) u54 54) u111 111),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u108 Z2145 108),Z3337,(R Z6080 u6 6)⟩,⟨(R Z1358 u82 82),(R u128 (R u108 Z2478 108) 128),Z3708,Z6580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6759 u47 47) u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1393 91),(R Z2618 u52 52),Z3787⟩,⟨⟨Z429,(R (R Z7063 u47 47) u111 111),Z429,Z429⟩,Z1643,(R u116 Z2898 116),(R Z4244 u124 124)⟩,⟨⟨Z699,Z7447,Z699,Z699⟩,(R u101 Z1932 101),(R (R Z3181 u30 30) u64 64),Z4652⟩,⟨(R u18 Z992 18),(R u108 Z2262 108),Z3441,(R Z6190 u30 30)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6872,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1446 u124 124),(R (R u116 Z2697 116) u124 124),Z3858⟩,⟨⟨Z506,(R Z7142 u54 54),Z506,Z506⟩,(R Z1737 u38 38),(R u121 Z2935 121),Z4392⟩,⟨⟨Z726,(R Z7646 u24 24),Z726,Z726⟩,(R u101 Z1987 101),Z3209,(R Z4728 u124 124)⟩,⟨Z1183,Z2329,Z3572,(R (R Z6449 u24 24) u30 30)⟩⟩,⟨⟨⟨Z300,(R Z6936 u6 6),Z300,Z300⟩,(R Z1547 u86 86),(R Z2803 u86 86),Z3881⟩,⟨⟨Z579,(R Z7238 u30 30),Z579,Z579⟩,Z1819,(R u57 Z2953 57),Z4468⟩,⟨⟨Z793,(R (R (R Z7700 u30 30) u47 47) u111 111),Z793,Z793⟩,(R u57 Z2067 57),(R u128 Z3306 128),Z6000⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2378,Z3641,(R (R (R Z6514 u30 30) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z393 72),(R (R (R Z6996 u6 6) u47 47) u111 111),(R u72 Z393 72),(R u72 Z393 72)⟩,(R u91 Z1584 91),Z2857,Z4136⟩,⟨⟨(R u108 Z611 108),(R (R Z7357 u47 47) u111 111),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 (R u91 Z3041 91) 121),Z4568⟩,⟨⟨(R u72 Z823 72),(R Z7784 u54 54),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u108 Z2157 108),Z3352,(R (R (R Z6084 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z1371 27),(R u121 Z2516 121),Z3719,(R (R Z6610 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6664 u54 54),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1380 91),(R u18 Z2561 18),Z3743⟩,⟨⟨(R u72 Z399 72),(R (R (R Z7011 u6 6) u47 47) u111 111),(R u72 Z399 72),(R u72 Z399 72)⟩,(R u91 Z1596 91),(R (R (R Z2884 u24 24) u52 52) u64 64),Z4164⟩,⟨⟨(R Z642 u5 5),(R Z7385 u54 54),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 Z1893 101),(R u57 Z3106 57),Z4588⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R (R Z7810 u47 47) u111 111),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,Z2170,Z3385,Z6106⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6826 u24 24) u54 54),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1400 27),(R u116 Z2630 116),Z3826⟩,⟨⟨Z463,(R Z7079 u54 54),Z463,Z463⟩,Z1653,(R u57 Z2915 57),Z4272⟩,⟨⟨Z707,(R (R Z7463 u47 47) u111 111),Z707,Z707⟩,(R u101 Z1938 101),(R u128 Z3188 128),(R Z4684 u124 124)⟩,⟨(R u116 Z1033 116),(R (R u108 Z2274 108) u124 124),Z3469,(R Z6224 u54 54)⟩⟩,⟨⟨⟨Z141,(R (R Z6889 u6 6) u24 24),Z141,Z141⟩,Z1496,(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7164 u47 47) u54 54) u111 111),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1765,(R u121 Z2942 121),Z4420⟩,⟨⟨(R Z772 u111 111),(R (R Z7657 u24 24) u54 54),(R Z772 u111 111),(R Z772 u111 111)⟩,(R Z2009 u111 111),(R u128 Z3239 128),(R Z5956 u6 6)⟩,⟨(R Z1196 u85 85),Z2348,Z3613,(R Z6458 u24 24)⟩⟩,⟨⟨⟨Z352,(R Z6944 u6 6),Z352,Z352⟩,Z1553,Z2811,Z4052⟩,⟨⟨(R Z590 u44 44),Z7263,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u116 Z1847 116),(R u121 Z2978 121),(R Z4504 u124 124)⟩,⟨⟨(R u72 Z808 72),(R (R Z7730 u30 30) u54 54),(R u72 Z808 72),(R u72 Z808 72)⟩,Z2117,(R u128 (R Z3315 u124 124) 128),(R Z6036 u6 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2450,Z3661,Z6540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6726 u6 6) u47 47) u111 111),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1384 91),(R u116 Z2578 116),Z3756⟩,⟨⟨(R u72 Z403 72),(R (R (R Z7029 u6 6) u47 47) u111 111),(R u72 Z403 72),(R u72 Z403 72)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2888,(R Z4180 u124 124)⟩,⟨⟨Z669,(R (R Z7423 u24 24) u30 30),Z669,Z669⟩,(R u101 Z1897 101),(R u121 Z3136 121),(R Z4612 u124 124)⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7846 u47 47) u54 54) u111 111),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2205 108),Z3412,(R Z6126 u30 30)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6845 u54 54),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z1404 27),(R u116 Z2677 116),Z3832⟩,⟨⟨Z481,(R Z7118 u30 30),Z481,Z481⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4300⟩,⟨⟨Z714,(R (R Z7481 u47 47) u111 111),Z714,Z714⟩,(R u37 Z1959 37),(R u128 Z3196 128),(R Z4700 u124 124)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R u37 Z2284 37),Z3512,(R Z6306 u30 30)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z6906 u6 6) u30 30),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1530,(R u101 Z2732 101),Z3873⟩,⟨⟨(R u91 Z548 91),(R Z7191 u30 30),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1788,Z2946,Z4436⟩,⟨⟨Z777,(R (R (R Z7673 u24 24) u47 47) u111 111),Z777,Z777⟩,(R (R Z2034 u8 8) u38 38),(R u128 Z3293 128),(R Z5982 u24 24)⟩,⟨(R Z1200 u85 85),(R Z2355 u38 38),Z3619,(R (R Z6482 u24 24) u54 54)⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R Z6980 u6 6) u24 24),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u27 Z1560 27),Z2824,Z4092⟩,⟨⟨(R u108 Z600 108),(R (R Z7285 u47 47) u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u116 Z1856 116),(R u121 Z2982 121),Z4524⟩,⟨⟨(R u72 Z812 72),(R Z7745 u54 54),(R u72 Z812 72),(R u72 Z812 72)⟩,(R Z2138 u44 44),Z3321,(R (R Z6057 u6 6) u30 30)⟩,⟨(R Z1355 u82 82),(R u128 (R u108 Z2473 108) 128),Z3690,Z6564⟩⟩⟩,⟨⟨⟨⟨Z35,Z6742,Z35,Z35⟩,(R u91 Z1389 91),Z2594,Z3780⟩,⟨⟨(R u1 Z408 1),(R (R Z7048 u47 47) u111 111),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1632 u24 24) u30 30) u64 64),(R u128 Z2894 128),Z4220⟩,⟨⟨Z675,(R (R (R Z7439 u30 30) u47 47) u111 111),Z675,Z675⟩,(R u101 Z1902 101),Z3155,Z4636⟩,⟨(R u91 Z971 91),(R u108 Z2254 108),Z3434,(R Z6157 u54 54)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6860 u54 54),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1425 91),(R (R u116 Z2694 116) u124 124),Z3840⟩,⟨⟨Z499,(R (R Z7132 u47 47) u111 111),Z499,Z499⟩,Z1726,(R u121 Z2932 121),Z4372⟩,⟨⟨Z718,(R (R (R Z7640 u24 24) u30 30) u54 54),Z718,Z718⟩,(R u37 Z1971 37),(R u128 Z3200 128),Z4716⟩,⟨Z1167,(R u101 Z2311 101),Z3566,Z6320⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6920 u6 6) u24 24),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1539,Z2800,Z3877⟩,⟨⟨Z567,Z7200,Z567,Z567⟩,Z1815,(R u57 Z2950 57),Z4456⟩,⟨⟨Z784,(R (R Z7685 u24 24) u54 54),Z784,Z784⟩,(R u72 Z2055 72),(R u128 Z3300 128),Z5994⟩,⟨(R u72 Z1244 72),Z2374,Z3635,(R Z6496 u30 30)⟩⟩,⟨⟨⟨(R u72 Z390 72),(R (R (R (R Z6987 u6 6) u30 30) u47 47) u111 111),(R u72 Z390 72),(R u72 Z390 72)⟩,(R u27 Z1571 27),Z2854,Z4116⟩,⟨⟨(R u108 Z607 108),(R Z7341 u24 24),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u108 Z1862 108),(R u57 (R u27 Z3015 27) 57),Z4556⟩,⟨⟨(R u72 Z820 72),(R (R Z7761 u47 47) u111 111),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u108 Z2154 108),Z3339,(R (R (R Z6081 u6 6) u47 47) u111 111)⟩,⟨(R u27 Z1363 27),(R u128 (R u108 Z2480 108) 128),Z3713,(R (R Z6582 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z6774 u47 47) u111 111),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u27 Z1395 27),(R u116 Z2621 116),Z3789⟩,⟨⟨(R u65 Z437 65),(R Z7065 u54 54),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u128 Z1647 128),(R u128 Z2900 128),Z4248⟩,⟨⟨Z702,(R (R Z7448 u47 47) u111 111),Z702,Z702⟩,(R u101 Z1934 101),(R (R (R Z3182 u30 30) u54 54) u64 64),(R Z4664 u124 124)⟩,⟨(R u18 Z1003 18),(R u108 Z2267 108),Z3443,Z6210⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6875 u47 47) u54 54) u111 111),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R (R u116 Z2698 116) u124 124),Z3859⟩,⟨⟨Z507,Z7143,Z507,Z507⟩,Z1759,(R u121 Z2936 121),Z4396⟩,⟨⟨Z729,(R (R (R Z7647 u24 24) u47 47) u111 111),Z729,Z729⟩,(R u101 Z1988 101),(R (R Z3232 u47 47) u64 64),(R Z4988 u124 124)⟩,⟨Z1184,Z2330,Z3575,(R (R Z6450 u24 24) u30 30)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z6937 u6 6),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R Z1548 u86 86),(R Z2804 u86 86),Z3882⟩,⟨⟨Z582,(R (R (R Z7243 u30 30) u47 47) u111 111),Z582,Z582⟩,Z1822,(R u57 Z2954 57),Z4476⟩,⟨⟨Z796,(R (R (R Z7707 u30 30) u47 47) u111 111),Z796,Z796⟩,(R u57 Z2076 57),(R u128 Z3310 128),Z6006⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2379,Z3642,(R (R (R Z6516 u30 30) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z394 72),(R (R Z6998 u6 6) u54 54),(R u72 Z394 72),(R u72 Z394 72)⟩,(R u91 Z1585 91),Z2858,Z4140⟩,⟨⟨Z612,(R Z7359 u54 54),Z612,Z612⟩,(R u101 Z1889 101),(R (R (R Z3073 u44 44) u52 52) u64 64),Z4572⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R (R Z7788 u47 47) u54 54) u111 111),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R u108 Z2158 108),Z3353,(R (R Z6089 u6 6) u54 54)⟩,⟨(R u27 Z1376 27),(R u121 Z2519 121),Z3721,(R (R Z6612 u47 47) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16330 ok16330)
