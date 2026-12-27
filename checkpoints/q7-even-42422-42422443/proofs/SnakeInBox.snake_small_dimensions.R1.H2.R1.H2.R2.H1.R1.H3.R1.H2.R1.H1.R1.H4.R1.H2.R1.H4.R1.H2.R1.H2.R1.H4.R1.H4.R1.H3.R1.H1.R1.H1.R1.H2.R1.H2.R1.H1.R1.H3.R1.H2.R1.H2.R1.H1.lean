import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s18953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864778000343236638) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 8707709969688055742500) (lf 31339370061833) (lf 31339370061833)) (lf 5302181903) (lf 1720444884026638398)) (node (node (lf 9740061028098481635332) (lf 864790089333997620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 130855172161606) (lf 1450033) (lf 1450033)) (lf 745555) (lf 3359035)) (node (node (lf 10182981044251920580612) (lf 8781541966586139164680) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12953526425) (lf 1612349146651181094) (lf 3457393)) (node (node (lf 6375596047) (lf 96766955749396) (lf 6375596047) (lf 6375596047)) (lf 4362592305) (lf 1666398940121808978) (lf 83572547977240))) (node (node (node (lf 1204359) (lf 864790094971142196) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 108863462883376) (lf 11879653513) (lf 11879653513)) (lf 123159128408208) (lf 3260681)) (node (node (lf 1269899) (lf 138546787516488) (lf 1269899) (lf 1269899)) (lf 106114751783081) (lf 191323345518676) (lf 3342661)) (node (node (lf 7822230220957885309060) (lf 8707556834106585333772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35738222026797) (lf 136354878750888) (lf 3416479)) (node (node (lf 158336117096472) (lf 8707754996888236507156) (lf 158336117096472) (lf 158336117096472)) (lf 1728707) (lf 7852564533) (lf 1008898685172187176))) (node (node (node (lf 4630618117) (lf 86868935376926) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 122059079008326) (lf 130304007577765) (lf 130304007577765)) (lf 14295916741) (lf 3227925)) (node (node (lf 9961593105864873598986) (lf 8707529810309797806088) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 103916265447589) (lf 1843297) (lf 3408215)) (node (node (lf 3825410069) (lf 122055186694156) (lf 3825410069) (lf 3825410069)) (lf 139101174472885) (lf 68726792478821) (lf 954846689523597323)) (node (node (lf 88255274414894044227608580) (lf 7231916395095520575514) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 963883583311200390) (lf 2039993) (lf 9664593992))) (node (node (node (lf 1006706695) (lf 9298023798844391161900) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994319) (lf 8707863098672456384560) (lf 34637904994319) (lf 34637904994319)) (lf 15101255893) (lf 3522863)) (node (node (lf 11879456905) (lf 107761266884616) (lf 11879456905) (lf 11879456905)) (lf 1564823) (lf 64328745918533) (lf 3228003)) (node (node (lf 8043492070650799079562) (lf 8707709957593427836942) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4228341791) (lf 69826572574767) (lf 107214061568046)) (node (node (lf 3154452519) (lf 8781713113267584204826) (lf 3154452519) (lf 3154452519)) (lf 1695939) (lf 16846119099) (lf 1134992878205894680)))) (node (node (node (node (lf 286727) (lf 954855490448949288) (lf 286727) (lf 286727)) (node (lf 10920724719606218129416) (lf 107763145932836) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1695943) (lf 140204511707326)) (node (node (lf 9740205152083657170948) (lf 9298023806540972556346) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 130857722298476) (lf 35737416622121) (lf 35737416622121)) (lf 14967070931) (lf 3309885)) (node (node (lf 99516339626131) (lf 122054918258696) (lf 99516339626131) (lf 99516339626131)) (lf 9150449853405299277976) (lf 16040911047) (lf 3473779)) (node (node (lf 105014032031887) (lf 122055723565076) (lf 105014032031887) (lf 105014032031887)) (lf 106115691421873) (lf 2056419) (lf 10470162504))) (node (node (node (lf 1335435) (lf 1026926278626541632) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1441840) (lf 33538393350181) (lf 33538393350181)) (lf 15034056848) (lf 3244301)) (node (node (lf 147337511018506) (lf 7305541231908302716936) (lf 147337511018506) (lf 147337511018506)) (lf 97318390276241) (lf 105785658228184424664186958) (lf 3342663)) (node (node (lf 5838725143) (lf 96766418878476) (lf 5838725143) (lf 5838725143)) (lf 68723570860077) (lf 7449976939) (lf 3473791)) (node (node (lf 1306097770557636643) (lf 8781713109969049321492) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 11953868501719538221060) (lf 16980549845) (lf 94567664582700))) (node (node (node (lf 9463472261) (lf 8264925063722461151272) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 129757271130206) (lf 103915460010125) (lf 103915460010125)) (lf 16443416725) (lf 3195163)) (node (node (lf 7600770206283894702214) (lf 7231817306008113594376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 103915996881045) (lf 6913040483) (lf 3178845)) (node (node (lf 10268893321) (lf 8707529813608332689422) (lf 10268893321) (lf 10268893321)) (lf 139100905971885) (lf 13429734148749317144620) (lf 10470121544)) (node (node (lf 99517413531813) (lf 7305793443383040573466) (lf 99517413531813) (lf 99517413531813)) (lf 180324806475844) (lf 8389615707) (lf 1135024763506229334))) (node (node (node (lf 9597689991) (lf 837765193034842158) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 8191246189211708604484) (lf 97318524477583) (lf 97318524477583)) (lf 16711868569) (lf 3326257)) (node (node (lf 1812111379) (lf 130851011411976) (lf 1812111379) (lf 1812111379)) (lf 4362543157) (lf 15369789637) (lf 3408231)) (node (node (lf 103914386186389) (lf 122055320911886) (lf 103914386186389) (lf 103914386186389)) (lf 8523341855) (lf 110621361578709332567638062) (lf 878307492936286266)) (node (node (lf 11745435815) (lf 103365099356196) (lf 11745435815) (lf 11745435815)) (lf 1794243) (lf 8389500989) (lf 783709902878392344)))) (node (node (node (node (lf 548883) (lf 810742501396086828) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 108862657576996) (lf 11342766217) (lf 11342766217)) (lf 14966972615) (lf 3162371)) (node (node (lf 756688309476966532) (lf 1035933474257174592) (lf 756688309476966532) (lf 756688309476966532)) (lf 62126769446957) (lf 16846119067) (lf 3473729)) (node (node (lf 117108525670533) (lf 6051198665889813790732) (lf 117108525670533) (lf 117108525670533)) (lf 105016045559963) (lf 1071983720075411622) (lf 3424633)) (node (node (lf 999903581552459926) (lf 7231916391796985692180) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115624272048) (lf 8389599349) (lf 10470162544))) (node (node (node (lf 7158066364012550996100) (lf 7084306415907579953182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 129754989428796) (lf 59927477755949) (lf 59927477755949)) (lf 14295916691) (lf 3162383)) (node (node (lf 7526974222789667537028) (lf 8190993954647226564616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 864788446912544912) (lf 123710025195679) (lf 3162443)) (node (node (lf 10671546515) (lf 122055186694156) (lf 10671546515) (lf 10671546515)) (lf 68723570810925) (lf 16040960235) (lf 107215269789760)) (node (node (lf 1351717) (lf 90170288537626) (lf 1351717) (lf 1351717)) (lf 954875284410613892) (lf 16443416757) (lf 1116991673299042356))) (node (node (node (lf 10000375941) (lf 1008898683024703528) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 1933420) (lf 846773498580074636) (lf 846773498580074636)) (lf 1540278906820018198) (lf 3211553)) (node (node (lf 97316511015053) (lf 90169080578056) (lf 97316511015053) (lf 97316511015053)) (lf 1098981675520925844) (lf 15504023779) (lf 3293533)) (node (node (lf 12416393353) (lf 90169483231246) (lf 12416393353) (lf 12416393353)) (lf 9298023808194401632412) (lf 1135037413930598572) (lf 107213658914856)) (node (node (lf 125906229502117) (lf 107762474844186) (lf 125906229502117) (lf 125906229502117)) (lf 647179) (lf 17114833147) (lf 138548129792112))) (node (node (node (lf 10134610055) (lf 1035923578652524590) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 122058944790596) (lf 131403519221903) (lf 131403519221903)) (lf 16711950489) (lf 3473717)) (node (node (lf 10109185061857406386195) (lf 8707709954294892953608) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4362543129) (lf 15906676933) (lf 3178861)) (node (node (lf 103364630364308) (lf 7305604288900155785236) (lf 103364630364308) (lf 103364630364308)) (lf 17114341567) (lf 1144045712696983726) (lf 107215269527616)) (node (node (lf 15503515811) (lf 129753378816036) (lf 15503515811) (lf 15503515811)) (lf 1679557) (lf 139105000128748) (lf 1143997876692123672)))) (node (node (node (node (lf 1204357) (lf 94568469889068) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 129753378816036) (lf 101716168319113) (lf 101716168319113)) (lf 14966972559) (lf 3383707)) (node (node (lf 122891) (lf 1144019866924679232) (lf 122891) (lf 122891)) (lf 11216124835161333678124) (lf 8389402709) (lf 3195205)) (node (node (lf 7822122132367603810436) (lf 8707529812508821061644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 137451705696443) (lf 16711983273) (lf 3539321)) (node (node (lf 6509813785) (lf 8191237155624174780436) (lf 6509813785) (lf 6509813785)) (lf 581699) (lf 8389566565) (lf 1035914785378320414))) (node (node (node (lf 2483101701) (lf 837756396941819934) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 122058944790596) (lf 59926403915789) (lf 59926403915789)) (lf 5704933445) (lf 3293455)) (node (node (lf 1171471) (lf 81372987424776) (lf 1171471) (lf 1171471)) (lf 33538930286613) (lf 9371954918371161194702) (lf 3342667)) (node (node (lf 14429642887) (lf 107761535320076) (lf 14429642887) (lf 14429642887)) (lf 103916399665325) (lf 16846282987) (lf 126456924602470)) (node (node (lf 55528894308389) (lf 122056126218266) (lf 55528894308389) (lf 55528894308389)) (lf 98530627489893313900199942) (lf 206716307144760) (lf 105562780860480))) (node (node (node (lf 13221666949) (lf 9297969755648862617644) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 8781532981377116962864) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14967038151) (lf 3309861)) (node (node (lf 11879456911) (lf 8707601867903835865096) (lf 11879456911) (lf 11879456911)) (lf 1564857) (lf 15772442787) (lf 3277151)) (node (node (lf 10404369013426501148682) (lf 122055320911886) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4362592315) (lf 1957999) (lf 107213927022636)) (node (node (lf 8412490009117514285188) (lf 108861986488346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679555) (lf 17114816747) (lf 783712107270357016))) (node (node (node (lf 13356032135) (lf 1144009971320029230) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 8707863110767084290118) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 136354475983000) (lf 3424567)) (node (node (lf 14161240211) (lf 8781532959386884407304) (lf 14161240211) (lf 14161240211)) (lf 12953526453) (lf 15369543845) (lf 3285391)) (node (node (lf 2080595983) (lf 7305649324896429572116) (lf 2080595983) (lf 2080595983)) (lf 12819226783) (lf 62129856946225) (lf 138551552344136)) (node (node (lf 8486285992611741450374) (lf 7305703376888051138596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 139104597409980) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 155653) (lf 86871888166942) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 7305793448880598712356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7449862223) (lf 140204578824415)) (node (node (lf 9740205143286557491204) (lf 9298023803242437673012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189365801) (lf 8781713150650979549278) (lf 26941189365801) (lf 26941189365801)) (lf 1007707) (lf 3440955)) (node (node (lf 10182981059645284720658) (lf 108860778528776) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16711688377) (lf 1612345298024710182) (lf 3482023)) (node (node (lf 52228882915343) (lf 103364025614356) (lf 52228882915343) (lf 52228882915343)) (lf 4362575921) (lf 2056437) (lf 1134990678645768216))) (node (node (node (lf 1335431) (lf 864793393506025530) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 122057602613296) (lf 12416524425) (lf 12416524425)) (lf 13826097296) (lf 3326217)) (node (node (lf 1155085) (lf 9298122900026426048596) (lf 1155085) (lf 1155085)) (lf 97318524493969) (lf 69825498701855) (lf 3162439)) (node (node (lf 1237015) (lf 84671790792716) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 16644882600) (lf 3539325)) (node (node (lf 158336117375006) (lf 108861583835156) (lf 158336117375006) (lf 158336117375006)) (lf 1859779) (lf 16980582645) (lf 1134999474738790440))) (node (node (node (lf 2483200005) (lf 1144001175227007006) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 129755660517446) (lf 103915728511117) (lf 103915728511117)) (lf 14295916693) (lf 3277077)) (node (node (lf 87420906365063) (lf 81372987424776) (lf 87420906365063) (lf 87420906365063)) (lf 103916265447573) (lf 794719) (lf 3424599)) (node (node (lf 3825410057) (lf 129751768203276) (lf 3825410057) (lf 3825410057)) (lf 106115557073053) (lf 68727060930661) (lf 1008913529116033048)) (node (node (lf 95119098552483) (lf 8191147086930162090010) (lf 95119098552483) (lf 95119098552483)) (lf 1035941177349128326) (lf 2056315) (lf 138548129792072))) (node (node (node (lf 4764803079) (lf 94565516771372) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 7305793462074738245692) (lf 61026184060943) (lf 61026184060943)) (lf 14430150809) (lf 3178801)) (node (node (lf 792713258540826760) (lf 108860778528776) (lf 792713258540826760) (lf 792713258540826760)) (lf 1368215) (lf 59930162274341) (lf 3375461)) (node (node (lf 8043618171440365453450) (lf 8191237152325639897102) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8523341883) (lf 61030076833839) (lf 878307492533633076)) (node (node (lf 6912548903) (lf 129752707727386) (lf 6912548903) (lf 6912548903)) (lf 1794255) (lf 9372081034554964132026) (lf 711652308840333336)))) (node (node (node (node (lf 548871) (lf 1008898685977493544) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 8191246171619522560036) (lf 92919941079177) (lf 92919941079177)) (lf 1827023) (lf 140204511576254)) (node (node (lf 92919001391241) (lf 954868679756546112) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 16846151899) (lf 3350935)) (node (node (lf 86321931657349) (lf 129751499767816) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 16040911015) (lf 3252619)) (node (node (lf 122606218076303) (lf 129752305074196) (lf 122606218076303) (lf 122606218076303)) (lf 106115557171377) (lf 2056403) (lf 116558702706772))) (node (node (node (lf 1335443) (lf 1135012669683630144) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 107764756545596) (lf 26941055082509) (lf 26941055082509)) (lf 5839167571) (lf 3260685)) (node (node (lf 1206988890263601156) (lf 8190984947447971807240) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3375433)) (node (node (lf 10268893331) (lf 103363488743436) (lf 10268893331) (lf 10268893331)) (lf 35738221977645) (lf 7315742819) (lf 3539327)) (node (node (lf 11208532131) (lf 129752305074196) (lf 11208532131) (lf 11208532131)) (lf 11953940559313576148996) (lf 16980549813) (lf 1135001673762045996))) (node (node (node (lf 10000343173) (lf 864783492264230952) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 130856782774366) (lf 130304812884133) (lf 130304812884133)) (lf 1098995421161226388) (lf 3277083)) (node (node (lf 7600842263877932630150) (lf 7305604282303086018568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 134702859460757) (lf 7181475939) (lf 3195229)) (node (node (lf 101715094446217) (lf 81373390077966) (lf 101715094446217) (lf 101715094446217)) (lf 139100905971869) (lf 13429788193594314407980) (lf 13087506504)) (node (node (lf 95119098552453) (lf 8191237158922709663770) (lf 95119098552453) (lf 95119098552453)) (lf 180324806475784) (lf 8389615675) (lf 123154966904928))) (node (node (node (lf 10134560903) (lf 864786790799114286) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 8781541999571487998020) (lf 131403519221927) (lf 131403519221927)) (lf 16711950549) (lf 3375413)) (node (node (lf 5570207763) (lf 1114120) (lf 5570207763) (lf 5570207763)) (lf 3825639465) (lf 15369789605) (lf 3424615)) (node (node (lf 103914386186381) (lf 129751902421006) (lf 103914386186381) (lf 103914386186381)) (lf 12953575611) (lf 140203773485287) (lf 954870335869190202)) (node (node (lf 11342766215) (lf 107763145932836) (lf 11342766215) (lf 11342766215)) (lf 1925315) (lf 14020088513050675347516) (lf 864774696171208728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764099160358956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 8781650068370359042084) (lf 101716705222821) (lf 101716705222821)) (lf 16040714439) (lf 3227907)) (node (node (lf 756688309946753158) (lf 105560633049152) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446953) (lf 1126021967331868826) (lf 3522881)) (node (node (lf 117110136348821) (lf 7231790286609372577804) (lf 117110136348821) (lf 117110136348821)) (lf 138001394393243) (lf 16711999717) (lf 3449251)) (node (node (lf 999903581552459918) (lf 7305703368091958116372) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115490054320) (lf 8121131109) (lf 136349912006776))) (node (node (node (lf 1089541) (lf 756691603649003550) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 130854501072956) (lf 59926672416781) (lf 59926672416781)) (lf 14430134419) (lf 3211535)) (node (node (lf 7527046280383705464964) (lf 8707502788712033533960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 864788446912512144) (lf 123710025162911) (lf 3195211)) (node (node (lf 14429642899) (lf 129751768203276) (lf 14429642899) (lf 14429642899)) (lf 11658630518499585720364) (lf 15906726115) (lf 9664266307)) (node (node (lf 55528088969251) (lf 96767358402586) (lf 55528088969251) (lf 55528088969251)) (lf 1026932878448541828) (lf 9298276040562678857908) (lf 1135006071808557108))) (node (node (node (lf 11074117765) (lf 783720897994670124) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025444) (lf 1949806) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1540282755446259734) (lf 3277089)) (node (node (lf 9731956877) (lf 6936714436824497684488) (lf 9731956877) (lf 9731956877)) (lf 1098979476296204436) (lf 15369789603) (lf 3342685)) (node (node (lf 828746454143238280) (lf 103363622961166) (lf 828746454143238280) (lf 828746454143238280)) (lf 9298010295745849426076) (lf 1067481769849749676) (lf 783720897659125804)) (node (node (lf 125906229436549) (lf 8191246166121964421146) (lf 125906229436549) (lf 125906229436549)) (lf 876635) (lf 16980599019) (lf 1135043455203901560))) (node (node (node (lf 11208351879) (lf 95665028399150) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 8781713136357328388164) (lf 131404458745999) (lf 131404458745999)) (lf 136354475983060) (lf 3522869)) (node (node (lf 10134659219) (lf 7305793433487435923464) (lf 10134659219) (lf 10134659219)) (lf 8120705081) (lf 15906676901) (lf 3195245)) (node (node (lf 103364630364300) (lf 84672327663636) (lf 103364630364300) (lf 103364630364300)) (lf 12819325103) (lf 1076488969238724782) (lf 123158389325896)) (node (node (lf 11745419399) (lf 130852890460196) (lf 11745419399) (lf 11745419399)) (lf 1941709) (lf 139105000128700) (lf 954846691403137048)))) (node (node (node (node (lf 1335429) (lf 1135001674567352364) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 130852890460196) (lf 12416524453) (lf 12416524453)) (lf 16040714383) (lf 3178761)) (node (node (lf 221195) (lf 123152819290184) (lf 221195) (lf 221195)) (lf 97318524526761) (lf 191321466421332) (lf 3227973)) (node (node (lf 7822230220957885309074) (lf 81373255860236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 137451705688218) (lf 16644882660) (lf 3187075)) (node (node (lf 6510092319) (lf 8781532965983954173972) (lf 6510092319) (lf 6510092319)) (lf 811075) (lf 8389566549) (lf 86871083188254))) (node (node (node (lf 4630585349) (lf 864777994706092062) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 129755526299716) (lf 59927477723149) (lf 59927477723149)) (lf 7852433477) (lf 3326223)) (node (node (lf 9961448981879698046982) (lf 6493920521460625080328) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 11363716799950966136868) (lf 8265145767599913156766) (lf 3375445)) (node (node (lf 1253401) (lf 8191246158425383026700) (lf 1253401) (lf 1253401)) (lf 103916399599773) (lf 1941613) (lf 13087408240)) (node (node (lf 88255274414894044227608610) (lf 129752707727386) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 98531217785703672605851654) (lf 25233924152) (lf 1135012668878323776))) (node (node (node (lf 13221798021) (lf 7084387488397454164012) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 8191246178216592326704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14967038103) (lf 3375401)) (node (node (lf 97316510998665) (lf 90169080578056) (lf 97316510998665) (lf 97316510998665)) (lf 1515687) (lf 8634112179769926238370) (lf 3318163)) (node (node (lf 102815008792731) (lf 129751902421006) (lf 102815008792731) (lf 102815008792731)) (lf 4362592303) (lf 69826572574827) (lf 107213927350316)) (node (node (lf 8412526037914533249156) (lf 8707863086577828479002) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1794253) (lf 17114816731) (lf 864776900563173400))) (node (node (node (lf 7305658333200028598407) (lf 1008901981559586862) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731410574) (lf 8781650087062056714310) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 136354475966616) (lf 3473719)) (node (node (lf 945840594210685075) (lf 107761266884616) (lf 945840594210685075) (lf 945840594210685075)) (lf 12416622761) (lf 134706081079461) (lf 3309935)) (node (node (lf 6375596059) (lf 8191093040436098662420) (lf 6375596059) (lf 6375596059)) (lf 17114325167) (lf 202317723713584) (lf 1008922877850550356)) (node (node (lf 1384489) (lf 8191147092427720228900) (lf 1384489) (lf 1384489)) (lf 15906480269) (lf 2089087) (lf 9298122867041077215256))))) (node (node (node (node (node (lf 286725) (lf 86871888494622) (lf 286725) (lf 286725)) (node (lf 10920724715757726105608) (lf 8191237164420267802660) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6375989263) (lf 140203773386943)) (node (node (lf 9740205152082650513412) (lf 98963563282484) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622125) (lf 129757271130206) (lf 35737416622125) (lf 35737416622125)) (lf 745499) (lf 3522875)) (node (node (lf 10182981059645284720644) (lf 8707863076682223829000) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12416524441) (lf 16040911075) (lf 3359091)) (node (node (lf 87421577519247) (lf 107762072190996) (lf 87421577519247) (lf 87421577519247)) (lf 4362543153) (lf 2007267) (lf 86871888756766))) (node (node (node (lf 1597575) (lf 105563585839168) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 129754184122416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 123159128408208) (lf 3178765)) (node (node (lf 147335430619140) (lf 5460866824533992112136) (lf 147335430619140) (lf 147335430619140)) (lf 106114751783057) (lf 69825364451415) (lf 3211591)) (node (node (lf 2080579607) (lf 90169349013516) (lf 2080579607) (lf 2080579607)) (lf 33539064504365) (lf 16644866216) (lf 3359103)) (node (node (lf 1297089473536049176) (lf 8707863083279293595668) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 1613893) (lf 16712114357) (lf 864785696119324716))) (node (node (node (lf 4630683653) (lf 1008893185466564638) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 130855172161606) (lf 130304812916909) (lf 130304812916909)) (lf 16443416773) (lf 3408153)) (node (node (lf 96217938927759) (lf 6051225685288554807304) (lf 96217938927759) (lf 96217938927759)) (lf 134702859493557) (lf 1843423) (lf 3490135)) (node (node (lf 10330428896601853558792) (lf 130851279847436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 139101174472861) (lf 62129722662957) (lf 86871888715806)) (node (node (lf 99517413499043) (lf 8707655920994969059354) (lf 99517413499043) (lf 99517413499043)) (lf 1035945575395639430) (lf 8523849851) (lf 139647641436232))) (node (node (node (lf 1543626759) (lf 9372062976718496792620) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 8707755018878469062716) (lf 61026049777679) (lf 61026049777679)) (lf 16711950551) (lf 3211569)) (node (node (lf 1204243) (lf 122054918258696) (lf 1204243) (lf 1204243)) (lf 104465954029718) (lf 13134604257418382426148) (lf 3457381)) (node (node (lf 8043618172539877081226) (lf 107761669537806) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4228243487) (lf 69826438324271) (lf 107214463893556)) (node (node (lf 6912598055) (lf 130852219371546) (lf 6912598055) (lf 6912598055)) (lf 1925327) (lf 2072701) (lf 7895963151853741735960)))) (node (node (node (node (lf 155659) (lf 1026913084487008296) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 8707755005684329529380) (lf 11342766245) (lf 11342766245)) (lf 1958095) (lf 140203706269886)) (node (node (lf 684626317392527492) (lf 1008911876090298432) (lf 684626317392527492) (lf 684626317392527492)) (lf 62126769446959) (lf 14967070875) (lf 3408193)) (node (node (lf 99516339658901) (lf 130851011411976) (lf 99516339658901) (lf 99516339658901)) (lf 1414197357364871227) (lf 15503777959) (lf 3375481)) (node (node (lf 855771350710796430) (lf 130851816718356) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115624304824) (lf 1859795) (lf 123155772473440))) (node (node (node (lf 1597587) (lf 10469900360) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 108864268189756) (lf 59926672416805) (lf 59926672416805)) (lf 14430150867) (lf 3293453)) (node (node (lf 95118293082253) (lf 76974940848136) (lf 95118293082253) (lf 95118293082253)) (lf 864788446912544936) (lf 105785658228184424664186910) (lf 3457353)) (node (node (lf 10671562903) (lf 107761535320076) (lf 10671562903) (lf 10671562903)) (lf 68723839311925) (lf 8255283307) (lf 116561319460875)) (node (node (lf 15235063971) (lf 130851816718356) (lf 15235063971) (lf 15235063971)) (lf 11953940565910645915652) (lf 16443547861) (lf 1135002773273673774))) (node (node (node (lf 11074084997) (lf 1008898681950765096) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1818718) (lf 130303739076749) (lf 130303739076749)) (lf 1761367) (lf 3326235)) (node (node (lf 7600842271574581174410) (lf 8707556831907562078216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 134702322458773) (lf 6778806307) (lf 3244381)) (node (node (lf 10268876937) (lf 7231817309306648477710) (lf 10268876937) (lf 10268876937)) (lf 139100905906333) (lf 13429788191944845590572) (lf 116561320050772)) (node (node (lf 125905692598437) (lf 8707745992987516633114) (lf 125905692598437) (lf 125905692598437)) (lf 745551) (lf 8523833451) (lf 1135032460087623780))) (node (node (node (lf 11208302727) (lf 1008901980485648430) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155279) (lf 108864805060676) (lf 105015240155279) (lf 105015240155279)) (lf 15101239449) (lf 3391797)) (node (node (lf 1812127763) (lf 7305703361494888349704) (lf 1812127763) (lf 1812127763)) (lf 8120639541) (lf 130307497681061) (lf 3457383)) (node (node (lf 103914386137229) (lf 84672327663636) (lf 103914386137229) (lf 103914386137229)) (lf 12953575599) (lf 140203773452463) (lf 107215269199936)) (node (node (lf 15503532199) (lf 108862657576996) (lf 15503532199) (lf 15503532199)) (lf 1925339) (lf 139105067180221) (lf 1008889885857742872)))) (node (node (node (node (lf 1106053) (lf 864785696924631084) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 122056797306916) (lf 97318121808009) (lf 97318121808009)) (lf 13893165199) (lf 3252619)) (node (node (lf 756688309946753156) (lf 1116998268757803072) (lf 756688309946753156) (lf 756688309946753156)) (lf 11215908654132681343016) (lf 6510305365) (lf 3547567)) (node (node (lf 117110136283269) (lf 7305577262904345001996) (lf 117110136283269) (lf 117110136283269)) (lf 138001528610971) (lf 15504023721) (lf 3473785)) (node (node (lf 999903581552427150) (lf 8191147083631627206676) (lf 999903581552427150) (lf 999903581552427150)) (lf 1597507) (lf 8121131093) (lf 138548935262332))) (node (node (node (lf 872488965) (lf 8264898036627138740254) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 1540156) (lf 33538124849165) (lf 33538124849165)) (lf 8043744303020015894674) (lf 3244303)) (node (node (lf 7527046286980976582794) (lf 78074452492296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 864788446778294416) (lf 140202833862815) (lf 3260747)) (node (node (lf 10671546503) (lf 1146892) (lf 10671546503) (lf 10671546503)) (lf 106115557187741) (lf 16846266603) (lf 13087408200)) (node (node (lf 29140078370853) (lf 107762474844186) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 25233924212) (lf 1135009370343440442))) (node (node (node (lf 13221601413) (lf 6862999537914772619308) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8707709976285125509168) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14967038163) (lf 3457315)) (node (node (lf 97316511015049) (lf 7231862342004387381256) (lf 97316511015049) (lf 97316511015049)) (lf 516135) (lf 15772475619) (lf 3162463)) (node (node (lf 1269787) (lf 107761669537806) (lf 1269787) (lf 1269787)) (lf 9298023808193998979228) (lf 1135037413930401964) (lf 878300894926897196)) (node (node (lf 6641602578041397330052) (lf 8707755000186771390490) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12175328519692063621130) (lf 16980599003) (lf 1144052853481914492))) (node (node (node (lf 13355835527) (lf 1116988373153153070) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 129755526299716) (lf 855780697969049742) (lf 855780697969049742)) (lf 123159665344664) (lf 3359031)) (node (node (lf 10403094675) (lf 8191237149027105013768) (lf 10403094675) (lf 10403094675)) (lf 3825541145) (lf 16443547845) (lf 3309933)) (node (node (lf 103364630315148) (lf 90169885884436) (lf 103364630315148) (lf 103364630315148)) (lf 12819325087) (lf 1144045712696787118) (lf 13087146056)) (node (node (lf 15503581351) (lf 1343524) (lf 15503581351) (lf 15503581351)) (lf 1679501) (lf 139105000063164) (lf 9298113859841822457880)))) (node (node (node (node (lf 1597573) (lf 95667981189166) (lf 1597573) (lf 1597573)) (node (lf 11342749833) (lf 103365904662576) (lf 11342749833) (lf 11342749833)) (lf 15101173905) (lf 3211529)) (node (node (lf 1155211) (lf 126451354222664) (lf 1155211) (lf 1155211)) (lf 106114751783085) (lf 191323345518682) (lf 3260741)) (node (node (lf 7822230218758660702340) (lf 6051225687487578062860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548349) (lf 136354878750888) (lf 3219847)) (node (node (lf 6510092313) (lf 107762072190996) (lf 6510092313) (lf 6510092313)) (lf 1614019) (lf 8389566517) (lf 1134993977180651550))) (node (node (node (lf 1409392645) (lf 9298023791147809767454) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 130855037943876) (lf 103915728511141) (lf 103915728511141)) (lf 5704818709) (lf 3391763)) (node (node (lf 9961593097067773902854) (lf 7231790284410349322248) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 11363716799950966136852) (lf 9371954918371161129118) (lf 3391829)) (node (node (lf 1677910025) (lf 8707754992490189996044) (lf 1677910025) (lf 1677910025)) (lf 139100906021037) (lf 62129722712165) (lf 138551552508028)) (node (node (lf 88255274378863047984037892) (lf 130852219371546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 98531217821735768159698950) (lf 2040053) (lf 117657408553032))) (node (node (node (lf 7231862348606289805445) (lf 9297996777246626889772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 8707755012281399296048) (lf 1433647) (lf 1433647)) (lf 14430036119) (lf 3457321)) (node (node (lf 9731940489) (lf 96766150443016) (lf 9731940489) (lf 9731940489)) (lf 1515671) (lf 1876069) (lf 3342687)) (node (node (lf 120409073901723) (lf 130851414065166) (lf 120409073901723) (lf 120409073901723)) (lf 8523358271) (lf 69826572574823) (lf 107214061240366)) (node (node (lf 8412526040113556504708) (lf 8781650062872800903194) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1925325) (lf 17114816699) (lf 1026906487148806168))) (node (node (node (lf 1122313) (lf 7084387492795500675124) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 122059079008326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1794139) (lf 3506487)) (node (node (lf 1220629) (lf 8191246156226359771144) (lf 1220629) (lf 1220629)) (lf 12416622745) (lf 9003074083391570215076) (lf 3342703)) (node (node (lf 2080563215) (lf 8707601874500905631764) (lf 2080563215) (lf 2080563215)) (lf 17114325151) (lf 202317723697200) (lf 1135023667417153620)) (node (node (lf 26940786663433) (lf 8707655926492527198244) (lf 26940786663433) (lf 26940786663433)) (lf 6375989319) (lf 1720444884832075838) (lf 1008889886931681304))))) (node (node (node (node (node (lf 155655) (lf 1134993977985957918) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 8707745998485074772004) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7449731087) (lf 140204511707358)) (node (node (lf 9740205152083657170950) (lf 864793387868880954) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62125695688749) (lf 130856782774366) (lf 62125695688749) (lf 62125695688749)) (lf 6376087579) (lf 3277117)) (node (node (lf 86321931657363) (lf 8781650052977196253192) (lf 86321931657363) (lf 86321931657363)) (lf 16711622809) (lf 15504007367) (lf 3391859)) (node (node (lf 122606218076311) (lf 108861583835156) (lf 122606218076311) (lf 122606218076311)) (lf 11806208975238779568176) (lf 2007251) (lf 94568470151212))) (node (node (node (lf 1204363) (lf 954868684588482624) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 130853695766576) (lf 1417261) (lf 1417261)) (lf 15034073232) (lf 3195149)) (node (node (lf 1206988890263601156) (lf 76974940848136) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 106114751766697) (lf 69825364418639) (lf 3227975)) (node (node (lf 5838675991) (lf 90169349013516) (lf 5838675991) (lf 5838675991)) (lf 68723570860085) (lf 1925227) (lf 3383707)) (node (node (lf 158336117375000) (lf 122055723565076) (lf 158336117375000) (lf 158336117375000)) (lf 55531042054213) (lf 16980549861) (lf 94567664255020))) (node (node (node (lf 4630814725) (lf 783718698971414568) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1622086) (lf 130304007577741) (lf 130304007577741)) (lf 14295802005) (lf 3162395)) (node (node (lf 96217938911367) (lf 84671522357256) (lf 96217938911367) (lf 96217938911367)) (lf 101716973625493) (lf 1859683) (lf 3539287)) (node (node (lf 10268893333) (lf 81373390077966) (lf 10268893333) (lf 10268893333)) (lf 103915996946589) (lf 68727060930605) (lf 107215269888064)) (node (node (lf 125906229436579) (lf 8781442897289941483546) (lf 125906229436579) (lf 125906229436579)) (lf 40136939708425) (lf 8389615723) (lf 1135023663994601556))) (node (node (node (lf 4764852231) (lf 810743595270570030) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 8781713131959281877052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15101255833) (lf 3309873)) (node (node (lf 1543675923) (lf 129751499767816) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 15906676963) (lf 3359079)) (node (node (lf 86322065875085) (lf 108861181181966) (lf 86322065875085) (lf 86322065875085)) (lf 8523341871) (lf 110620845065368920025317422) (lf 954870335466537012)) (node (node (lf 11342766243) (lf 96768029491236) (lf 11342766243) (lf 11342766243)) (lf 1695883) (lf 8389615725) (lf 774702703623634968)))) (node (node (node (node (lf 286739) (lf 1134999475544096808) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 8781541981979301953572) (lf 11879653543) (lf 11879653543)) (lf 1695887) (lf 1148555359906676926)) (node (node (lf 756683911430455428) (lf 1026926274868215872) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695672361) (lf 14698569883) (lf 3440961)) (node (node (lf 117108525703317) (lf 78074720927756) (lf 117108525703317) (lf 117108525703317)) (lf 11585104751533025091610) (lf 131407143297191) (lf 3408249)) (node (node (lf 999886538786652302) (lf 1212436) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115624304816) (lf 137455329886418) (lf 125354795728996))) (node (node (node (lf 1597603) (lf 1026943870812586080) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 122058407919676) (lf 33538393350157) (lf 33538393350157)) (lf 14698586323) (lf 3326221)) (node (node (lf 6346382602072256233604) (lf 78074452492296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 797232803100295312) (lf 105785658228184424664121374) (lf 3490121)) (node (node (lf 10268893319) (lf 108861046964236) (lf 10268893319) (lf 10268893319)) (lf 68723839311917) (lf 7449960547) (lf 13087506576)) (node (node (lf 124255955353763) (lf 6493992588950267789338) (lf 124255955353763) (lf 124255955353763)) (lf 1026937276964839618) (lf 16443547829) (lf 98965710766132))) (node (node (node (lf 13221568645) (lf 92366493515816) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 130857722298476) (lf 130304812884109) (lf 130304812884109)) (lf 1540282755446358038) (lf 3178785)) (node (node (lf 7600842271574514024582) (lf 84671522357256) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1098981675520925860) (lf 106993846205060452603936802) (lf 3277149)) (node (node (lf 12416393365) (lf 90169483231246) (lf 12416393365) (lf 12416393365)) (lf 9298023808194401697964) (lf 1135037413930598604) (lf 878307491728326696)) (node (node (lf 125906229469349) (lf 8781532969282489057306) (lf 125906229469349) (lf 125906229469349)) (lf 876623) (lf 8523833403) (lf 1135033559599251558))) (node (node (node (lf 13355786375) (lf 1026916379263565870) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 8707863109667572662340) (lf 131404458762415) (lf 131404458762415)) (lf 16711852185) (lf 3424565)) (node (node (lf 5570256915) (lf 8191147077034557440008) (lf 5570256915) (lf 5570256915)) (lf 4362543145) (lf 16443613413) (lf 3539303)) (node (node (lf 86321998758028) (lf 6493947549655459119124) (lf 86321998758028) (lf 86321998758028)) (lf 12953575583) (lf 1144045712696983758) (lf 954870336271843392)) (node (node (lf 11745419427) (lf 122056797306916) (lf 11745419427) (lf 11745419427)) (lf 8634058124478226382986) (lf 139104664527037) (lf 83570400493592)))) (node (node (node (node (lf 1138821) (lf 1026915283510263852) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 8781713118765142343716) (lf 11879653541) (lf 11879653541)) (lf 16040845519) (lf 3547567)) (node (node (lf 106507) (lf 1135012667535720512) (lf 106507) (lf 106507)) (lf 11216124826914795126824) (lf 8389402715) (lf 3178821)) (node (node (lf 6641530511650192507012) (lf 8191020978444014092300) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104466222637210) (lf 16711999657) (lf 3506553)) (node (node (lf 4362330137) (lf 7305793440084505690132) (lf 4362330137) (lf 4362330137)) (lf 565315) (lf 8121131061) (lf 86871082860574))) (node (node (node (lf 1409359877) (lf 774706002158518302) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723173) (lf 108864805060676) (lf 59927477723173) (lf 59927477723173)) (lf 1744981) (lf 3260687)) (node (node (lf 7527046286980775231620) (lf 6051198663690790535176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1482805) (lf 140202699579551) (lf 3293515)) (node (node (lf 14429708439) (lf 96766418878476) (lf 14429708439) (lf 14429708439)) (lf 139101174472891) (lf 16040943843) (lf 116561319952468)) (node (node (lf 55528357437477) (lf 108861986488346) (lf 55528357437477) (lf 55528357437477)) (lf 56630687899719) (lf 206716307144760) (lf 105562780532800))) (node (node (node (lf 11074183301) (lf 7084360466799689891884) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877965025420) (lf 7305793455477668479024) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14430134471) (lf 3227941)) (node (node (lf 9731956873) (lf 8191093033839028895752) (lf 9731956873) (lf 9731956873)) (lf 1396149973103722518) (lf 15504007331) (lf 3211615)) (node (node (lf 10404368998033136959498) (lf 108861181181966) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1564735) (lf 1135037413527748780) (lf 878307491996762156)) (node (node (lf 8412526040113757855906) (lf 8781541976481743814682) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1695949) (lf 16980598971) (lf 756690509506084888))) (node (node (node (lf 13355901063) (lf 1135002771931070510) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 130855037943876) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 136353804877976) (lf 3408183)) (node (node (lf 14161191059) (lf 8707745983091911983112) (lf 14161191059) (lf 14161191059)) (lf 8120639529) (lf 16443547813) (lf 3342701)) (node (node (lf 1302559) (lf 7231862348601457147924) (lf 1302559) (lf 1302559)) (lf 17114325179) (lf 1144045712428351662) (lf 136352529055816)) (node (node (lf 15503515783) (lf 6936768495413189017636) (lf 15503515783) (lf 15503515783)) (lf 15906480325) (lf 1139548161054703804) (lf 9371900836136794882072)))) (node (node (node (node (lf 1138823) (lf 837768497206870068) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 107763951239216) (lf 12416589993) (lf 12416589993)) (lf 15034073292) (lf 3227913)) (node (node (lf 1171595) (lf 136347495825480) (lf 1171595) (lf 1171595)) (lf 97318524526737) (lf 191323345469524) (lf 3293509)) (node (node (lf 7822230220957683957892) (lf 8191048000041778364428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026805) (lf 15436906664) (lf 3375485)) (node (node (lf 158333969612824) (lf 8191246162823429537812) (lf 158333969612824) (lf 158333969612824)) (lf 1630403) (lf 7852564565) (lf 92368640999464))) (node (node (node (lf 2483134469) (lf 1008893184392626206) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1605700) (lf 97318390243469) (lf 97318390243469)) (lf 12544308434414017740820) (lf 3178773)) (node (node (lf 9961593105863866925062) (lf 8191020976244990836744) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11363716797751741415444) (lf 9371950412022486253726) (lf 3359063)) (node (node (lf 1677893641) (lf 108861046964236) (lf 1677893641) (lf 1677893641)) (lf 106115557138589) (lf 68727060930667) (lf 139651064135806)) (node (node (lf 88255274414894044026257412) (lf 1261594) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1035945575865442498) (lf 16712114361) (lf 125353990062152))) (node (node (node (lf 1105927) (lf 864785691287486508) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 8781541988576371720240) (lf 26941189316623) (lf 26941189316623)) (lf 999917328870719638) (lf 3440943)) (node (node (lf 11879456909) (lf 103363220307976) (lf 11879456909) (lf 11879456909)) (lf 1564839) (lf 59930162520133) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 1163278) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4228341807) (lf 62129856897071) (lf 95665028358190)) (node (node (lf 8412526040113757855876) (lf 122056126218266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1679499) (lf 16846250171) (lf 85772108431384))) (node (node (node (lf 40134926082057) (lf 9297996781644673400884) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 129755660517446) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778331) (lf 3522871)) (node (node (lf 10182836929063844724740) (lf 8707754990291166740488) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12953526441) (lf 1892455) (lf 3441009)) (node (node (lf 4228112399) (lf 90169885884436) (lf 4228112399) (lf 4228112399)) (lf 1581121) (lf 958563) (lf 123158389456992)) (node (node (lf 26940786647049) (lf 7305757420083579682852) (lf 26940786647049) (lf 26940786647049)) (lf 7449731143) (lf 1720444884831944766) (lf 9372062965723380514840))))))
set_option maxRecDepth 524288 in
private def p18953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322339c0350ce51b7e04b8afc8db7026c58d461580821852055c03d01551b561cb8b5e8d8b012c58846b781362c2234ac411152908fe04e823e87530e5c1d443ad872e0eb21d5c39707550ef61cc83bc82b3026c0ac43bb87320eea0abc09b02ad030604c80c08177026405d40bd813202f21dcc39907711a2e1ac8a8c814b025c05240a9812e02a2342c6950d09198634a86608c9b1a2c326463b8d1618ea33dc71d0cf51ad636f86c48d5f1b7c35741a98e0606a2359c7030dc91ab638186ac8d631c8438340f18e4203c2344c6db0d11133e38584ce80271c2c00946a78e161a9a32ac71b0ca9184638d86108cfb1c6c36a45818e121602267c6e1099d0f5635a83d48cf71acc1ea46778d6e0f5232ac6b107a90b5e33e82d68c7b19ec16b46138cee0b5a0d4c655035103c631e80f08027184c00946118c22004a554c40101322aa2580c04f0765057e050815e82c702840b14165814205921dfc39f077d2a5e04f8a96819f027c06741618142058221ac3a1086902d604e80b4816f027405b40af813a02ba1d8c39d07610f161cf83c487830e7c1e044db8746136a1d7c39d075d0ece1ce83b2819b027c06640c9813e0322214c09f085102ce04e80b28163027405846f9881e2cca33cc39d0cf11b6637c86d88157025c0748b0101552d8e34c861c95df10445774b6184d20b9237dc6db0df513d627484f50b1d2d7e020823909c618525adc06b16b52d7627f851e96b701b41724b598a5215a2339cb1d01060bd433946438c86080a311c68b0c452d5e11c89e8812b0884049c093002a0252558c5e90939086e0318b1c83bf0b5c2c08ab10ced075e10d82e48037077c00d81d6885f10bc2494b15962a1532111c22305c919fe16b86950cfd192638e864895d700ac08e46cb95d61b2a5aac5250a4613442884b53809a08740ef4b51873a0fc41d84b4f846624aa5a6c61d0c4f1c743134b4b846628c25a4c4c5083d2d1e1ce805b07651b3e36786f90d392d162ed860a968717a42a54b4195ca15d259fc66505312cf60568730964b0adc08e471387060a62375c7130dd519a63458668885b10b42c747078e0e1602415cb2510552cee028816701ea047a044c02303b1021e0448001010d2ce63158653034d2cde06e84208c831c2c32046478c8e1c6c34b46c38e261b0a59ac1e904ed2cce04f806901ae0322598c6470e36193a597c5390a6e163a35ec3830345191632286bc965b175c18c4b2b8746163a583c2c702390f461e883cd160d2b560698ad4965310dc08e46878df21a1a317c68b0c5d194e37c8652964f1c743654b2590c202b43dd4b23806a029a590c3dd07ae2c7e2848572963b00d40424b1b961e03a4580464b8df2192a58cc1f504ed2c4e58980a6962f152c58ac6f50da12c4e54d854a8ccf1b6c3334afd80822bf2588c22302960242587c097007a0292586c1e315151bd636d86f495cb0ddc57241c586720b44167831700ae071407a803085fb0bf41684b0b810618c6318871b0c351ae635c83d48c3f1c2c30f46f38e3a1bca346c68d0579043e087816e8e8b05bc3a2430386e20c0c1c8472785ba0b640c647258e4e1c92584c4870306055a583c0e902ad2c1657d80a6960718cc34cc71d0d312c060ab8aff953a189257ec0a507522bee317868b0d412be6353870b0c692bde0a6808c8cdf1c4c33746818e4e1a0257ac37904e92bce273858e8327064c15e4af18a0a163a170c59705c12bbe22c84ba955f0dbc1c842e185da0b821f3c22505be0e421efc3e707be107a388c37b0ae519ce10182d7155e196a30bc6170ce50d061a082f90b560b4232ec7030cb91c3e050809f096a063a336c7130e2116e62d385f285c316e415d81938cda1c3a0c7c18f05c2064a576c62715d71c743284ae98b1217c2573c5f308920472382c5ab0be51a4e30b86928ddb1c0c37646458e42191230cc6190e0a1602346c68d0cdb1c843364ae58bba182a33ac6190cea0b5a373c7270dcd1c06381870095c717442c74ae1803e005c0484adf8a160b9256ec5af05a52b6e00f801715b305340484ad793ce289411c89288d7f08ec50e46438dce1c9c32d427b8e4e1afa13cc27905be09ea2fcc1010d3a17d637c8642872717e42c185f4871f0e4c16c838e95ab014c54c4ad3813a01440584a9588b20f0234dc70b0d3519e602a8a948cbf099c16b865f0e2619e21e1c39f07852b4604e805507f202ca11fc23f0165032e04f80ca959f00fc11580a7159b0a5c332c6270e3a199254cc09d1531185605386290c2a1a6c1d54acb8c562b2637c86ce958f0e5c27183aa958b0e5c271804707552b0e0f881ef0ae52b061f9802f0052103429883ee957f1a7c32cc6db0cb12af629885529577098c05f4ab9881e108a55bc48d07dd195e01f8657014f025c0534ab5808e07fc1e38063010902fe04c80be956708840474ab18e421c1a351c71b0d4515262bc8548955f1c9c33a4aad842a023a555c13f03412aa603380be954f08740474aa587e62a8e20684229543189454fc71b0c612a7638d864695371bd436d862c95330fd40594657837a18a438586568853103c0654427884e0f5c214410b8856113a083c107021600c254bc41b019d2a561fc83b2952707d42884a9189921392547c21f041e0b92546c2e9063e0e1a545c4c90a01072e0e181cb0061) (ReplayFast.packedGroup 6 0xeee03183ba990308cc0534c7f8b0a112a63ec4f30aa12cde1fa8b3698f7127421acb810da503e607c843498f32bfc05242138716084c15a4c5b98b602a2085c12902152f7e1fa8bde878b01e41e24bd380ee2f4a1d8c3f9076131de1be816498eb022c182815295db069c5768b0e98e7103420f4c7180c60f1c0414aeb80ae2bac0ee447388b211ca637c075082a0f025b8c41316e1209e4128827074e20a2636c30107192f7e02480b0944b00545ef442188161082430c2ab071d217602b811d0056076a40ac4010771204e25a837d0c1920464098811063e205242ac23b10a9216e0308c270109216603a83c290af08bc35f8a2490ab08d44f84327864e218442c831f10b90c9e42a885b064e215a42ac323065a2152635c231045a27a2095c12f025600c25e2c03b01052c2e02080a694ab018458580be8d6f2a7454f84050d6d27f60208bc493ef04cc018481b847608e44fb48199032295411a89fc903308bc1158a00826304c401848179032205c2a1881a9803165c600471f8d021c7a582c041160a0ea2634c0610109319e02b81168c2b0e5c30a4c6596b60242631c06116ee18922a5c2330af2152a630c1770975317e242815698bb2c3c62dcacb0935316603383ba98af0fd406980b098ab08cc0544c5387ea108a628c08d011e07a45f740db8092036a627c40f08411bf631786fc8773019c1dc4c4d8bd2127a5bcc48516f1312e367849e989319343694283806a018438e80bd163a020c1b28125050607843394c4780c60ee25fac041014918fe09f80e9020218fc54f8a9d17e931160fd8b1c8837106c0654c438a76095206dc3fb01b5164e04884690781155e2c985b48aa315441ee85568bab00c40f782e48ba7174c2ea83ee86cf0d9c2fe45d18ba217c2620c33f071930fe2e285fc987b01bc1e0846701192c061f88b00987714c42aa4c398ba2182a61bc0df01692b1e1f9841e8c8718a4313869b158e190c1d54c35807e30ce11c80a6986300040524c2f886a2eba616cb670a011a9629385e50aa908fe029823e8c87018c30e86a5010602141dd82f50c85080e17581b90576080c32e867097fb2ff457e4c2b87da154a614c25d15512f0e01b8bc2984f2ddc30d4c25890a126a5d7c5570aa6174c5d74c2387da153a309c179017903c607886129843018c586c0351619307e242867a8cc72a7c3314c1d880a06040604c1b953e303260cc0210121305e221858e960700ec20083c70e422c0c1d541d18b5e074260ac00901092f9612e8be4982704ec08e4abf957e06f2608c007010119de37a8676981f011c27183ac981b019c20080bc83a307441674c0b895611341e04c0984c60302603c06f0bb9301603786e49577101c55d4c03887a2e5c3678b8498030bb42db46958d3a1a842fa86230d2a04025b1c04500c60f1c5b14695800e020a304c0750bbb0e7c34a43778bba0ddc3044bff80c201145b1cbc316c62e5a5fec37502c52e5e0228b9681b7036c5fdc24701652fe60c084c317b10f5656483d497ef2e145e7863b0da52fd603083d097e705e43904bf183e2135c0d745498a521522111c21104452fbe0a8814905c92fb63178b0e97d7100c32a4b618192032c1bc8b60970b130c5c24be981ea058a5f3c61d0c4e2a525f2c177019d13a61d883b309d22e1a0e3c1c700612f8e16c8190974305ec2438156961b2e845e14b07829e2c1a321c1e30c862c322d2c5a50b820b3a598c48502f2055c59881a08c9712140bc864b02ad2f860a58b5a97bf008c0ed4bdd8cea196c1034bdb829e051c1724bd9979e2f5e0d08bd58ca618da56cc04b15b12f4e03c82e4979f10145e743d182f20f4405e4bd181d204025e7c18101792f3622a84349797019c2008179179302f455080a4956f14c40508ab6978f01840414bc5976a02925e1c13f01051b9620986e49783142428f4bbf95f62c42286c5f50c550f1628683c4977b08ac0534b9987ee2e625ddcbb315512ee608b85b102312ede0538bb595f60eaa5d9c6330c4e029a5d8c535175f14cc2c74bad822e04642d882ce97570eec12e84ff0ae52ea607b843495f300ac0ec412187762be4554411b8242006408d4ba7845607fc5918b4d16392e96247858e97470dcc5964ba1969a02925cfc5310482154a5cec22b156a2d345914b9b887a1b7a5ccc4f116012e5e21e83a8972b18cc31380a8972713c433c4b91848e2b42579c4ef15e5139627286b30b012e3e1eb83e50aa52e36376863c89b7101c26d4b8b89ba154a5c4c5350a662e1e22084450b1d2e1623f849a97071a845c0c62f01492dfe31280a496fb13cc2a94b7b8b5217ca323c64716f303a40ab4b77953e02f2325c64b0c6e02f25bac5ad0895191e3238b1096e7163427e4b718a120efa55bc417156d2dbe22c83be96db0f1c1d44b6b8d92126a5b4c3f900aa02c226dc061157506b60d684da96cf1ac43744b65889a0ef25afc47f0d711cae24281588d0b1a143954b33807a029a58fc50b0ae52c6e1e9849c962310f41d64b09953a12140ab80110ca92bf607a8160952b00d40524a8d88262c7a055c48701551c8603080bc89d708cc59144db89d6141426d471d80c202fa38dc41500ea033a385c21d01211c2625e87078bba0ddc18c470384c62aa235bc1830d6e001c05e45698a52098c2b446e58a120f0a370c41500ea)) (q (ReplayFast.packedGroup 6 0x4940414d8197a617726bfcba502c935f66bd85a70a4916ae27b85ab003535ee292852309a213f2092c12506ca35e613286729aef138c2a64d7587c20f642124d73829e112423d4d7180ea0f026a0cba102f635026b7c37f034d34ae1648d2a859b16f416684490b65217626e885c99d307fc6748bbc8957100c2554333856e0cca671c4c319c535b60fd82b7003531360a6870a965b10f423f8c4c94cf03cc533433786d60cdc5964d6b8672045a6b4c47b0886117a6b3c5c1061135961e3821a960f015c5834c7998f22e826b1c55b095135862d384fc85830b041844acd959a32026afc5050a452f0e23d8bc30a49279e11c89e69abb137430a4aa7809a2a9a6adc5c108f1356611589f08c8f12143234d21880634826abc5c10a45355622482cd023931266a88c4916f1354e226817719f935462428d4f887a126a6a6c5c105c930562948bea8d9717a436543ff8a520ffc32a404780762b14271822d03fe1a8402386231829042e35a810a8d2b00ec09f8b97087a1a52244c4430911352e22a858e890f05ec24384ae94cf03d40c8448981ee1222532ca6514cd35262ee8a4a9a8f1b94516485d886e2172532c6e514c9351630185e297d3059c5f44859882a21626a1c59f0dc72a4454586e70dc535060d080e5182534ee0a58d3a8e1701343854d3f865a0b8210cc00318bd02be0b680ae8417086410582e496530394594416382d2058a69ec12d05c934ee1638c668e2708c43894d3982f61af2697c04d043234ba69bc02b03a92d0e1188b428d97069c36584a0837b196430f81bc9a6b03d40b481189a671b245584d318422142c2914b6b88fe130c21e8b6a83af08340eb4d2f858e0752696c6f50a9912ae0bd848709552c5e55885e9162d34ae07a816918cd34a621e8b849a43026c6904d19891a3462665c1671995074e13680cd06de0ac20e3c1d3038d0d0600d834105692be600c8af89a4f05d468c81729a4b0f6c1f6855496c301cc5b04d2393e608d45194d1187ae3442623c3ff188d3486243865495d70b24575801b178704ec0fd808681ff04fc5e1800701fd0566243817b02b11a1e05386870665347e07a816900ae0b2408f4c4181ae31025d2c4911749347622b858e9a37007401781d49a3303d40b24d178b5e0b3a646c13705c90d561a7815b06a931062078c88957f0b2400d4047808e2afa323c0450c8d2c2604d8b089737101464645698af215a21dcc401077111ce26284728c7f00dc31f4857863a215a40dc23310351afe11986be96af08ec5ab42f985f231025bec24116f9133e1cb8b9a87370e6c2674b11808a2c4268ac3f119c1344e0708bd898db0dbc6364c5986ba171261bc40118b12f361fa8c36891312245e64c9581ae32521d8c055076106b629b81ac9a230f942aa4d0f80de2ab22c9c51f0a4a164c2884d0d844203840498d0b855e0ad41b68c6c9a1304b40ca4ceb881633aa683c409191134160708c889a070be41c84d018af2159a67fc21d012533f623f84aa99f703042b284ae99f3053404a4ab381c22aca556c04d15591c46388856e997f013465f4cf78d2e0eaa648c05719212efe0208bbf161d33d621e8c0e8d0b035c3424c5d898611fc62e4bed97da1b4a556c0e1155933ce0268aac95ef012c06b806915ed33c627f8b6509752fbe5f7809099df013c5594ced88120f025efc0dd17bd33ae1f9842499d32d340434ce788b22dc2672c061179d338e23f849c96570e845954ce18812108a66fcbab0c3506f60408009037913e627c8b4699bb11841e04cdb88c20efa66cc39908fe0ff432a4b9181be2e4266ac3f719a9335e23f849e99ab13c41d94cd387ee13c41d74cd1880a302a55fcabf07550ee61e383b8992f060420284c308fe325a667c45908e9314602880b697d711fc5f54bd987e22a8a5d1c06901aa106a37cc18117b11a1603486f918a232522bbc33d17450d8e1b185cf061a1a142fe45718aee0f942b84ccd87f602da665c0f502bd332622d84ba998f07942af8a8a998b0bdc2db427f86f209fa661c37304e90af62ce82bc998316ac1674cbf842a076265ec5cb061d18361bd860c8b8b17142ff4cbb86e60c6a631c3730ae930ce6318a9495ff01046198afb181d055e242815715fe02a25f3c03500c22f9c0424cb989ba27f265accb502ad32de1b7838c975710045d546878d0e18aa65ac3cd0179196e392865a9967187c0404c5186f23142649c0dd1925325e64b84aa8dbb18ec36e4cb186860e3a657c29705de0a625dec03f177932b618882769957059c5694ca989b6098c331c663052d014e0298249016d329e1828224994b05dc0664ca385c608925b7c41116dd328609d81a6993f089c0544c9d80ca05f405e4c9b829a024a613cc270105106e138841a811300540444c99881201bc1e14c978dba18ec05e4c9580d210a2649c0491531324616481d4991f01d437244fb959602a2276c4fb09da163a615c1fb09ba006a281c3db185513260f184c90a0532360c0885a991705fc3904c838802320a644c3f308452d1e1f88b46990f13cc1fd824d15792eae0338a9f0d462eac05f423f87ea037c11f4c3d898a108259bc04901ba102461e8b369563130c23f8ab0990b0fc41d74b67899214b45b38a8a981711fc33e8a9f09862f3c0c0805f1815320e3518a9f00ce0ee405e844d18c1) (q (ReplayFast.packedGroup 6 0x10405386250c561a8c56482f507720aa4644842707ca2394260854f08fe1b7e2f2849c8773147c27f8c3712050bd63218b8f05e90d960208409014e18943218cd111c90bd602080a70c562b241f9841f098215442f2849d08fe2392085c625153e23945f088e281ef03c44af81250082361459186250c522c1454f86a30c3e042c07b8643048301845e78a4081ef0104092895f164618a434d83ab09ba03c430f8c6903f62c1421b8d8502760fcc204841f0a4a11942de83c10042005408e80f7048209142d2410b808231a417a806108020ee41dd8c0d1552049c0f1836505ae2f3c08540f7975e03dc61746738082029c5828629086e1a6c1d584dd0ce60884025814d15b214940108023023a16941208cbe8ce72c1421b8041014e18a434d83ab09ba088412285510096053456c8021023a0d2c08c46438816131456345ab84d615ca1b5c4dd16b906ce1b582b281e333e4092895b01e203fc02080a7160a189421b8a9f036624142028bcf00ce23fc2048c0a8367102c262841f07b6320c47f84730bba116414185c1163903c607e80ff00820e5c1408d851646018409d86250c522c1454f86a30c3e1a6c21b8c69075607ec17a84dd027a2f3c28f84ff186e10e4078840714fe2f043218a8281e32a7c0308c69012e02fc64581e10ce606cc07886108507131457740f197e6322c078412591e20c741138d0d024a089c478823500820e5c1408283115e015c10b84f318fa022428181d915f216ac1f98ac1175e1b7c05284370c4a30bc351844d102a234422b88e291a301040528625153e01845e78d8d1a922912457c22711e208d4092828305020fcc4fe84dd157a23446b689f2850701041cb83f3129e085c2798c7d16fa2e7c57c85ab1762257445786df014a10dc3128c2f0d461134623845712ad0496478831d044e3434478823501fe0104140895b13fa029426e86250c522a7c30f8125042e239c6c68283149e10045e08a42824b029431388d9024a365c5f38a17080207ec50648f192b2089c686822711e20fcc4ac828112a627f426e8abd0aa2154c29a8961042e16ac2f949619a46237c6858d6c91e3256411380ff0502258450088f101c208846d04a01844e01044fe80a517ce137431381fb036e28046c58d8d01121004532495999f2089c0208abf03f6366c4ac8be71b4925660fd88af044e01044fe80a509ba18a431585510c3e2b242f280850436017c4ab8ce30bba25626cdc0ff11ce2afc0fd8be712b52afe1138041157e368c6cd8da593fa029426e862b171e154456485e5158e131467188e49b37366c11383f300820a0403089fd014a2f9c26e8625036e2af42a88a9f1ada17bc5e78baf0912284a6d1c3f3044e01044fe80a509ba18ac2a88ac90bca17bc6718baf0912256255fcda319722afa6d1c0ff11ce0a0407f895b008227f40528be709ba189c0db8d971b1a100450b8a0d978228326d0c2af056a0db43c8451d83ea1472617c503185d367e0bc8c5e9b3b05346954d9b89e62afa6ccc9fd014a2f9c31381b71b15365e6c588d89a1706dc5f3495b81fe256a092c12511b1333e10a8cce97c3060460647918096023c5f0809281ff1e4407f822101c2109c0498d0b044e35762388d5d0a49361e55980931b0701b42388b549afb0b9413582b31af30dc42ba4d4780de2b62667c0e1193509ae1358cce8f2303fc3c8823d1af92bf60b48afc8f2303fc0708d470a760e941108427012635e430a87910f81106620c818b0191351e11380ff1a8e35f610a804d01c22acc15a821300da01ac1c482e49a8f03fc070853b074a088404984271a8e35e62388d7c99f3038467c4d478f82151c3e14ccf84de0b9258ecbd315d70df425c47a99552157c61b40ff81fe23aa36aca8f055d13561d184d507dd0d061c582b285f3131421340ff85f203fc30a82170daa03645758341047a2c721a0c4dd0f520d042a187aa95d71b5406c80ff05f2185426e8041014e18a430f8b05086e2bac58ec53b0f820e4c3c8c5430f851b5617c821701fe185426e851f09fe010405386250d461b544af8c37148d1b5602080a70c2a137410b851f050214244af8d8514a604f403086290c3e189454f86d5080e322c6bc80be85f303fc30a853b01460be406c87a70f8209642a187c3069a1e2217cc04101fe029c30a84dd0c52187c31286a30daa0a0417c8061163a07ec28f84ff186e27b40208bc11b05190e2628cce85f31b544a840ff9b32089c10b80ff01b2103c0e982b513fa13742a2801b05f21e4207fc217044e0a0402080a513fa189431484dd153e187c320808901fe351c4a380611b2e2f3c32189890bba261a6a3c22713fa13740448041014a08ec1408d87157e365c51986431a8d36666cc80d913fa15143e04d998daa0a04020894f17ce02944fe8d8d03f6190c26e89f3178227b26cbc6d51adb01046c64aeb847a2baa07fc13f01fd2cce0fd801a81ff021c6b680fe95f72ccc57d8b109b2b2b940b24d93880a19526c7c5090dca104c5b88bc10a46115c27b85c1165e363a6c8c23d0559363e3888bd29b1b04940524c2780c2309a6c5c61d0c660a0a6c1c8db1b06286a6c4c3e307b6108a321c0410c85361e55f89528c8710043214d8596462d345e34d83824a2c8a55fc23d157d2ede26e8bb6824b101c03086250c522a7c30f80bd017e) (ReplayFast.packedGroup 6 0x162427e407381be01440578855072601ca063c5fd0af61c04394407380a2037c54c81310fa601cc17982f70f760a9c3d1407381be1f441fa8ce102621f4c02880b119562a64057828102261c3438a87010af6156403987bb053a0a9c3d687a3026606cc2b081e10f6a1f3c3ea835f06e219d409182e70f3a031c094860f15ba1f22039c28101be1f4402883f5016204c43e981130e2a1c042bd87190d2619743868a99015e01cc3e7855f0aba1eb43ea829b0e0e1e8c3da81e30d160d6433a82070f6604f408440738502037c3e8805107ea02c409887d302261c54380857b0ab21c643498ce119562a64057823f03721eb414d8a93026616143da868b06b21ecc1c3810d059e1e0c16c819700e506e61bf85590fa20a0412e856105661f54107821f0e0e14443da85850d163302089c5b7180216543d981130f8d06ce0f2855f0af61bfc375866d0a0215fc2db407380e61e72099c31706e606ca098ca0d01be1f0c11f80af0b4a1ecc02883f519562a6407e8ce10846109c205840f031e1e7409887cd0a32144c3d187cf02661eb414e87bb08e2065c3c141338fa2157c64d847108ca1e0c3e4807f076e2402098c0df081e102c0c7879d0fa20a0409887a305360a9c28b87ad0f761f3c1ad82e903ca157c66386ef0cc219fc0be82668263168417581b9057e19c432e820900fe11c43c14109821a1e0a063c0df09c901ce06f83f51956014418e83170f6a1cf4058823f013a0e343dd831f0f6604240988191031a04cc03980c706620aca099c40b01be08fc1fa809d0062032c0f781af0266136425883ee82630b741718135059e1614098438d81be2a6411f8281063a027414e82a70f5a1e8c0f0835f071a0b9e3e88191031a04cc05c84b5096632dc63687d50f920b9c3c185610cbd0e3639e831d05ba0b8c09a838d02621eec2c2831f19830b3c3d9471f82da1c7a16fc2df05b20892129c253153132fe1fa80dd187932ce2468c959a322bf43844be1880a2f8262ec6b718a318945fa4ba388fe2e8c6994aef891a2bba623c3f1187930c6205841e952f10f462e427384e62a5a613c491091e13d238fc3fb049e3142187c5cb0bd61c7c1874add8b12162c22f82e30a2121fe17d8cc090fb07a456e433185f60b92194c331065221f22cbc40f083d064e2cb819318010cae190832f065621fa495c2f51255306e027885780de024236ac8570da92e7e1fa8b9e8b7f16fc6b942cd89ee0b32605c0571aa9279e11989e6842708f41094569880e15a2506c3f514192ff607a8bfc96cf13845b34c098bb20fba306c8130c1a03325fdc0e105f12d262058b4897cf07fc01a8bbd0cae18a40048cb297c3302c64b862518612ede21b8abe824315d42b7825d09fe04825d6c40501322a7c32a800b179d2e8e1cc83fe9613101c0bc8b090c4a029400080030c951b5635f8a30807300e40ff808483a7106c038827103a61b525d0c24d0aa52e7e06e842297071c4413a4b818ade1c445a24b57878e337a5a9c0d319112d0e2308c6e8a9714a42a54a8d878e2eaa223c6e50a122a3403b82a31aae09aa02cc059088d2c762038c08963703642144af98bd228d2576c2331ab124de4a189370af22512574cc830c49206e2d38ae909f9206640d881884fb0de413e4add86f232322eac0410baa029a569c04117060eb2331c663017d2b060338bf6888f111c5a84abf970a2fdc36980011701058e2488162955b01bc1e18515011d2a0e0208397012e121432a8b7e94cb05b45694a178a5215e45a14a0d81be2a8a272c4c50265132e26585410b8e13923d1c80f015a1e8a411c16b00a520860bc8c0c903f02a4316862b0dea2b2458d854c90232044411881f06422082411c32b064a208a500c05705920772097c12d025e0322098c1af02620b92219c0cb06f20322210c06102f2192c0018c2682670fd421040fb886604cc07d465f824e197a4fec5090a4525861ed8aee92bb092c1a7495b87ee13c42a74959849613cc5a9495787061d5a4a9caa117e9253e12181709293306c31249478a2611da346c2e9063e1a3434546ad849e3332189ca9d1a4200445d0416381ea0c4c0b145818d5a1602478cacb094102be02880ae91a310dc1d845d58baa18a2459c5e50941155e3368556815705ec05548af878e308242ac3fb17f51efe07a81628f5f090c0b58bcc8ce717a425040af848602ba2eac69b07590f960968bac84d3345c660855081ab325413480d5081e2e8c1108093084e11c45aa84671ae10bd65ab82f4877333444824365868e047217ac855146107ce11a8a30824b01bc67640f180820494078822107e603846708d05154a109c04981f3044e0bd20f9c2af171e139c2388a930a4506d62ea81f305c903c62678365024a03c40da88b90082029c3128a9f00c22f3c3218988836b03c445c83651972049407883f3044e2af44c6840703690d9607884cf128d06d60208d98824b03c4092822101c206d42138d5d01250bd605386290d360eac26e81b788e214920dac22101c2089c15782b506da024c180837f084e130409d80ff0f3e2bb40708b5b155a25f40db81b50f7e2b743d7412581e203fc17a80f106ca0184586812486cb03fc4a4869511650bd626788c0824b03fc4c540f78812107a078c0f701e2049433940f781e2257c092804101ee2edc321836507e6)))) (q (q (ReplayFast.packedGroup 6 0x28a451a822715220e0c398811301ae0e74145809112ca2e54554409183f60f6400e802507c22c2c31586530122107a089c38f145228d41c187470e62011c1f483d9073a00741f0802d01c61db420f84c105da18b431581dd0d12194c56486bd034e05dc03f8b4902ea349c484830b0666044a176cb23161623ea0eec383004a0f84316862b0cce194c14a8be50d7902ce5488227008e2ae451480b30e762184154829f01c21dc43a8876103ba0bb445683c70ee90bb654882271616189454f8a290d1622d42008c9d05dd0776023839d1272259447d8b230c4a2a7c6068ce5033629c4262877e8167036439d40918122130465040b18e72157439f4053926a011e1f583d9003a011c0ee80530162037c1c7824f0d5a0d142aa40b187b2007405980b110aa32c20eec04703ba091c127824883bb011c3b18a31073e0bb438f81dc86430b7c13a42ed87b2007405980df049328a41c18a3480a7011c1f583d90742014c17687c90aaa175c57940538ed20bb402387711536014c51a83eb07b2007405987570aaa0c8406f887f155a28a2029c0470e3e1d8c518839f03b9011e566804700a628a42658421049228d4118875705db2cf43a342498ec6011c51883d9073e1f1c0eeca4711d62d8c4c7405387d60fa41ec802f003a0e3c0298249067e0cd41a28d1b03ba0bfc1c883710bc60bb21f3c2ff07cd18c61e3876c89972b342658a19073e28c43b18ad7121610841ec801d145218c44b580d318ae02cc65887308c6307fc31844cb8ec60e7c5188ad7084208fc265838f0ed918c601d839f14fe0fac1f087490c622a22265ca3107b20e7c26544218ec628c41ec839f008e08fc5148421070628d4265c2490f8e2b5456e4421808e06c43b18a3107b20e7c5988a350492208c3e38ad50842240c46788b5118603a420080670c9510861ca839f0842268c4b389d9087a18fa210c3c700c61a544a58973013210044108179090a10843258633160606740778b270cf61384265849c966308fc1c18a2895bb242c56b896b17fe26aa023cacd14521d8c518839f15ba294402389f495db0e7c56ec8eb078e291a56bca7f078e242a023c04711d52b361ec83e101be108a3b1c3e1173d1d5600e802515650c861908757064a1d8a190c321063e1d5255cc281146a0e3c1c18770955b0a3c3a74a9b87d60f642798ba095230e7c52347b3803a00b421b83a70f6528c61ce8a3e8d6b0a345144009801e002454e8a9f0d6928760168161067605924fbc531081a15d24acc3fd00ce060405e894f97aa1af235ac17919691ace5f6849e8c8b28d41178a2882630e8c09844e58af208cc272826300022b32103c207161d074e20680d903a50c1618286b28bef175c2fb436f86de0db406641278856049c322843e83d707940f541458576051454841b3869206ca16bc2d70d6a114a013c027002e045a494c56f03ea15d2121c24319251b7636e84ae85df0d6c0f082ef17b92496298856e91a311ec23a85bd1a95203e53e8c5d13b1202e1f88c4e8967098c51e4431896610c4499433186621b541188928896710c42594809809e2d42359c1e90d651f560208c808fa3102456347cf99022a8455d47cd84562f9a3e4c3f30aa50b6616e82d903290d961b281188f8f05b402947c388122ab23dac7ad0aa91ece08e82b700090bb627b8b2a83270bb40c947ad8bda17bc59547a3887a0e5c24d86c90d9a195434d852717162c42352cb270cf61a9424e45cd88fe17323cec4c519d51e4e24681608de308cc2a486f10dee2a7c3178abb000232023c6c4af04ba17ec2ba4719845a07fc38c45fd87e613bc2fe85548b331664265478b886606423c1c3f31579143e03c850f07851d2e0e6851a8e932d5c634463180c231a43188aba8e7b31cc2848cda8e3315e4654471581ba0fd4551470582760f5a377cad1129e2da2375c3f30afd1b8e16489588c330fc41d945fd8bda163a2e6c0991b2514be39285cd0c3214bc2fe46b386f234f2338c59d065a0aea1a5c34b0e0904e609c89f6828b1acc3384127824e051235cc119023a0b240b946938bca31ea345c3c701e1198e1e383ba8cc304fc0748b308cbf091c5c7465d81be183e1fa8ce08bb3334431245b7889a099a2dac529080e1ae22cac0e1154516261f88b488b0b0fc42bfc0d915711436468863e89b300d426c80a689fb2c8c54d854889cb098c203866289b32d346b244b7896e0df409b860b0b16117a269ca1f046624b225ac5950b6912ce56b822d12490f5e01e83d6816f0fd405b44b1901e202c24c880888632bb456b4183830631221ebcb0f0a1a04121dbc43108950e363a4874b00610d7e17b8c30866328745a78a30862f0b7c29242f787ae0f6c25e42f386de0642173c1ab03b10b3e5478524857f13cc29242a7847628aa14ec7950f1a12643c541eb8abe1b8a099c1eb026509f60f480c504f90a6e1828c750116328a133c061192d083e04c8a9f0caa02f423e8c60841318ec672420795422f3a0f7c04117662f3a0f3c7111871070601d8bb5164504860338401024106ee59c8a948373060458e41b3839221fa099c1e7006104c62698030825316ec3c9411389862e140d38437182504362ec860681a3087464d40af81a20fd455c4005838200140dd4073815e01cc2f4805101be215452840af81be02bc51a41098b06) (ReplayFast.packedGroup 6 0xdb6066807106fa06421acc3a91a860eaa1a0c6a50c650cfe10f834083cf079c492433986e230e217dc47b067211e2169c5b105f60b4a19cc5ad08590cd60928c991602202428a846318350cce24286da838b103c5a9412d80760eb2082c01d01ea01445f4816117fa065416c812d026a2ee40e28116820704140018102865f019c200864b00062f2a0fbc2d907ca06520e7c2fb039e345a0f8c01d03e207dc0184329803a2d14604860a86472e5441042ef85d20bba187c263061b01045dd408b8116329a177c32d05790aae2e5835906460c3213ec03b18e108d6197832883df103456341d3854609f2089c4130a1d03fe2948b6681630cec38340538b461742023c36d1af100be2698a3a805b25542598a1e804b0ba4338401d873a28fc0238a9102260074017839f00a603fc4858ad7184226ac0128a29005a2e7418e8a191402324416485190eca064c3bb402580a6044c02380ff073e2b5c00e83d9074600941f080f101b22c6c0e984250e7602c406440ff80a600741f583d907460e842a980ff0bfa00b207fc3d900a62a4407f83c70afe03c207fc3eb003a0f642a984f30aaa014c548811311b61eb42bf8a35116a08d403381ef16922422058ca931512204c0584047873a28fc02980471522044c1ec804101fe0f1c2bf8b49116a24242008067031706045e44047808e24d45148113073a025c119818b11f613ac31282ab152200741ec839d0eb62d2429e8cd914e10aae1ce8a91022623ec275862d0dea18941198097003a0f642a48a7718e61304262875b14e2207c29f8cd88317062c0898aec831728a4119801d0eb1044e1cf8a470eaa014c016801d07d60f6451887b500a628a404883d905de257c03381ef01672d24526409184662942016c6451452007451a838f12ad00760898091003a00b415580b306ca04ec19940b3808e02cc261894114620e7c49f8091063a0e5448d843d0e5a1d341a6834706860cec0b7877d0ece1dbc3b581550316125c2ce819b06b2243c606830f080218cc33d86990a822c42199c04701660aac0898a31073e24fc048801d005a0d940a688ad00760f1c638861d0d320ea424c802f003a0094016838d069a1de2155c113146202cc023839f127e0ccc1558941098a1d0c3bd843d1236053445683c70ee50aae19981130166011c1cf893f1462024400e8335121e1a14456803b078e31c460186211236194c155892302f6068219ac0b3008e0e7c49f806717f10cce0898a310166011c1cf893f01220074016813b06ca246c21e813f0e6e1dec45680d7098a243c0eecac11281044e0598047073e24fc1ec801d086e044c4568685121e019c5fb8b491281044e21b8a310166011c1cf893f00760f1c1d486a10c4607744918113008e02cc04883e9003a00b409d813f12361efc0b48d6a83bb02cc023839f127e28c401d8437078e0ea435086230d3a2b242fa8697153a0fac1f4839507c2026c24281dd170a126c24f891b128213042f284491656044c0cc872b0616178c301894507fe2b1c4a14113873e011c059893f00c628c41e38bc4816702cc08982ef87b20f8406b842285570fa400e802d0f7e05a419c811e81670bbc04881130556062c1138a31161618ac5648909170a024408982ab03160bbc48480b302ee089c5188b0b0c56194c00e802d086e10f426188c306660682177c09102260aac0c58a91044e28c458586290d36187c31286a30082007401683c7115e35946388b05075607ec09d843709ba0d944d383fd16ba0eea155ca91022628c4113801d05560bbc19f8b0501ae10dc19a88ce867f0aac5488113146200741778734866b0aac548822714622c2c314861f0082024400e802d115e31c44b9833382760d92177c3c70d0a233a155c2ab086e089c5188b0b022618ac5648485093613041ec859685572a440898a310556011c017801d004a00b40b7874d0e5e10f406b88c3078e0e32155c01d005a02441b28a31044e2c2c54880410c52187c09d8c71029a23aa0eecd5117a206645bc418b831602ca089ca9112be089c5188b0b0c4a2a7c0208091179630340bb89bf01670fa450e409187c20f6404881dd01220f641f08113004a024458d80b31522089c1ec83e1083e0aac17780f085570f841ec841f073a0aaa177c3c7098a22d448482ed80ce07ba155c8fb12ca0bb40318625153e13145e78a7083bb0a7c21141a7806a2952059c09107b20f84059811381c2108a059c047012202cc1d1802507c20e7c4568113121e036458d80c9083635d4549881301622512089c1a702262a441ce804712720f1c01d809101660fac1f082ab0c362f1c0ee8197053e303431a86a7186e13fc2b989450abe1d72155c04707d60f8454f86a317561ea44a241dd87c20f6421141a781220f641f082ab0845044e1ce8047127218c45484091952228d4023839d14520e3c04889390706044c31888ac8227011c1c1873101ae243c02383d907c2107c2608b4912b22502048c38f14522a4451a8227008e0f641f083830e621d1c08980d701221d3c045876d083e069c585862d0c56199c32c8ac9052a09740ee821d169225440ba89690f662e120eeca3507c20f6420f84c1161618ac32986bd02ee189454f804707d60fa403381ef0e062d246938b41150d069e2608a29146a0e744b28959098a29c2048c38f0166)) (q (ReplayFast.packedGroup 6 0xc1c0a945d1980a19c42f085d10472138c57d45d188260ce42e8476993f631744d746718ce2178460280b90227283408983f5013a104c2848b7119ce31cc23289fd05be09d419485708ce3301445345e18bc21da460288e111ce339c45c876f11ca1f543158ac90c4a0e5c21e8bbf0ce217323b7cce71176104c19c88ee8edb2f844ca47698bc2301447087690ed622e4209833911c91dae1fa8b488ed3229420980b901c60ce417c88aa867333445b540478672011a0f3c40d03cd1d9e2008399013219542938baa8b231644662476599060fb454647638b0e2dca2ecc5090bb21b921b4c0e3081a14243728ce100f20da23b0c0c10c491ad642f88630d6a214a3aec0e1084d1d6e3ab81728eb3038c3c2475787e614c43c1834d0a9d1d561238bcc836b06d41ca439f880a162c4804319957e29ea0fbc53107e60284206839509220e7c07a8167063207da060c405153e19f406084af04ba17ec4fb41f799960c9c0fb47518466293a3a7c4371011074e3ed87df0e9e0a4c0e987d68e9f1f6414687de8e9b05e40c089dc8c0b18141ee840d083a0c9c17b474993b60cbc53c473d865e2732365caf51986059229cc3830d95140e206873c855f301449f414b82960aba1ffc53907fd052e10a80e1081a2a9c67f8aa300da01ac0a583dd1af90abe0708221055e1e42276c21d0fa21a2423882be88bb05dc6068a2084772fd458788bc834f101c0d3825d08b907ce0f9823a8257123c24884ed0a0500c6050812b00611c2624687091a311d1e5eb87208e8705d41c98af90fc11cae0708d0f042a0134395472f813618cc309472b95661cac67f4497892e1cba0c1c8d5116e060c46247138a523402307c4c30e2504160b3810486ef339c1bb43e387da0f8a24bc0e10c1d0bf61f9849685b70b6c17e473f87e630ea07cc48f01f10e7e1f9839e820b0284082473b873a17c2095c12b00f51ce657987c8847708ec46c4229870608a414a473782f2270a1e1c4090786336c00a8b50846b08d451a473590e6211c149886a8e6306040bc891e8e5f037c21380490442361a396c22101c233bc049872b9b06109a389c397012e2fd42aa86248e0f34a448d46f78b822d5235ec17913710f4e11b843d07a5011621e80448d3f301c4d242d184960b42323cbf502f21af22aac67d0aa9177e271853c8ac305dc02f8b768aab11fc6b18bea89eb05dc577423b8476234a22ec7f10fd215843f74415847208ec4ff43af89ea0eba10cc6270c920864052433382f20cca074c5df01d110460ba87948657339c19543fb882a01d422e84590aa905c612383fb10aa02d4028817086ef10441bb44bf88fe2eb2195c50908261b942d6802104de0cac388857107da31da1bbc5dd08b2123401084bf06ee05922fcc46718dd178610b8d8e81d317841ca404581d20114242853d1622191c0cc85f88cd315e450b82630dee19a438943d38bd2138c60787070d3e0f4c69647079896303a36dc4c30302253c0dc46cf845e2d2a032c23300ca029a35ecaa11639019631680650c491ae61178b3f01511ab61318a448d430e4c0b185f08aa7301c52e400382ae000c2a9437985960de234ec48508fe274a34ac9490151132611c84c902ad019633386fb153e0192344c04d043a215a342c4d905160c3233dc43706c919ce202858a8ce3150466b458b806a162a322cc6f1aa61c6a318c47f0986316a099c133044915a609f87cc8acf15cc1938ade8993003c32b436987ba12ca032c2330af214a413184070de2139455d85690e062c74657856703c61324032836917190fa6299853507d1188e2038bf28c0f010463d410d821a181c2ed8394877f115c1df41cb813e075c03881ca87c70f8c5c042038b42080a24bc4f3092d122e29c848a866314ec198462180ae1ae20a2c5a1028916d604c85b485fb0b8c5b04029843a013400f802905fa076a22fc5170965079e29881e686e7110c5d4432b95ca0dcc2b841398272117a023c047065516ce2f785b28c3b18744b18179139518760c0817b129917f600c8d368beb0df419445a98c8a24d2245c48b1a890de6224811a84e7062413943159afe0c5418c432b925209d42ba432786fa0de42ba43258b522b8a0b0cba502c108d61958327046a220c192888886570dfc19583268bc704fc0308bf886331c1c63183188bb301e425945d380a2059c66645d199ce235a2d8c5d9014916b6372807717a62a3c2e089fc8b1701840c5457f9732295a2aac78b0191154e0038bc88aa3012c0184549807e17540df84371649143e287892e8a7b2c443678d4e8a2309442a8450f8456288217ec70b15b20bf2269c5bd08ed132e2858d4c8897162c2c1844a823f03d40b4811e8063028407a803089672e0c2b9449f873a17ca24bc24b157910b62de8524884b07c42884421845e28aa20dc22f14650ffe301812087f333c42b943ef8bca23c20f9c23903e50fae56488b30a9d0fa65c38cd287cb186c13e43e18d2e2e5a1ecc38f04921eda1d1cb5b17dd01562f4805507f20ec41d9843709ba2c5433943a18032306204dc09b183d0abe13782af05660e2412c41b5873a124a00ec01d036904e600e813882670074099412b803a04aa1cfc01d156d071e00e81c6873b00742e94395803a0fba083c01d020d072e00e81ca80630074018438d849631f21b8c0231a5d) (q (ReplayFast.packedGroup 6 0xc435e824d14f9065601c807d01720fd43e3811303020934523403180a205b407a8163020a123c1f1850b0a0a2fc42c780311771031e4a0814919ca18ec202807d0172065406380e301320e4c1ec838f0492099c1b983c70f761ee4226853f16e224f2063c0c7126109361e3840100761c84581885b0c6a13740fd86a7099e147a063c0b9049a063c67286370db2194c3198b270c76060420282810ab202640b9880508fe130c1b98ce3095e068c2e3835d018d09362068ce50c6e1b6431a86a70c7606042028099065611fc2618373095e149c2fd824d0add06564a081950e620524672863b080a0264157852706e70e5c5af42af99ca18dc36c8405081a099c23f84c3089a12bc5b885fb0a7224ba0cac9310072052405c813719ca18dc36c86350d4e0604202840d08fe130c25785fb0ade13fc3318509125d04de0b483ed15fa2ff40ca8d09026e0de41b98b2e849b13fc331892e83ef1c7c02885d3049a07da11dc7830b721cfa104c49101ea2ee45d285f309a2153a0a9c5051749052649a871511d504ae54f867d0edd011e453814b00730abc01c899d008e00e41dd40478292190c01c899d008e00e40a4812b11ea060423f83eb161d04ae0958047029207bc01c80a3161e18940a98c0514d104ae0238067080200e401e80dd831628e2056c0670802062c47a409b89861b72023c03902922a9402380dd11f5011e49c80398292190c0568039014601f40a480b907ca02b401c8047029214c420683f301362fd43128a8d07c2267a04dc0ad0ce600e60238989008e02b40a48531081a02e411d85d9080a00ec0308397025633943198635164e192434c861f0d5208244c989710072367c04d83ab01de0d662cc8ce28413101401d818110b6339431b86d90c6a1a9c30f86330d321034298853b0ab2048461b85fb03c6082455a8358841325bc2618486825700ec298840d07e602841ca86a9041224544c98b9b03fe04ac4bc42098a620fcc206839508fa082211dc405008e02b403081490a6210345068ce50302130c23f8c970c6a18dc22686a70db212bc2fd856f09fe198c5b88914808f02b40238149014601f405c823b07cb038c552423b8a620fcc11d83e1888e338211dc23b00c2081c53e423b81721a2a023c14901722a9411d80df008d08ee0a480ad027e0f8411d80ad0bc619c405643e1881a14c41f240ad815a0abe3218148815b02b41f082ae87d7130c3b043e1829207bc5fa86250146054c4d342af815a0abc05688c2855f10345cf891a83bb23f435b88ca815b05241f98b490159054e54f84c107e610342988181183a030412e847d13ee0e54050870f0e8902b6056814907e614c40f784c1087a2efc58784dd07d618aa056c14902a602e40ee823b008f14c41f9840d013a0e5423e81ef09822a9429e84dd0f06153c12780ad008e0e745bd8249104d08ee05c8149154a0abc07141dd881a283468288ab067222a2095c24d0255054e0a48aa502a6037411d4153887a07720a4c1490c7e054c3b38913006a0f846738997060e2dfa3b3c76b07c118fe0a4815307c218fc01b8ce7014a18941838a6c8c7f0f843b5815312590f860a989850292054c1ddc5e31471054e1f08153029201f405c83bb19ce2d244d083f5078e246407885b683af06b40eb842d885a163a1ddc3e102a6052431f83bb00fa02e42db8ce701e21d961e38a7e8c7f1dac1f043bb827e131467383bb12790f860a9898b0292054c2f18a8482a70f840a98149017218fc03e8ce70b6e03c4354c3c7130d18fe0a983e10292131420b803b19ce2d241fa8915078e0c1c1ff83bb0d2e04ec56283a9122210dc0d688d087c305241f0815305f22d2430283db098a339c20b807d017216dc07883c7087a2efc57f84dd142218fc10b89d9030e132e29284cb0a3d061e0c38cc88b6f0be45a483f501c50f860a981490ed6339c49f83c7060e0f821ddc417078e09f43b2861a82a7054c4c48153029211fc2068209130e16dc5b84209880a00ec1e387670c361a5c63483ab03f6137428f84ff077608243544539878e0482267c4ff0cc5054e0a4853902a6018458786290c3e133c1e38bbf09ba00ec09f808103f62f0453e45398292054c3388a2912820fd463984c1087a01f405c813f16c618fc29c8a2f14fa277c41181128ce310f45068b630c7e24ec195891e87cb2a341f245e180c2081a0a9c5e302930524470814902a6240c3b885e10ce11dce10389088ce31dc43b586708ee305240a988e3029222e40a4823b80ce08ec47246718292229a2cac0e305f105260a48a3e8747081c51c414982a60e8c2ca81490ce2268a3b7c4050302130c23f878d183919c64c586710bc317845fa4671808219c4033840103162652338c23305da26222f0c3070c4916560a983a30b2a290c2e88b4905f2181421e8bbf15fe13740a88a108ba32c3c3158ac91a5229f22cac59507450c1e262840d060d16565878625081a1654262830796920f6c1ee83068b2b019c1038a4c87f3024c159813b1add0e8e38a8934860f019c2008a9f0d463034554817704ba0fe20a8c21d009a147c292850b0b820e8a0a4c0e1081a165421383dd044202540a8814908e234c46be423b887a2fda0a9cc0511c2301447385e10ce2301420985d1116e08ec57f8625086e334445f8459098a1774239847500ee) (ReplayFast.packedGroup 6 0xc6c151829f054a147c26e8131022a0444408834f12561a545698a6280f7051c0a78bdb04d62c7a035c2f9169218141ee84c5081a0634547835f0996180c0358d5f05f5007617c8b490c0a0f741ed84c507be103407a818700f616dc025814d020a3674111801d058e0e3c6b3407b881a13145a483db030e03d417c860507ba0f7c5fd8a8f0996027403585230a1614145ed807b05f60424301848b00ae071c1af815b022d01ae2e085130b55008e01880a30296008c0b980b9031e031c1c7806b0e920604053c249100101ae0a580310046031c35f80a90c4a2a7c05c810b0c3a303453640238296031c2068031014600e405c80f5004601ac07181671b122a8c20083dd02c61afc0548625153e2aa4606825d02ee36542ba406b807200c4063814b004629d40a580c700621afc01c814d004602842068a6d014e02a40358624814f00c406380390296008c536814d01ea10340d68c0b029218940b64023881a028c05c802317ea189405380e3154629fc1ee8a8d1215029e053814d0142103453f806b808e14dc0358148814f053407a840d035a302c0a48a7e8047103405180b90d7e008c12d80a701c605843d340a7829a008c02086bf014e189433e8a9f081a0304023876f14f9030602086bf014e18941cb80a1081a149c29b806b0292173453e406b8a6e05340258587089216f46988477035e04e2023c40d0d462a7c2008067155209742b984ff0a0a0ef40a4844d0892134a011c0410d7e029c312840d014602e40d6802301c62a8c06083dd029229f402080a702561892011c1ad01ea10340a68c4d181601b4035802318e6011c1ee83270629008e0d6821d01ea05346058ba5189a01ac036802301a201f402b80410d7e029c31686f50c4a028420680a30ab202e420e8149071e0e542938b2f04ae1b2c22180f90226076435a846506ae13741e585230baa153435586af0ad61c9438b8c3f096a2192001c22b0005052e01c8031018e052c20680b9024218745368c0d0c66189c0b6c0a3005e02a209bcbf50c4a2a7c0b68a7d19ca04da0b6ca8d026d052e20680b90242042e4078067080201045e5818b13bd031e20680310072042c67c8167018e00c42008163014602e41c9814b031e05cc30e8805100e151c34a416394de162c47b414b806210040a580ad0b1629c2056c8d5007e02b20a5c031007206b406082a70292189405440c7881a00e405c81210062042c01c8cf902ce1cf405c861d006200e467c81670146058c0a58437018d059e534867311e5058e2008c0d0c66189c61a8c3311a9031e10b80c68297052c55f8a68829702e430e8067181a18cc3138a9517ee23d2085c031014600e40a580b901e22fd43128a9f02160f1c120410b82162fd20b0c161078e10545858625153e09020b0c39703e62c2c3128a9f0cfa24242e681538a4e1dba0a4c6a3153e03d42008067181a2aa40bb825d1afe2b942ba8571165e13fc2218b6501f104de54f81dd0802019c30988ce824303d409b816302d20484305856f125214145ed837902c2163c16c8c8d088603e2090c311064e057a063c23d0592015c0ea81ab0bfa2c1c310814717b609ac1c48d90808f0b942e08d6908f100c651f80310c8600c402380c7017232fc2db401d84160b945ad801d03e22b0c0fc40c7808e00c40638039017216dc0a6804b05f22d243028105043a04841d08c6502e634ea082c14d00960be45a4860507ba131420b810505ba0b8c22d8c6508be11e2090c039017216dc0a6804b05f22d2430283dd082e0874626815105920e84011806d00d6319c0ea84b30686144c16082e48227053402b820b15b20dc463240c7817200e4018848d008e105c26285b716920be40c38605018e04160a6804b044631942e085bf1af5031e5a482f90c0a0f7401c80b90b6e105c24684c5030e3674626802300da105c13a82570e1234bc2b34047807201cc0188047018e339c082893d124205e4126410596920be430283db098a00e4244841702260f1c1ff824d020a05dc0bc84dd09c633240eb891c8227339c49f40c78062031c023410580760f1c1838cf6818f131417c841716920f6c0c38605151e132c26e8ce70076031c1d58697060e24fa063cce7020903062248d1f07260b3204ec5a70d4100c601c81490062031c506853107e6103404e8395017207dc0c7871f00fa321c089838f07c6142c29883f3081a02741ca83e30e3e00ec0308249018229f41e38a8d0242224c41d861b0ada05e4042886b0516270a060c71f049207bc260853107e6103404e839508fa01f405c840503023394060883b0c6e193c36c81a5095e01fc2fd8831064227da063c031029214c403e80b9154a038c22380b70e62031c126893a818f1cc405c818f03de130403e8aa501c602642028ce50c6618d435380c702e6200c082c3c7127d031e1f98397048a1cfc0f384ff0cc61a7435240b7954a0fcc206853101420e54247849107c61ce45798505055210b2018c0c7029201f401c80b9006201cc1fa8c73071e09241c984c102da28bc05b818f150a17a4415883d04621cda05bc3f518e601440b380b702a604140a7847108da123c1f184911676142c282858f03a22f6c166831682db09240c08ce50c6e194c0d1415380a203d40828bb902a60f8a018c03900a201f405c816d032a0fd405b87c70226))))) (q (q (q (ReplayFast.packedGroup 6 0x4e009801d005b000c51e401d807a039403384010026037400e8bfb00262384072801300ce0e8c09f806708020e6401e80fd0132102c2628b4907b62c3c61986250c5205dc54f86a30c3e12ec5548081089a11540fd83bd09fe157c2b1851f0a4619545ba84690fe612543fe401d8026007451b801d005a004c033803d014a189454f8abb143d00762c4801d00ce00b4203803d014a062c3128a9f1576288a00ec02d007a162405280ff0c4a007454f84db037223f207fc809086e162455f8a40805b00e4009802d14d60fc45a480f194f60c643a7839e805b00f40528625153e2aa401c8013017200b401e840100ce062c2c48a4a81cb28dc009c10301ca22bc078801301fe10f44738aff11b503fe5878625153e2aa412e862b0ca6006e07082210eba13041fc401381e20394457806708022c3c31286a3074a000c3958217177e137428f84ff077a24345df84dd087a06c45878625153e30340bf840100ce081c64e8aa9115e18a41cb803d0132099400980eb089e1b1c33f814107ae0adc15c801b047a237a078c0ff1451039607f8a29020610f40728a4315fe2842072c3a500062a0408180b901e210f45df84dd02162c3c31486410666174407f869b0c3e189454f862f007a03f405184070222018409f871d18660204080826502ee0344072831d02ea1e4c4db4111872e23fc2da81098212137c270848109061602085c0e119e608545128093056e1c12081ca9701fe042c3218bbf09ba22bc511810311c9042e54b80f8820703841108095036e1d7207fc0ff161e189454f83a50006040c0c08c0d1501040e08180ff074a000c5258643149d004e30884cd002504164f086430e99040e082826104be03fc58786290c4a1a8c54f8397007a026411981030802019c1768c9d087a2b4c57f84df09c2004c075810b077a113c36086b10a5a120c32a410b84be0264545810b0dd2195424186b0821714ac2968c2c82130f2c1d44105961e189454f8aa902070e940018a4501ff2c3c3128a9f03721c0c01e80f900ca290a07cc3f301e72d2452040138c82004c08081a9028218f2068c3a70406040a063c4c308fe060467d84be818300e452540b7807223a2056c9530e05029e17786170e46172c3468281188617aa050c47d0d26349204dc579053231645ac407b880a060404d8ce4807300e42c48002807300e45268003081a2afc05384370c4a2d4401980a480d732142358524807300e4001805900d61c5403d890913be14344d3407b80061c5420680c080d7000c02c803900f602e40c7873102de02840358940814302e43ac406b80061034404843700d501ee00183f1081a344c506841f098201ec48f89170cc222aa03dc8ad0bc6246a01cc07b015a02dc00183b1088a110433c80a107e2103401c40b7800602e405b40ad800601ec02c80ad141a24c2056c003081a02b4060c3b1086e2e145fb86c900c2019c6688902816f038c5ec40ad881a130c0c080a70c9e068448d813f1159029e54f867d02a612fa03dc07b0e2a24c203dc003101210dc206871500d7130c23f8bf70936019c3648cd1127d00e65978c27072900c60b58bde8043338c178859b024d000e001806b0062008405c80a306d10086001803908261b942848b710b5a008400a83bf04de1c445908b2f18e6140c2de84670a3616bc08e406b980a000a023c9c518ba2982013c40100820e5c04c823319022c1430a830d0c4a167c26f825f0d46205461b842b151603fc3748b130caa1724358401d91da19cc52d4003803a0fcc5518c730982190c2988031014600e405c806b01c6012c0a68003071e009c023818f02e601ec30e8a630afe0e0c400407b814605cc0258bf50c562b2434e849b093a10dc2f281190236153c0e783a0808f14c420683f3014203d41ca8491091e0f8c57982090a9e0d2c573402787e60e3c01c8aa3017200c405180e3029a190c0138047031e05cc30e80a6808f0fcc298840d0c8600c401c80a1008e0e543128491193e08ea013c0670802053402583f30a621034051802702e62fd43128a9f0d462aa412e89f70ae613fc28283bd089a01ec57083a1072a2ee408c85db182d009e2988643008e3142001c01d07e62a8c05c8031014601ac071840d0c8600e417e8121004e1874056857f14d2280c4e48405000502b601883f3017200e4206864302420bf455180a301c602b405b8625015208ac50440b7865e2702013c01d081a0fcc3218531017200e401880a300d60484013839507c611f455180e3029a010405b862b014902de56483f318e6130436f804b07e614c439f854f09ba145456983a10cf5009e1f98aa301c60534206853115b6084425985150f061d6c2a78349004d02b60338401017200e4206864307e614c4090814d00962a7c3518aa904ba27dc2b984ff0a0a0ef4226807b15c20e841ca85db092610bc2c38365128e30ba03dc5170a2a11dc2a78443064901ae00e83f3081a190c2988031007202e467c8b7d016e04dc30e8167015a10046194023846608e44fc401d80460be45a48605098a00e424480b9003a01ac2db804b029a04140d6821d02a213dc632858f0e4e180c1af406b817200e4011801d05f22d2430283dd07b613141ef8489081a00c4051807b00d603cc22d8cc9097211e423a8177026a180c2de84370b1e17c40d685050ae6) (ReplayFast.packedGroup 6 0x2e3c2998592802f00241f980170002008c023804b045e2c2c1878625153e06e4079404b815a28b2023c3a50006106c5858625153e0e940018a4505da0c8c6068a4b008e26f2011c01700020e940018023144d011e0bb802080470004020840714422f2c03389b3179205dc0c08a230043102c2628708802f1b8c004c017029a012c03680090042008c34489b3065e2882011c01700960024010823900da000402089af17961da4603802280431afc0a68d2b13cd0026036804b0012005c0008041008e03445fa8a610c4a301c2468a9f14ba3034010817700ca2062023c06d000201044e280471796154a036c04b0012005c0a68001014608cc3678647137634ac218404b8012005c0008a29061e2c2c3128a9f15762c7402f8ad903f6139453f8ad903f61394603804b0302191c4ed404b993205342a8870b17e1008622e8afc801300040048021074a000c3a8402180020e940018a26801300041d280030042012c5438001074a000c00b800900422c2c3128a9f00da297c5078c4d00be026c4eb817900ed026e00b8021001200041d2800300da283c626805f14be2c2c3128a9f00ca05dc03bc6ad017501b600083a5000600244f980011616189454f8c0d02ee01045e58017074a000c4de8065829a13142058d2b0e11012e5858625153e0e9400182ed005b30743568a5e8043000400483a50006005c0a68125089a1024603868917c2284a004c0010012138c1d28003149d002600b814d009600041d2800300422c2c2ea86570c5a189421b80090cb2001415b811d01ea2792010c1fb002e06c40a6804b00020e940018b0b0baa18b431284370cb20e8408c811d0a92002401085a502d226f2010cad900da351c5aa401780020e940018013131a000400b8c9909fe04942268c070812004c3b684070082004c131802101a21a7a010c7d50dfa1c4a00bc0010026260402080130042005c020801300ce1f3c4c54021874a000c00e401780ca2682000c013000201644c080011602137402c801700261bc44c58b990003004c4c28a1f00422b6402f8017000201f455d86330c72189c37986670df600b403b8643147501de131840709ca08cc2bc8c350a961c4c0f18caf040a196c04d402d800228e2010c02114760fcc0008b49147100860fd801709ca287a00bc039002e28f2000c03900fa004c01681810182016452c8abf0986034406380010c9e1b2464b8bf90042068a016c02d016e01da016c02d037218cc31380a90c4e2ef402c842100b205340c089eb1a5608644da402d80b200b2072cd470a2a3262060c013132202de5db8808807b00f43398a4c80f3004c4c540778026261201ec8e500ee0104068803c80ef01dc01e8013117e22f40098079116e016c5db8b5080f300fc068407780b2238201ec0b70ce6030200bc039002d0076009898c802f004c02c898c8027007401c80e500f201dc009858911f1004e01c8077161e189454f80130bba017c54e83d1098a01e400e80e5007a101c00b8bc909ea232203bc079003a00e4072803d00ee005c47a80d1814a031c3124077803a004c01c80e500ed01e603c801d002600e40728409161e189406883b901e2334448340f1961e18bc1cb85b5161e18a434d801d00260ed407840d180722c3c3128a9d153e0e5c03c801d00260394204803d08b213142ee805f07a224342038bc9041e05dc2948aef119901e60728643003a2424009807908120ce203cc03900f2005c07280130c860074204803d0b6223d203cc0e50026190c00e803900ef102401e85b1120d007600e83f316921784526401d8bc20074524801d0072004c5a483db050605dc61984071511007607f8039027e018401e8b0f0c52187c04081fb0c4a2a7c54e83d10c56194c31686f5002610240688459098a177403b8079020604240bb8c330176067c1e683cf04ba0d6c0f0837f01ee0f6c25c837d055a089c6a68b6f09fe07ec320803d08e6149421b84dd0202153400780e70bce0e6c00e40f7898a03da084c4c515de2792081c013080e30cc0bb8b4907b60a0a068c0ff007204fc030803d0bc22c3c314861f010219043128a9f161a004c1da8103080e005c38e8c9d1916099451c828103f603f4051843d177e0f5c26e80d105d6149418e85e905ae1d0c1c9846908de228a081c0390bc22a1a07fc0390bc22c3c3128a9f01fe28a426d8a8681ff02e405180e50b2903c601e843d02122efa04ac0e1012a1d72075c1d905a2076a072c013024a11342048c0717c2293200fc833109a066c425401787e20e940098409014602e468a80e501c2162407b84c101ba007c226845708c2119423383af16a2160c00b873b021a03ac5f0890881d7170c2038013076a018409f86f90e8e069c0bf83c90d561abc392871701d617fc25a87fe81d71fdc2e287f4803f004c05c80a31a2a03942c483f101ee0f0c20484c101c20e9420383b50782005400f805f16a21864274810d073a11b423585150ee604fc37c8747034e05f41e486ab0d5e09ec38b84530ff21f942c887fa81cb0cd40714095824a119c04a40dd99aa334c00a8cdc803b00f41eb81010d660bac075859d03bd004e00e8013007a037405286251482031e33e8a9f080e031a06ec013007a019c203818b1499004e00e8013007200f403384010316292a009c01d002600e4078401d8b12)) (q (ReplayFast.packedGroup 6 0x82021c37b065100f665d831b06ea033a01cc1c5004100de59a851c806310f469486cd0c3e1904015402d8fd622340cc883a8057010c0ff813f1822002a014c58d18fd00460b4811a801b00440068c14804f10d45c24001800222c2010c00112bd006e00088b4802f130c255400b806e00aa001c0d9084d000604c800107ea0084203800b01be01cc11f8003002e006c4be80db17221e7412388b712ee25ec672839708fe130c1a0401b802e000c000800b047e006c5c88a188037005c0018001001608fc06f8021080e0fd404c801b0bc630f45028b6319c2282a00dc23f0036009c46a80db140d009e11f802701b627c2013c23f07ea235c46c847f0986091c3d1401b847e037c65f879d11b1005e000800b01be0fd461e80030002002c11f807312fe008429480030002002c11f807301be005c261801b0dde2b443d7822700aa27a200dc5e300060004005823f0042101c04c802713d22e8c00d88d5166e280a013c4c300060004005823f00e6090c3d78182802f0004005823f13de000e000800b01be000c00b8c471499005e0138003002e0004005807301be00e41fa84970cba30f44828a79134a2d8c53740278006000400580df07ea30f453880010016037c1fa8c3d000601cc27189a7008a0f4c51787af13bd000e00185e3004d000e2618001001601cc06f802100061bbc56887af044e00a42948055146900a600b8a50804f002c0008073131d000e23f8001001601cc01388c3130a00040058243002e01cc01084070132262c0018982804f130c23f8017004e242c2ef88fa804f009c00540178002002c06f83f519c2215400c8755048e1e7401080390172108c6c4865f002e3444014847f030200b40c78171068a0ac4549803100f61e6c2ae87988063002c00080db11d500b606f87af0b72175c0b282d9196e0ac415a81e904fd00a6005800101be1e7406d88e5001600041fa80df0846197c27782471a22005c42a80190f3a00842038061005218cc30980bf017a09740bb82b113720cdc6bf4029801600041fa80df0846197c26e8ce110aa00cc3ce8b9100e61a6451c80131622267a005c00b0052008e3218a4c801728a401480210002008c0168669001628bc01e89b90062239201ec029004228a43348a2f001600041fa871913be208c50a402d804600a4542402b827e0402014ca29007202e413c802103022c7431b86530986068c01086db146a098c00080290ebe15e41488a51049e1d4a014c02103022c7431d847f0b6a18cc52880210db628d4000824f098611fc20383f501321a92001c5290bd2000a013c0010072125a011c76b0001008601c8a52803b07fc1144001800224d200dc47f072e14a400e4003872e19dc001400b8042002c203801b0043121429484070e5e16d4003864d1b3d00761ea8b2c80370044325401789ce2e3a009c3c70755000e11b8d768003000c00086430079000e05c80a3000200f40018594801332342e082ce8007006c00480170a5200040018b09118d000e000803d0012101c2c480130006029400e86250bba15841bb401380822382001c0670012000401e840700262f240bb80031171007600088e2802f00242038001007a004c460805911ee010400e8177004212345e48067002d008600080131182016447b8041007a131420588cd083e2f2c1ed8017802e23fa00ec001003a233400080131182016447b8041007a1314205841f17960f6c14188fe803b000400988c1000600f200dc001007a008400d80350012101c05c80230d1600740528c330c4a05dc54f8623098a27544b08b488047008402c801b1475008603c801b801214a401a8001007a102c262801b00b20074052862500422c244da4021801214a40308407000200f405c839715061a2c1078459136d0076000803d098a102c0048407196605dc619401b800200f426280090a52101c00980b9161230cc4b6817715de261c34585891309002601c8001007a002400e8b4907b62a0400bc4c5081611641418aeb002d0026000803d0b12000401e84c5003600d45e5840100c2102c00980b900121a2c4cd89cf091a2f240bb8c948013006c0118021001229da010c001007a131400d80351796102c4e38a59091a0f1c0104023800200f4009802300b2190c4d44023800200f4011864314e5008e000803d098a006c01a8bcb078e10040308001007a102c5fa86251792320c246810480432ba45fa401b8002243200bc459078a36045ed8d5a80130f1c01382330d09000600080390026005c4c64003891a2bf40104001800600045fd80010026002400b899917ea18943158a9f0ca6025400d8c29133d005e67c80008013000400980d1008200fc4ce8ccf1411000e00080e10072013c58087c30e59000601180170012000401486430056000c5fa8625153e30340c08a2280070e940018953181a1c0c0c08a4a80570e9400180a313da143c5858625153e00ac0168a7a8057028c2878b0b0c4a2a7c5108b1d03022902014c00907e6053400b80a300de351c64c80e5024a2fc422b85510fa2141c362851708c200a4128817304d2046a014c0291762163c2f6854e80530b2c2d94017802e13b400440238026263a00bc017009a002400083a50006087427985250a3e008c2e085bd049603ac014802b09ae1092011c4f3043a013404482e70f92) (q (ReplayFast.packedGroup 6 0x1a401040a781920082048c429004101ee061802080ef0314010407581a60082039c075004101ae31681bd0c5101760018a288097012c010405b8152250a01bc003012228a200cc3f11692000c1f88c85088a006401b8441168e19e402c843104aa008404f840f0e7610dc20f846b00b6008428d8505165e2e94044405b82de205c5268631128500de010801907e20ecc00a8aa51692016c03940198042027c001840f006e01746428441088a0fc41d98019168e016458088eb083e2d24236806b07ce01dc5c48baf12b606d41a6833d02be28a44c7813f03a501ae010840f07e201ac20f4037804232141f8840f083e11ac292809f0042000c1f883b3002a103c05e80cf190a111420f873b169211ac02e844100322d1c33c805916020b4c1f3851b006e07b411280af00f6029c12d8234817b008400183f1190a103c20f846b168e2c0429282df166901ee010800300f6033c0c480a704aa000c1a88d0306a5029e04f80e902ba13542c7407b8042000c06281f500f501760108003190a0fc41d98015081e10a4405846b014e017429040a78042000c1f883b3002a10a45a38b01017901c60018254806f321423580370a4901762198b18806f027c001802107e2321402c867902de05d420784450e7611ac22083b3002a2d1c58083e705be0b4c12a8036809f000c49b4037813e0084001834f06aa03a40678af1006d0026010804f00d20fc406b8809189e11b4046400380421614010805d01be000c06c80dd081e0334211842707ba119423880c700e2002401080d511d61d9453a4009949a008406a88eb00122a041e38a768013008406a88eb001200d429480a70042000c06a88eb13b20f1c4e84071804203544758009006a03642078423014a18ac32986290c3e109c06f83dd018e183431284c105b6000c06e82810146025c39987c10f8a1ef43c48781018205cc0a1826d063a034403880c902ee068c1ae8387149a1a4425284a70e0219542be85290af5030601080d9081e002406a88eb0196030402f8c44819b008400180d901ba037c02e840f05b6108c1ee80c716aa085c10f81fb084e130406a88eb001200d405286290c56187c3298ac901b62934066826d05ca01c409780c910fa11dc21b8b84819b008406a88eb001200d405180030502032c15880cd00be01c412c81770322020418e8aab03460d5c0a183870d1e19bc33681290b760d1c1a687d3057a1ec206dc02101b2103c1bf82a1194a068a063c021081e09c406380da81bf008406c82f881bb00841fd8c6e81b7036c01040c18042036420780030181036e13885748013002449a40c780420364207800306da2c6a060cb1b0566033403882f2817f17e401040af85ba2f8a04ecb430041000e010840f01b2314c0014009815e0082001c02101b6103c06c80c700ba030416d8003017e31bc37082e508c2119c2328585151e002404e80dd0716084c18482c51af5037657c83930821027607a80dd013a2c1c57c82590f560bd449a40dd8586004205fc02101ba000c26080db081e036406380c105b60354475858508462a3c2e083dd01a214941388575017e1374066833f060212dc57c8477086e128436686d30d3618bc0968a9512590376010840f01b2031c06082db05c9036e02e8a5081a30b9454786f68007000c01040c7804201c40c280c8806700841f984910065030601080d9081e09b40c480cc80bb1bac010402980421dac0b784c500ba035c01080d9005101763c7876310362dd414e40298ed60174262816f01820a6c06380290896034417d882f0fba0f9c0ce882881a3027c2e085bd076e04ca063c09f08ea11ec07d85c10265030601088eb098a18243b5816f01821d8c5ba881b018e12c40ff8a28818f28244938bbf12fd03064068a2903fe28445048b6312fd02fe0108271056502f616f8bd9166902ee36a8331126502e641b885f032e1f9a05bc6090041027e04f8020815b08cc27e40a9806a009a053c31316fd0286144884e81371304036400f8aca156c567400d898605ec62a800f0432055c31286510dae03b40778a9d001a068c0ac82ab06c61a0c24384ad0d860ff422840998c4a18ac54e86531a81025620188590c8a13fc12e871280f732b40af40338a6a022200dc52719b1000600d86eb0001003e27d849c8003003c3e884c11a0e102446e807b0c860374071809f191e22b44708397012e000402080a50a4e18944728beb1219003e007807b114d003e46e807b00da130404a8c8901c6027c04b8643006623841cb8bf50c4a0004293853111ca33645f58900800301041f98001072a1794050854f09ba13cc27784e7001e2e944634095881e006a007cbf50c521a6c02083ad0876089c57d862b0ca6189454e862d0cb201ec472817b18f2056469c81a3001e236c05381be80032fd43158ac919c6181c000847d0113027c20783948067335466983e9006610dc4ad83ef014901ee025801a806f00dc13b40798f1205a41ec4077881e027c5c983f719a613c4222849f0a2101ce298840f013e0fdc278854f190a11040da405b87ee0ecc1fb85310a9e1e0c13986eb1726006402d82510f061d5c19e8c3902be03144fb406f87ea2992036c3f300cf165c010406587ea2994028807304a501860548acb19c501565a68bf48097103c0698c52808f04fc0dd4045881e) (ReplayFast.packedGroup 6 0x1a605088850a2e064c44f4051801603ac026c935008301d4037402b80560a4c3e58077108900ae41a80770f4100a60148293051a2122014c87b05122142005c00900a6002c0158069017a012c020800101b2250c047802909c6249a020c91b008a02f403480a70182293469486cd0d3602340268927000233d44a1402b80160144005805300561dac5b180b7127d00ae029800b00562934025803780ba250c3838b6309861b44364893f0df619f40678021128900ae09f8397007210f45b1893f013601b405b80cf01ae02fc04e8a4d128a11343a087f30e0e031c364400b8126008c029805d01262934051838107060e141bf8037012a002c05b89a305f2022c5a4400b80ba2fd431486410c3e010421e8afb027e00ac00583d7000e039c2d08081057607f433a866a812b293403480bd01b205bc3c3808f00e1024e0298a97131d022e1e3801880ab01546b240498092347406b406b952a18a434d80a9006a10e45ce806b002500f65d880f2806300f401883010125014e0048a3e80a3012c48d40498a0e037a01ec0e3018900c607180ac805f305450d402d83f604ec42e40259692006458281c1086e13745e185c101c203dc17b40038006089c00483f500ea02cc07680b50092014402e8025045a31ac0b589eb12ea03745b189ec804b000c11380b30092017402880ed001227c451d898b0ed600c4524400381ca00240178935004a023c001898b115e2a5c52180b71491000e49a80e5000600240178025005a293c0478bf50c521a6c30f86250cfa089c1648053148602dc06b8a49089a01ec26184ab137500b649a80e5000600240178025011e2fd4314869b0c3e089c01e898b059200b4029c041078e086c6158012807b22bc016c0cf14850096119805c803f025401e40198032107400f889b1126066c42080770142017200fc075017a0f6c20e801900ba028403b801f004a080414981ff051e223441d885f104a00b444b80530162349c443831d068e0d84440859d057619ac3408cbd09320554087888a80a720ec44680bb1132128c526402d8aee0d346934025804a00b43f1819b0fd9009609d802d033a065c41f4019803210741f98077004a294405e81fb00ea014c067893500ba08cc59186290c3e086c523405380ba15e41f980bd00ea00240278a7704662c8c0e084d90c56150c5408ac9016e338c52640259136224c0cd8840803310741f980bd00ea014c449887300320094142805c804b218c074882c8033224c439835b1136022c44f8517113a01740f2828510c601c44508893036207240e1888505d200943358675024604f40cd87ef108220b400c8c748117226c439889300ba0a14431808b10e60a14431820d00e1022e45088930186022c06840c38362072469f888480a710741f980750012034c446886b00a6017444b828710be030c2a1888f039a01c2061ca7512861264582405381a6002403a83f300a6225443580f91122145444780c310be0a1c2a2857d0aae1bfa061c0d300ea0fcc061834d104903e62af81e500ba0a1c42f81b31102300438686e7198e140444784c7039a3582029c86b0a2e224402e855f050e217c07c889700a6226407d8cc70a32223a07dc6ed0e520d9c2e780c3067a221a07cc51700ba0a1c42f889100e206c40e481cd1102223c2d0854303d5034e20e83f300ea034c43680f910e20174148885301f601c41488853036207240e6886710de0ba42d080ff028a0aec2a185790cd621dc373872500a62a2c43c82d50986180207fc31d063e0cb443488770b4617da07dc05d0522214c3a5807110a503e620e80d310da0fcc0f6851710ea03e4045819d0fd103e602e829110a606c40e488671a7e0b8443b831d072503a61a680c281a70a3402e40d1912606743f740a18e6a0344050889281a30a2c146884a819701744a18a7514fe2e7450c408f809a02f4068808e8183011403480bd019502360478305011901f603e80c0811b0234475408f811e23aa049c09311d5034610e88ea8093012447540bd817a23aa026c04d11d501a603488ea8193100c30740c78806155205dc40b09790236034808c811f01a4047400181a60002059c075153102b617f80c480f7347c2318d2a80d72a543158ac90c4a025c1ac8cd880cb14942a785bd08ca0fb45d48bb080b3166c261847f155612bc67e835d085610fc29786ba803706c400d80750072019200dc92f003600fe06888ea8037002453681ff04562a5401f8ce900d6138c1d380a901f2290a00cc07b018d002600488eb0032137402e8059003602ac2b4898e8157012c49a401b816602ec1f8804500b2017402584f9001223ac00c84dd124e25fc04b823309d602b40558625143626c40678c271422006c06440b387e202ca05dc01909e213e450c4003800602ea04fc09f0be9025604f80e8804302540104043813e010a03cc00300f102260448020807b00f401040f780062aba079c09f036903c600185a881df072c01040ed95aa0082075c003049100be001802e8117000c04540e5800610c2071c36f00410386001830281bf216401040db8866008206cc4190041035e637802081ab1c6c01040d398820082068caf70041033e64780208197032c01040cd819e0082064c09f0729031e04f8106818b000c1c840c38006095a060c003044902f606b802080d3)))) (q (q (ReplayFast.packedGroup 5 0x1c14a401f8012282200dc00912710066003807f013606ea008c00708fe100c1cb809709862a5406486250cfa2fac254805d0aca1ae2005c0610a823362003c00b06fe00fc0758041000e004402b82c9003201cc06b80b708ae01ec5268051006a006c02d80a513c6130c21b8098803701141f9801b0bde00f200dc2c9003e257200cc00b01d6010449a800b01d600441648007007e002401a80a50c4a18a43158a9d0c3e1a6c564802100c6006c00c8a7509e602041258b32804300fc01a80a50c56194c3128a9d0592015c53f80290045006e01a8055002609f40168b6c8023002c01f8051006a025c00380eb0082002400780cb00ba029431286290c5619f430f8653159200445368a0900c607fc0408643032e29341fe8ce319b20164013401180a2002c01f800701d60104004800f019601740088a1100d6008a008c051001600fc075800f00ba2e74523400f808224d40048a3f007e02dc52684c3006a029431289f5072e02dc52680d7089a017401f81ff001e033c529400f8cfa11fc04b8beb0806003c254400780ba0e0c075800b007e01440038017005e006c06f8509001b02dc526805d007e13ac312867d0c5a1bec32c8233006a0024261847f004e008421b8a1b14ee138c3e68005001a04ec15b801113c9006e005803f00a2001c0758017005e0174275862d0cb208cc0048a6d1422006c2718aff0276065c00284c9086e0adc00889d8802f017401f84eb0c4a19f400b40298986009c21b811f1a82276200bca4701ae02dc067844d00f629345298017137d006600580eb0592015c004813b033a065c69589d118be2ca461240078012002c01f8007078e28fa003c05d001600fc02884eb0c52187c119803501d60e0c022837f005200ac042805f000e010c04880cd00322d24526809f18f201a4146806680d303f4431882d068e05a403480df13b1019e4398853103a21e42bc833b06c621a2021c37f001600fc02e802b00a213ac314861f010e065c033813b006a021402f862d0cce08cc022825d03d20a5c2bc8043084e1e9c03c879701b613140578a6701de01f2021c05d070603ac022837f003201dc5a480b91006010c19d884306c620e2033c0a10f3e01dc419402b80520144075800b007e00ac017c05d03fe13ac31280970012284450480b7019e0e5c0178a4c80530174005803f00a213ac314861f006a0024031821b01062e9c0fd819d032e00a42628067149a01ac5044067801600fc028805d09d618a430f821b01d600ae1648066805300ac014406780ba0a4c0fd837f014201741c1800b01fa0dfc3e0888500ee00640c9884100ce227c0cb84710fdd) (ReplayFast.packedGroup 4 0x2b242bc80b7149a033c1da8005098601845588007135a2be400b802f0019001601c8a5107e6001400d8097152a189431586531592003c00486430136293401e8ce319b205ec2f28527004e02242a78033091e2bca007c039000a006c54a862b0ca6017452880b7149a130c01f8007007a04ec014817702f60354013825d006603d4007801f18160122002c039126a001401d8a510c8629341fe8bf500aa189431481fb0d461a6c331836b0025003e0ff822b177a199401040058076017452883f317ea18b4314862b0cce196430f86531592003c04d8643000e00fc01e8a4d134604ec0bb817b0152338c4ec84370bca03d4008801900420974016801500be34d408e8085146a0adc1d38041000a0c2c508816509e6308a00cc05d044e08ac63e8a108023294403683f303f6006465c8064801f02dc52680d700ba2fd43158ac90ca618b4333803914a2130c671803d0bca05dc06a825d00da1194007838d057e03c40fd8020801f2fd43158653016e2934261803d02ee035412e8a970c5a199c0088a35001e263a008c0cf016e293406b844d00ba00740088a1a807300e45284031808a00c2003c007008d01060038686807f001c0dd403d800e068a016c045019900ae00387a480130024536402980122672013c00913a1008e00382988043)) (q (ReplayFast.packedGroup 2 0x1e02e804b001a001400386510c4e13ac004800e800f001c006c0050a76000a003c007001a012c007c0b7019e001429d8945149a006c2948b17146a013401b891a801b02dc003800509d618b4333802304ba03540bb803d09862932004c0050a76033c025804e800f001429d80cf0096013c00284eb0c56) (q (ReplayFast.packedGroup 1 0xc0154007817a00160298007148e02ac02e800509d618a434d861f046600d41e3801300122934262802505f1002602e800509d6189411980970015) (ReplayFast.packedGroup 0 0xab000a023c0038005014600c4000800700e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18953 : (runProg 6 (evenMask 217) (s18953,get4 s18953 0) p18953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h52 h64 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6445 u21 21) u64 64) u85 85) u128 128)
  have u89 := (R (R (R (R Z6446 u21 21) u64 64) u85 85) u128 128)
  have u59 := (R (R (R (R Z6447 u21 21) u64 64) u85 85) u128 128)
  have u123 := (R (R (R (R Z6448 u21 21) u64 64) u85 85) u128 128)
  have good : Claims4 f s18953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5062 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,Z7519,Z1006,Z1006⟩,(R u37 Z1971 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z162 u8 8),(R Z5598 u100 100),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1201,(R (R Z7796 u64 64) u128 128),Z1201,Z1201⟩,(R u46 (R u37 Z2281 37) 46),Z3589⟩,⟨⟨(R Z481 u14 14),Z6854,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u91 Z1426 91),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨⟨(R u16 Z733 16),(R (R Z7215 u21 21) u85 85),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u16 Z1614 16),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4741 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5116 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1034 116),(R (R Z7569 u21 21) u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u104 (R Z2059 u100 100) 104),Z3355⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z5784 u100 100) u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1232,(R u46 (R (R Z2355 u14 14) u38 38) 46),Z3641⟩,⟨⟨Z511,Z6929,Z511,Z511⟩,Z1502,(R u116 (R Z2697 u100 100) 116),Z3875⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z7262,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2955 57),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5273 u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R (R Z7600 u21 21) u85 85),Z1134,Z1134⟩,(R u108 Z2145 108),Z3415⟩,⟨⟨(R Z324 u8 8),Z6761,(R Z324 u8 8),(R Z324 u8 8)⟩,Z1344,Z2435,Z3718⟩,⟨⟨(R u16 Z577 16),(R (R Z7030 u64 64) u128 128),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1539,Z2758,Z4085⟩,⟨⟨Z909,Z7333,Z909,Z909⟩,(R Z1813 u100 100),(R u116 (R u108 Z3098 108) 116),(R (R (R Z4864 u8 8) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1156,Z7679,Z1156,Z1156⟩,(R u108 Z2250 108),Z3543⟩,⟨⟨(R u104 Z398 104),(R (R Z6808 u21 21) u85 85),(R u104 Z398 104),(R u104 Z398 104)⟩,(R u91 Z1388 91),Z2558,Z3769⟩,⟨⟨Z666,Z7125,Z666,Z666⟩,(R u27 Z1565 27),Z2815,(R Z4408 u120 120)⟩,⟨⟨(R u27 Z941 27),Z7395,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1894 101),(R u121 Z3150 121),(R Z4919 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5079 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1015 u52 52),(R (R Z7530 u64 64) u128 128),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u104 (R u101 Z1985 101) 104),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z167 u8 8),Z5661,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,(R (R Z7852 u64 64) u128 128),Z1206,Z1206⟩,(R u101 Z2313 101),Z3603⟩,⟨⟨Z491,(R (R Z6877 u64 64) u128 128),Z491,Z491⟩,Z1446,(R u116 Z2626 116),Z3839⟩,⟨⟨Z764,(R (R Z7222 u21 21) u85 85),Z764,Z764⟩,Z1634,(R u121 Z2939 121),(R (R (R Z4758 u8 8) u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5142 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R (R (R (R Z7577 u21 21) u64 64) u85 85) u128 128),Z1106,Z1106⟩,(R (R u104 (R Z2063 u100 100) 104) u120 120),Z3375⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z6722,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,Z1239,Z2403,Z3651⟩,⟨⟨(R u27 Z531 27),(R (R Z6959 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1509,(R u37 Z2703 37),Z3884⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z7290,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R Z1734 u38 38),(R u121 Z2978 121),(R (R Z4809 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5333,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R (R Z7624 u21 21) u85 85),Z1138,Z1138⟩,(R u108 Z2159 108),Z3443⟩,⟨⟨Z348,Z6769,Z348,Z348⟩,Z1350,(R u57 Z2490 57),Z3742⟩,⟨⟨(R u108 Z600 108),Z7050,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1544,(R Z2776 u38 38),(R (R Z4150 u14 14) u100 100)⟩,⟨⟨Z920,Z7353,Z920,Z920⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u57 Z3111 57),(R Z4881 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5522 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,Z7736,Z1180,Z1180⟩,(R u108 Z2259 108),Z3551⟩,⟨⟨(R u1 Z411 1),(R (R Z6816 u21 21) u85 85),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1395 27),(R u116 Z2570 116),Z3786⟩,⟨⟨Z703,(R (R Z7166 u64 64) u128 128),Z703,Z703⟩,(R u27 Z1572 27),Z2830,Z4472⟩,⟨⟨(R u91 Z967 91),(R (R Z7490 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1898 101),(R u46 Z3178 46),(R Z4969 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5089 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1025 116),(R (R Z7538 u64 64) u128 128),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1995 101),Z3317⟩,⟨⟨(R Z191 u100 100),(R Z5712 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1216,(R u101 Z2322 101),Z3617⟩,⟨⟨Z503,Z6903,Z503,Z503⟩,Z1476,(R Z2646 u123 123),Z3860⟩,⟨⟨(R Z773 u80 80),Z7228,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1657 u80 80) u128 128),(R u57 Z2947 57),(R (R (R Z4764 u8 8) u14 14) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5197,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z7585 u21 21) u85 85),Z1110,Z1110⟩,(R u121 Z2100 121),Z3382⟩,⟨⟨Z295,Z6743,Z295,Z295⟩,(R Z1251 u120 120),Z2412,Z3661⟩,⟨⟨(R u91 Z550 91),(R (R Z6966 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1518,(R u101 Z2729 101),(R Z4008 u8 8)⟩,⟨⟨Z883,(R (R Z7319 u64 64) u128 128),Z883,Z883⟩,(R Z1760 u100 100),(R u121 Z2982 121),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5399 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1142 u85 85),(R (R (R (R Z7631 u21 21) u64 64) u85 85) u128 128),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R Z2194 u44 44) u59 59),Z3470⟩,⟨⟨Z382,(R (R Z6793 u21 21) u85 85),Z382,Z382⟩,(R Z1356 u89 89),(R u121 Z2516 121),Z3747⟩,⟨⟨(R u108 Z611 108),(R (R Z7094 u64 64) u128 128),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1550,(R Z2801 u120 120),(R Z4300 u120 120)⟩,⟨⟨Z927,(R (R Z7361 u64 64) u128 128),Z927,Z927⟩,(R u37 Z1881 37),(R u121 Z3132 121),(R (R Z4899 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5546 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R (R Z7762 u64 64) u128 128),Z1184,Z1184⟩,(R u108 Z2268 108),Z3568⟩,⟨⟨(R Z429 u25 25),Z6836,(R Z429 u25 25),(R Z429 u25 25)⟩,(R u27 Z1400 27),(R u116 Z2579 116),Z3810⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7179,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u91 Z1586 91),(R Z2854 u120 120),(R Z4540 u120 120)⟩,⟨⟨(R u91 Z977 91),(R (R Z7498 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u104 (R u101 Z1932 101) 104),(R (R Z3205 u110 110) u128 128),(R Z5020 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5098 u14 14) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R (R Z7565 u64 64) u128 128),Z1029,Z1029⟩,(R u101 Z1999 101),Z3341⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5716 u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R Z1225 u8 8),(R u46 Z2341 46),Z3633⟩,⟨⟨Z507,Z6914,Z507,Z507⟩,(R (R Z1495 u85 85) u89 89),(R u116 Z2688 116),Z3864⟩,⟨⟨(R u16 Z784 16),Z7252,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2951 57),(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5248 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z7592 u21 21) u85 85),Z1114,Z1114⟩,(R u46 Z2122 46),Z3388⟩,⟨⟨Z300,(R (R Z6751 u21 21) u85 85),Z300,Z300⟩,Z1319,Z2429,Z3670⟩,⟨⟨(R u91 Z558 91),(R (R Z7000 u64 64) u128 128),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1531,(R u101 Z2740 101),(R Z4032 u8 8)⟩,⟨⟨Z898,(R (R Z7327 u21 21) u85 85),Z898,Z898⟩,Z1787,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4855 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1146 u85 85),Z7650,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u108 Z2201 108),Z3495⟩,⟨⟨(R u104 Z389 104),Z6803,(R u104 Z389 104),(R u104 Z389 104)⟩,(R u91 Z1379 91),(R u121 Z2532 121),Z3754⟩,⟨⟨(R Z642 u14 14),(R (R Z7102 u21 21) u85 85),(R Z642 u14 14),(R Z642 u14 14)⟩,(R u27 Z1554 27),Z2806,(R Z4332 u100 100)⟩,⟨⟨Z932,(R (R Z7369 u64 64) u128 128),Z932,Z932⟩,(R u101 Z1890 101),(R u121 Z3142 121),(R Z4907 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5550 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),Z7788,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 (R Z2274 u100 100) 108),Z3575⟩,⟨⟨(R u65 Z450 65),Z6846,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1421 91),(R u116 Z2583 116),Z3823⟩,⟨⟨(R u16 Z726 16),Z7206,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u91 Z1596 91),Z2863,(R Z4584 u100 100)⟩,⟨⟨Z985,Z7503,Z985,Z985⟩,(R u101 Z1938 101),(R (R Z3210 u110 110) u128 128),Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5063 u14 14) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),Z7522,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u37 Z1972 37),Z3251⟩,⟨⟨(R Z163 u8 8),Z5606,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1202,Z7846,Z1202,Z1202⟩,(R u46 (R u37 Z2284 37) 46),Z3593⟩,⟨⟨(R Z482 u14 14),(R (R Z6855 u64 64) u128 128),(R Z482 u14 14),(R Z482 u14 14)⟩,(R u91 Z1427 91),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨⟨Z739,(R (R Z7216 u21 21) u85 85),Z739,Z739⟩,(R u16 Z1620 16),(R u121 Z2931 121),(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5127 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1035 116),(R (R Z7573 u21 21) u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R u104 (R Z2060 u100 100) 104) u120 120),Z3359⟩,⟨⟨Z247,Z5794,Z247,Z247⟩,Z1233,Z2392,Z3642⟩,⟨⟨Z512,(R (R Z6931 u64 64) u128 128),Z512,Z512⟩,Z1504,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3879⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z7264 u64 64) u128 128),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2973 121),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5276 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,(R (R Z7602 u21 21) u85 85),Z1135,Z1135⟩,(R u108 Z2147 108),Z3417⟩,⟨⟨Z331,(R (R Z6763 u64 64) u128 128),Z331,Z331⟩,Z1345,(R u46 (R u16 Z2439 16) 46),Z3719⟩,⟨⟨(R u16 Z582 16),(R (R Z7035 u64 64) u128 128),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1540,Z2764,Z4096⟩,⟨⟨Z910,Z7338,Z910,Z910⟩,(R Z1814 u100 100),Z3105,(R (R Z4866 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5469 u100 100) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z7688,Z1158,Z1158⟩,(R u108 Z2253 108),Z3545⟩,⟨⟨(R Z400 u80 80),(R (R Z6809 u21 21) u85 85),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u91 Z1390 91),Z2560,Z3775⟩,⟨⟨Z669,Z7132,Z669,Z669⟩,(R u27 Z1566 27),Z2819,Z4428⟩,⟨⟨(R u27 Z945 27),(R (R Z7396 u64 64) u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1895 101),Z3155,(R Z4927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5081 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,Z7534,Z1018,Z1018⟩,(R u104 (R u101 Z1986 101) 104),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z184,(R Z5708 u100 100),Z184,Z184⟩,Z1208,(R u101 Z2316 101),Z3613⟩,⟨⟨Z496,(R (R Z6882 u64 64) u128 128),Z496,Z496⟩,Z1447,(R u116 Z2627 116),Z3854⟩,⟨⟨Z765,(R (R Z7224 u21 21) u85 85),Z765,Z765⟩,Z1643,(R u121 Z2940 121),(R (R Z4759 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5146 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z7578 u21 21) u85 85),Z1107,Z1107⟩,(R u57 Z2067 57),Z3376⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z6726,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1241,Z2404,Z3652⟩,⟨⟨(R u91 Z541 91),(R (R Z6960 u21 21) u85 85),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1511,(R u37 Z2706 37),Z3886⟩,⟨⟨(R u65 Z859 65),(R (R Z7291 u64 64) u128 128),(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z1735 u38 38),(R u121 Z2979 121),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5363 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R (R Z7625 u21 21) u85 85),Z1139,Z1139⟩,(R Z2168 u110 110),Z3446⟩,⟨⟨Z349,Z6770,Z349,Z349⟩,Z1352,(R u57 Z2493 57),Z3743⟩,⟨⟨Z605,(R (R Z7052 u64 64) u128 128),Z605,Z605⟩,Z1545,(R Z2777 u38 38),(R (R Z4152 u14 14) u100 100)⟩,⟨⟨Z921,Z7357,Z921,Z921⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u57 Z3112 57),(R (R Z4885 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5532 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z7739,Z1181,Z1181⟩,(R u108 Z2261 108),Z3563⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z6817 u21 21) u64 64) u85 85) u128 128),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u27 Z1396 27),(R u116 Z2571 116),Z3787⟩,⟨⟨Z705,(R (R Z7171 u64 64) u128 128),Z705,Z705⟩,(R u91 Z1580 91),Z2843,Z4480⟩,⟨⟨(R u91 Z970 91),(R (R Z7491 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1899 101),(R Z3180 u64 64),(R Z5002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5090 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1026,Z7559,Z1026,Z1026⟩,(R u101 Z1996 101),Z3321⟩,⟨⟨(R Z192 u100 100),(R (R Z5713 u100 100) u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1219,(R Z2325 u110 110),Z3619⟩,⟨⟨Z504,Z6907,Z504,Z504⟩,Z1483,(R u116 Z2675 116),Z3861⟩,⟨⟨(R Z774 u80 80),Z7229,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1658 u80 80) u128 128),(R u57 Z2948 57),(R (R Z4765 u8 8) u14 14)⟩⟩,⟨⟨⟨Z35,(R Z5198 u100 100),Z35,Z35⟩,⟨Z1111,(R (R Z7586 u21 21) u85 85),Z1111,Z1111⟩,(R u121 Z2106 121),Z3384⟩,⟨⟨Z296,Z6745,Z296,Z296⟩,(R Z1252 u120 120),Z2415,Z3663⟩,⟨⟨(R u91 Z554 91),(R (R Z6968 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1521 u14 14),(R u101 Z2732 101),(R (R Z4011 u8 8) u100 100)⟩,⟨⟨Z887,(R (R Z7320 u21 21) u85 85),Z887,Z887⟩,(R Z1761 u100 100),Z2998,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5421 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1143 u85 85),(R (R (R (R Z7632 u21 21) u64 64) u85 85) u128 128),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R Z2195 u44 44) u59 59),Z3472⟩,⟨⟨(R u104 Z383 104),Z6795,(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1357 u89 89),(R u121 Z2523 121),Z3749⟩,⟨⟨(R Z612 u80 80),(R (R Z7096 u21 21) u85 85),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1551,(R Z2802 u120 120),Z4315⟩,⟨⟨Z929,Z7365,Z929,Z929⟩,(R u37 Z1885 37),(R u121 Z3136 121),(R Z4901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5547 u100 100) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z7766,Z1194,Z1194⟩,(R u108 (R Z2270 u100 100) 108),Z3570⟩,⟨⟨(R u65 Z434 65),Z6839,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1401 27),(R u116 Z2580 116),Z3811⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z7187 u64 64) u128 128),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u91 Z1590 91),(R Z2855 u120 120),(R Z4564 u100 100)⟩,⟨⟨(R u91 Z979 91),(R (R Z7499 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u104 (R u101 Z1934 101) 104),(R (R Z3207 u110 110) u128 128),(R Z5025 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5100 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1030 116),(R (R Z7566 u64 64) u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z2000 101),Z3351⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5770 u100 100) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1228,(R u46 (R (R Z2351 u14 14) u38 38) 46),Z3635⟩,⟨⟨Z508,(R (R Z6916 u64 64) u128 128),Z508,Z508⟩,(R (R Z1499 u85 85) u89 89),(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3866⟩,⟨⟨(R u16 Z787 16),Z7255,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2952 57),(R (R Z4780 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5258 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z7594 u21 21) u85 85),Z1115,Z1115⟩,(R u46 Z2134 46),Z3390⟩,⟨⟨(R Z321 u8 8),Z6752,(R Z321 u8 8),(R Z321 u8 8)⟩,(R Z1329 u25 25),Z2430,Z3707⟩,⟨⟨Z565,Z7004,Z565,Z565⟩,Z1534,Z2753,(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z905,(R (R Z7329 u21 21) u85 85),Z905,Z905⟩,Z1788,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5443,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z7655,Z1147,Z1147⟩,(R u108 Z2203 108),Z3508⟩,⟨⟨Z391,(R (R Z6805 u64 64) u128 128),Z391,Z391⟩,(R u91 Z1380 91),Z2537,Z3756⟩,⟨⟨Z647,(R (R Z7104 u21 21) u85 85),Z647,Z647⟩,(R u27 Z1558 27),Z2808,(R Z4356 u120 120)⟩,⟨⟨Z933,Z7389,Z933,Z933⟩,(R u101 Z1891 101),(R u121 Z3143 121),(R Z4910 u14 14)⟩⟩,⟨⟨⟨Z139,(R Z5568 u120 120),Z139,Z139⟩,⟨(R Z1198 u85 85),Z7789,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 (R Z2275 u100 100) 108),Z3577⟩,⟨⟨(R Z455 u89 89),(R (R Z6847 u64 64) u128 128),(R Z455 u89 89),(R Z455 u89 89)⟩,(R u91 Z1422 91),Z2585,Z3824⟩,⟨⟨(R u16 Z728 16),Z7210,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u91 Z1597 91),(R (R (R Z2884 u40 40) u52 52) u64 64),Z4596⟩,⟨⟨Z989,Z7507,Z989,Z989⟩,(R u101 Z1941 101),Z3211,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5069 u14 14) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1013 u52 52),Z7526,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z1973 37),Z3257⟩,⟨⟨(R Z164 u8 8),(R (R Z5613 u100 100) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1203,(R (R Z7847 u64 64) u128 128),Z1203,Z1203⟩,(R u46 (R u37 Z2285 37) 46),Z3596⟩,⟨⟨(R Z485 u14 14),Z6875,(R Z485 u14 14),(R Z485 u14 14)⟩,(R u91 Z1428 91),(R u116 Z2621 116),Z3833⟩,⟨⟨Z761,(R (R Z7217 u21 21) u85 85),Z761,Z761⟩,(R u16 Z1623 16),(R u121 Z2932 121),(R (R Z4751 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5138 u14 14) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,(R (R Z7575 u21 21) u85 85),Z1036,Z1036⟩,(R (R u104 Z2061 104) u120 120),Z3372⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z6714,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,Z1235,Z2394,Z3644⟩,⟨⟨(R u27 Z518 27),(R (R Z6946 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1505,(R (R u116 (R Z2699 u100 100) 116) u120 120),Z3880⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z7284,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,Z1712,(R u121 Z2976 121),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5294 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,(R (R Z7603 u21 21) u85 85),Z1136,Z1136⟩,(R u108 Z2157 108),Z3433⟩,⟨⟨Z334,Z6765,Z334,Z334⟩,Z1346,(R u108 (R u104 Z2466 104) 108),Z3722⟩,⟨⟨(R Z589 u44 44),(R (R Z7036 u64 64) u128 128),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1542,Z2766,(R Z4122 u14 14)⟩,⟨⟨Z914,Z7340,Z914,Z914⟩,(R Z1815 u100 100),(R u57 Z3106 57),(R (R Z4867 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5507,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z7702,Z1167,Z1167⟩,(R u108 Z2255 108),Z3546⟩,⟨⟨Z406,(R (R Z6813 u21 21) u85 85),Z406,Z406⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2563 u52 52),Z3780⟩,⟨⟨Z670,(R (R Z7136 u64 64) u128 128),Z670,Z670⟩,(R u27 Z1570 27),Z2821,(R Z4432 u100 100)⟩,⟨⟨(R u27 Z954 27),(R (R Z7397 u64 64) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1896 101),Z3158,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5082 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1019 116),Z7536,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u104 (R u101 Z1987 101) 104),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z189 u100 100),(R Z5710 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1210,(R u101 Z2317 101),Z3615⟩,⟨⟨Z497,(R (R Z6883 u64 64) u128 128),Z497,Z497⟩,(R (R Z1469 u21 21) u25 25),(R u116 Z2630 116),Z3858⟩,⟨⟨(R Z771 u80 80),(R (R Z7225 u21 21) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z2942 121),(R (R Z4761 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5153 u14 14) u100 100) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z7579 u21 21) u85 85),Z1108,Z1108⟩,(R u121 Z2093 121),Z3378⟩,⟨⟨Z287,(R (R Z6730 u64 64) u128 128),Z287,Z287⟩,(R Z1249 u120 120),Z2405,Z3656⟩,⟨⟨(R u91 Z544 91),(R (R Z6961 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1513,(R u37 Z2708 37),Z3938⟩,⟨⟨(R u65 Z866 65),(R (R Z7292 u64 64) u128 128),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1737 u38 38),(R u121 Z2980 121),(R Z4824 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5375 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R (R (R (R Z7626 u21 21) u64 64) u85 85) u128 128),Z1140,Z1140⟩,Z2170,Z3449⟩,⟨⟨Z350,Z6776,Z350,Z350⟩,Z1353,(R u57 Z2497 57),Z3745⟩,⟨⟨(R u108 Z606 108),Z7058,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1546,(R Z2778 u38 38),(R Z4156 u14 14)⟩,⟨⟨Z922,Z7359,Z922,Z922⟩,(R u37 Z1879 37),(R u57 Z3116 57),(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5544 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1182,(R (R Z7740 u64 64) u128 128),Z1182,Z1182⟩,(R u108 Z2262 108),Z3564⟩,⟨⟨(R u1 Z417 1),Z6820,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1398 27),Z2574,Z3789⟩,⟨⟨Z714,(R (R Z7175 u21 21) u85 85),Z714,Z714⟩,(R u91 Z1584 91),Z2850,(R Z4516 u100 100)⟩,⟨⟨(R u91 Z971 91),(R (R Z7492 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1901 101),Z3193,(R Z5014 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5091 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R (R Z7560 u64 64) u128 128),Z1027,Z1027⟩,(R u101 Z1997 101),Z3322⟩,⟨⟨(R Z193 u100 100),(R Z5714 u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,(R Z1222 u8 8),(R u46 Z2330 46),Z3620⟩,⟨⟨Z505,Z6908,Z505,Z505⟩,Z1489,(R u116 Z2677 116),Z3862⟩,⟨⟨(R Z775 u80 80),Z7233,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1659,(R u57 Z2949 57),(R (R Z4766 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5201,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R (R (R (R Z7587 u21 21) u64 64) u85 85) u128 128),Z1112,Z1112⟩,Z2112,Z3385⟩,⟨⟨Z297,(R (R Z6747 u64 64) u128 128),Z297,Z297⟩,(R Z1253 u120 120),Z2418,Z3666⟩,⟨⟨(R u91 Z555 91),(R (R (R (R Z6970 u21 21) u64 64) u85 85) u128 128),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1529,(R u101 Z2734 101),(R (R Z4012 u8 8) u100 100)⟩,⟨⟨Z894,(R (R Z7322 u21 21) u85 85),Z894,Z894⟩,Z1765,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5431,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1144 u85 85),Z7640,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2197 108),Z3483⟩,⟨⟨Z385,Z6796,Z385,Z385⟩,(R u27 Z1371 27),(R u121 Z2525 121),Z3750⟩,⟨⟨Z618,(R (R Z7097 u21 21) u85 85),Z618,Z618⟩,Z1552,(R Z2803 u120 120),Z4320⟩,⟨⟨Z930,Z7367,Z930,Z930⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3137 121),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5548 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),(R (R Z7767 u64 64) u128 128),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 (R Z2271 u100 100) 108),Z3572⟩,⟨⟨(R u65 Z437 65),Z6843,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1402 27),(R u116 Z2581 116),Z3816⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R Z7202 u21 21) u85 85),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,(R u91 Z1591 91),(R Z2856 u120 120),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R (R (R Z7500 u21 21) u64 64) u85 85) u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u104 (R u101 Z1935 101) 104),(R (R Z3208 u110 110) u128 128),Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5105 u14 14) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1031 116),(R (R Z7567 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u104 Z2052 104),Z3352⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z5779 u100 100) u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1229,(R u46 (R (R Z2353 u14 14) u38 38) 46),Z3637⟩,⟨⟨Z509,Z6918,Z509,Z509⟩,Z1500,(R (R u116 Z2695 116) u120 120),Z3868⟩,⟨⟨(R u16 Z796 16),(R (R Z7256 u64 64) u128 128),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2953 57),(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5266,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,(R (R Z7595 u21 21) u85 85),Z1132,Z1132⟩,(R u46 Z2135 46),Z3403⟩,⟨⟨(R Z322 u8 8),Z6754,(R Z322 u8 8),(R Z322 u8 8)⟩,(R Z1330 u25 25),Z2432,Z3708⟩,⟨⟨(R u16 Z570 16),Z7006,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1535,Z2754,(R Z4044 u8 8)⟩,⟨⟨Z906,(R (R Z7330 u21 21) u85 85),Z906,Z906⟩,Z1791,(R u116 (R u108 Z3092 108) 116),(R (R Z4860 u8 8) u100 100)⟩⟩,⟨⟨⟨Z87,Z5452,Z87,Z87⟩,⟨Z1148,Z7657,Z1148,Z1148⟩,(R u108 Z2205 108),Z3512⟩,⟨⟨(R u104 Z392 104),(R (R Z6806 u21 21) u85 85),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u91 Z1381 91),Z2541,Z3757⟩,⟨⟨Z660,(R (R Z7105 u21 21) u85 85),Z660,Z660⟩,(R u27 Z1560 27),Z2811,(R Z4384 u100 100)⟩,⟨⟨Z934,Z7390,Z934,Z934⟩,(R u101 Z1892 101),(R u121 Z3144 121),(R Z4915 u14 14)⟩⟩,⟨⟨⟨Z141,Z5587,Z141,Z141⟩,⟨Z1199,(R (R Z7790 u64 64) u128 128),Z1199,Z1199⟩,Z2276,Z3578⟩,⟨⟨Z459,Z6851,Z459,Z459⟩,(R u91 Z1423 91),Z2592,Z3825⟩,⟨⟨(R u16 Z729 16),Z7212,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u91 Z1598 91),(R (R (R Z2885 u40 40) u52 52) u64 64),Z4616⟩,⟨⟨Z995,Z7509,Z995,Z995⟩,(R u37 Z1969 37),(R (R Z3233 u59 59) u64 64),(R Z5038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5071 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),Z7528,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z1974 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z166 u8 8),(R Z5653 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1205,(R (R Z7848 u64 64) u128 128),Z1205,Z1205⟩,(R u37 Z2291 37),Z3602⟩,⟨⟨Z486,Z6876,Z486,Z486⟩,(R u91 Z1430 91),(R u116 Z2623 116),Z3835⟩,⟨⟨Z763,(R (R Z7218 u21 21) u85 85),Z763,Z763⟩,(R Z1628 u64 64),(R u121 Z2933 121),(R (R Z4753 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5139 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z7576 u21 21) u85 85),Z1095,Z1095⟩,(R (R u104 (R Z2062 u100 100) 104) u120 120),Z3373⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6718 u21 21) u85 85),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1238,Z2399,Z3645⟩,⟨⟨(R u27 Z522 27),(R (R Z6958 u64 64) u128 128),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1507,Z2700,Z3881⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z7286 u64 64) u128 128),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,Z1726,(R u121 Z2977 121),(R (R Z4803 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5330 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R (R (R (R Z7604 u21 21) u64 64) u85 85) u128 128),Z1137,Z1137⟩,(R u108 Z2158 108),Z3441⟩,⟨⟨Z343,(R (R Z6766 u21 21) u85 85),Z343,Z343⟩,Z1347,Z2488,Z3724⟩,⟨⟨(R u108 Z595 108),(R (R Z7040 u21 21) u85 85),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1543,Z2768,(R Z4148 u14 14)⟩,⟨⟨Z918,Z7341,Z918,Z918⟩,Z1822,(R u57 Z3110 57),(R Z4874 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5511 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1173,Z7730,Z1173,Z1173⟩,(R u108 Z2256 108),Z3550⟩,⟨⟨(R u1 Z408 1),(R (R Z6815 u21 21) u85 85),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1394,(R u116 Z2568 116),Z3784⟩,⟨⟨Z702,(R (R Z7144 u64 64) u128 128),Z702,Z702⟩,(R u27 Z1571 27),Z2829,Z4436⟩,⟨⟨(R u91 Z964 91),(R (R Z7489 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1897 101),(R u46 Z3166 46),(R Z4956 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5086 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1022 116),Z7537,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u104 (R u101 Z1988 101) 104),(R Z3263 u123 123)⟩,⟨⟨(R Z190 u100 100),(R Z5711 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1214,(R u101 Z2320 101),Z3616⟩,⟨⟨Z498,(R (R Z6900 u64 64) u128 128),Z498,Z498⟩,(R Z1470 u25 25),Z2639,Z3859⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z7226 u21 21) u64 64) u85 85) u128 128),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1656 u80 80) u128 128),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4762 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5172 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R (R Z7583 u21 21) u85 85),Z1109,Z1109⟩,(R u121 Z2096 121),Z3380⟩,⟨⟨Z294,(R (R Z6735 u21 21) u85 85),Z294,Z294⟩,(R Z1250 u120 120),Z2406,Z3658⟩,⟨⟨(R u91 Z546 91),(R (R Z6962 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1515,(R u37 Z2712 37),(R (R Z3980 u8 8) u14 14)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7308,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R Z1759 u100 100),(R u121 Z2981 121),(R (R Z4828 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5378 u100 100) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,(R (R Z7630 u21 21) u85 85),Z1141,Z1141⟩,(R (R Z2193 u44 44) u59 59),Z3469⟩,⟨⟨Z352,(R (R Z6778 u64 64) u128 128),Z352,Z352⟩,(R Z1355 u89 89),Z2511,Z3746⟩,⟨⟨(R u108 Z607 108),(R (R Z7082 u21 21) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,Z1548,(R Z2800 u120 120),Z4272⟩,⟨⟨Z924,Z7360,Z924,Z924⟩,(R u37 Z1880 37),(R u57 Z3118 57),(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5545 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,Z7760,Z1183,Z1183⟩,(R u108 Z2265 108),Z3566⟩,⟨⟨(R u1 Z424 1),Z6824,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u27 Z1399 27),(R u116 Z2578 116),Z3792⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z7176,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R u91 Z1585 91),(R Z2853 u120 120),Z4520⟩,⟨⟨(R u91 Z973 91),(R (R Z7496 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1904 101),Z3202,(R (R Z5017 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5096 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1028 116),Z7564,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1998 101),Z3339⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5715 u100 100),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R Z1224 u8 8),(R u46 Z2332 46),Z3632⟩,⟨⟨Z506,Z6912,Z506,Z506⟩,(R (R Z1494 u85 85) u89 89),(R u116 Z2682 116),Z3863⟩,⟨⟨(R u16 Z783 16),Z7248,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2950 57),(R (R Z4774 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5212 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R (R Z7588 u21 21) u85 85),Z1113,Z1113⟩,Z2117,Z3386⟩,⟨⟨Z298,Z6750,Z298,Z298⟩,Z1307,Z2427,Z3668⟩,⟨⟨(R u91 Z557 91),(R (R Z6981 u64 64) u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1530,(R u101 Z2738 101),(R Z4016 u8 8)⟩,⟨⟨Z896,(R (R Z7323 u21 21) u85 85),Z896,Z896⟩,Z1773,(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R Z4849 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1145 u85 85),Z7643,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u108 Z2198 108),Z3491⟩,⟨⟨(R u104 Z386 104),Z6801,(R u104 Z386 104),(R u104 Z386 104)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u121 Z2529 121),Z3752⟩,⟨⟨(R Z640 u14 14),(R (R Z7098 u21 21) u85 85),(R Z640 u14 14),(R Z640 u14 14)⟩,Z1553,(R Z2805 u120 120),Z4328⟩,⟨⟨Z931,Z7368,Z931,Z931⟩,(R u101 Z1889 101),(R u121 Z3138 121),(R Z4905 u14 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5549 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),(R (R Z7768 u64 64) u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 (R Z2273 u100 100) 108),Z3574⟩,⟨⟨(R u65 Z441 65),Z6845,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1403 27),(R u116 Z2582 116),Z3817⟩,⟨⟨Z724,Z7205,Z724,Z724⟩,(R u91 Z1592 91),(R Z2857 u120 120),(R Z4580 u100 100)⟩,⟨⟨(R u91 Z982 91),Z7501,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1937 101),(R Z3209 u110 110),Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5115 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1033 116),(R (R Z7568 u21 21) u85 85),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R u104 (R Z2058 u100 100) 104) u120 120),Z3353⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z5783 u100 100) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1230,(R u46 (R (R Z2354 u14 14) u38 38) 46),Z3639⟩,⟨⟨Z510,Z6927,Z510,Z510⟩,Z1501,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3873⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z7260,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2954 57),(R (R Z4789 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5270 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R (R (R (R Z7596 u21 21) u64 64) u85 85) u128 128),Z1133,Z1133⟩,(R Z2141 u44 44),Z3412⟩,⟨⟨(R Z323 u8 8),Z6759,(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1331 u25 25),Z2434,Z3716⟩,⟨⟨(R u16 Z576 16),(R (R Z7008 u64 64) u128 128),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1538,Z2755,(R Z4048 u8 8)⟩,⟨⟨Z908,(R (R (R (R Z7331 u21 21) u64 64) u85 85) u128 128),Z908,Z908⟩,(R Z1812 u100 100),(R u108 Z3094 108),(R (R Z4862 u8 8) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5454 u100 100),Z88,Z88⟩,⟨Z1154,Z7658,Z1154,Z1154⟩,(R Z2222 u123 123),Z3539⟩,⟨⟨(R u104 Z395 104),(R (R Z6807 u21 21) u85 85),(R u104 Z395 104),(R u104 Z395 104)⟩,(R u91 Z1387 91),Z2547,Z3763⟩,⟨⟨Z665,(R (R (R (R Z7106 u21 21) u64 64) u85 85) u128 128),Z665,Z665⟩,(R u27 Z1564 27),Z2813,(R Z4407 u120 120)⟩,⟨⟨Z935,(R (R Z7391 u64 64) u128 128),Z935,Z935⟩,(R u101 Z1893 101),(R u121 Z3149 121),(R (R Z4917 u14 14) u120 120)⟩⟩,⟨⟨⟨Z161,Z5596,Z161,Z161⟩,⟨(R Z1200 u85 85),(R (R Z7795 u64 64) u128 128),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u46 (R u37 Z2278 37) 46),Z3579⟩,⟨⟨(R Z480 u14 14),Z6853,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u91 Z1425 91),Z2594,Z3828⟩,⟨⟨(R u16 Z732 16),(R (R Z7214 u64 64) u128 128),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1606,(R u57 Z2916 57),(R Z4660 u120 120)⟩,⟨⟨Z1001,Z7513,Z1001,Z1001⟩,(R u37 Z1970 37),(R (R Z3234 u59 59) u64 64),Z5055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18953 ok18953)
